Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Adjunction.
Require Import Category.Instance.Discrete.
Require Import Category.Instance.Proset.
Require Import Category.Instance.Proset.Order.
Require Import Category.Instance.Proset.Limit.
Require Import Category.Structure.Limit.
Require Import Category.Structure.Limit.Preservation.
Require Import Category.Structure.Thin.
Require Import Category.Structure.Monoidal.Preorder.
Require Import Category.Structure.Monoidal.Preorder.Closed.
Require Import Category.Adjunction.Continuity.
Require Import Stdlib.Classes.RelationClasses.
Require Import Stdlib.Relations.Relation_Definitions.

(** * Calculus of a closed symmetric monoidal preorder

    Seven Sketches, Proposition 2.87 (printed p. 70, PDF p. 82).
    The actual tensor-hom adjunction is #797's [tensor_hom_adjunction].
    For an arbitrary Type-indexed family, [tensor_preserves_join] converts
    its least upper bound to a colimit of a discrete diagram, applies
    [left_adjoint_preserves_colimits] to that adjunction, and converts
    back.  Symmetry gives the order of the tensor in display (2.88).
    No completeness, antisymmetry, choice, or nonempty-index hypothesis
    is used.  [tensor_join_iso] compares its transported join to any
    other chosen join by an isomorphism in the preorder category, not
    equality of elements.

    Evaluation is the transpose of identity, followed by symmetry;
    the unit is not assumed terminal.  Residual composition evaluates
    twice.  Its categorical symmetric-monoidal analogue is
    [Structure/Monoidal/Closed/Composition.v]; the already existing
    cartesian version is [Structure/Cartesian/Closed/Composition.v]. *)
Section Calculus.
  Context {A : Type} {R : relation A} {P : PreOrder R}
          (D : SymmetricMonoidalPreorder P) (H : ClosedMonoidalPreorder P D).

  Definition tensor_left_adjoint (v : A) :
    preorder_tensor_left D v ⊣ preorder_hom_right D H v :=
    tensor_hom_adjunction D H v.

  Definition tensor_preserves_join {Ix : Type} (v : A)
      (d : Ix → A) (m : A) (h : IsLUB R d m) :
      IsLUB R (fun i => smp_tensor (d i) v) (smp_tensor m v).
  Proof using H.
    pose (G := @DiscreteCat_Functor Ix (Proset P) d).
    pose (K := Proset_IsAColimit P G m h).
    pose (L := limitcone_limit _ (isalimit_limitcone K)).
    exact (isacolimit_IsLUB P (preorder_tensor_left D v ◯ G)
      (smp_tensor m v)
      (preserves_colimit
        (left_adjoint_preserves_colimits
          (tensor_left_adjoint v) (DiscreteCat Ix) G) L)).
  Defined.

  Definition tensor_left_preserves_join {Ix : Type} (v : A)
      (d : Ix → A) (m : A) (h : IsLUB R d m) :
      IsLUB R (fun i => smp_tensor v (d i)) (smp_tensor v m).
  Proof using H.
    rewrite (smp_comm v m).
    destruct (tensor_preserves_join v d m h) as [upper least].
    split.
    - intro i. rewrite (smp_comm v (d i)). exact (upper i).
    - intros n hn. apply least. intro i.
      rewrite (smp_comm (d i) v). exact (hn i).
  Defined.

  Definition tensor_join_iso {Ix : Type} (v : A)
      (d : Ix → A) (m : A) (h : IsLUB R d m)
      (n : A) (hn : IsLUB R (fun i => smp_tensor v (d i)) n) :
      smp_tensor v m ≅[Proset P] n :=
    let p := lub_unique R (fun i => smp_tensor v (d i)) _ _
               (tensor_left_preserves_join v d m h) hn in
    @thin_iso (Proset P) (proset_thin P) _ _ (snd p) (fst p).

  Lemma residual_eval (v w : A) : R (smp_tensor v (cmp_hom v w)) w.
  Proof. rewrite smp_comm. apply hom_element_eval. Qed.

  Lemma unit_residual_to (v : A) : R v (cmp_hom smp_unit v).
  Proof.
    apply (proj1 (cmp_resid v smp_unit v)).
    rewrite smp_unit_right. exact (@PreOrder_Reflexive A R P v).
  Qed.

  Lemma unit_residual_from (v : A) : R (cmp_hom smp_unit v) v.
  Proof.
    rewrite <- (smp_unit_left (cmp_hom smp_unit v)).
    apply residual_eval.
  Qed.

  Definition unit_residual_iso (v : A) : v ≅[Proset P] cmp_hom smp_unit v :=
    @thin_iso (Proset P) (proset_thin P) v (cmp_hom smp_unit v)
      (unit_residual_to v) (unit_residual_from v).

  Lemma residual_compose (u v w : A) :
    R (smp_tensor (cmp_hom u v) (cmp_hom v w)) (cmp_hom u w).
  Proof.
    apply (proj1 (cmp_resid _ u w)).
    rewrite (smp_comm (cmp_hom u v) (cmp_hom v w)), smp_assoc.
    eapply (@PreOrder_Transitive A R P _ (smp_tensor (cmp_hom v w) v) _).
    - apply smp_monotone; [exact (@PreOrder_Reflexive A R P _) | apply hom_element_eval].
    - apply hom_element_eval.
  Qed.
End Calculus.
