Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Adjunction.
Require Import Category.Adjunction.Choice.
Require Import Category.Functor.Bifunctor.Partial.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Proset.Order.
Require Import Category.Structure.Monoidal.StarAutonomous.
Require Import Category.Instance.Proset.
Require Import Category.Instance.Proset.Galois.
Require Import Category.Structure.Monoidal.
Require Import Category.Structure.Monoidal.Preorder.
Require Import Stdlib.Classes.RelationClasses.
Require Import Stdlib.Relations.Relation_Definitions.

(** * Closed symmetric monoidal preorders

    Fong and Spivak, Seven Sketches, Definition 2.79, display (2.80)
    and Exercise 2.82 (printed pp. 69–70, PDF pp. 81–82).  A chosen
    hom-element satisfies [a ⊗ v ≤ w <-> a ≤ (v ⊸ w)].  Tensoring
    on the right is monotone, evaluation is the transpose of identity,
    and the hom-element is monotone in its second argument.

    [closed_preorder_SymMonClosed] constructs the library's existing
    symmetric monoidal closed structure on [Proset P], with the original
    tensor and chosen hom-element.  Its hom-setoid isomorphism uses the
    two implications of residuation.  Any naturality square in this thin
    setting compares parallel arrows and is therefore automatic; no
    naturality of a general non-thin [exp_iso] is assumed or proved.

    [tensor_hom_adjunction] is a genuine adjunction, obtained through
    [GaloisAdjunction] and transport along the identity-component
    comparison with the independently constructed tensoring functor.
    The converse uses [GaloisOfAdjunction].  The resulting [↔] is a pair
    of functions; its right side uses the Type-valued [HasRightAdjoint],
    so the right adjoints are supplied as data rather than selected from
    Prop-level existence by a choice axiom.

    This is an additional non-cartesian model, not the first inhabitant of
    [SymMonClosed]: [Instance/Mod/Closed.v] already supplies one. *)
Class ClosedMonoidalPreorder {A : Type} {R : relation A} (P : PreOrder R)
    (D : SymmetricMonoidalPreorder P) := closed_monoidal_preorder {
  cmp_hom : A -> A -> A;
  cmp_resid : forall a v w,
    R (smp_tensor a v) w <-> R a (cmp_hom v w)
}.
Arguments closed_monoidal_preorder {A R} P D _ _.

Section TensorAdjunction.
  Context {A : Type} {R : relation A} {P : PreOrder R}
          (D : SymmetricMonoidalPreorder P).

  Lemma tensor_left_monotone (v a b : A) :
    R a b -> R (smp_tensor a v) (smp_tensor b v).
  Proof. intro h. exact (smp_monotone a b v v h (@PreOrder_Reflexive A R P v)). Qed.

  (** The left functor is fixed before assuming closedness. *)
  Definition preorder_tensor_left (v : A) : Proset P ⟶ Proset P :=
    Partial_l (@tensor _ (smp_monoidal D)) v.

  Section Forward.
    Context (H : ClosedMonoidalPreorder P D).

    Lemma hom_element_eval (v w : A) : R (smp_tensor (cmp_hom v w) v) w.
    Proof.
      apply (proj2 (cmp_resid _ v w)).
      exact (@PreOrder_Reflexive A R P _).
    Qed.

    Lemma hom_element_monotone (v w w' : A) :
      R w w' -> R (cmp_hom v w) (cmp_hom v w').
    Proof.
      intro h. apply (proj1 (cmp_resid _ v w')).
      exact (@PreOrder_Transitive A R P _ w w' (hom_element_eval v w) h).
    Qed.

    Definition closed_preorder_SymMonClosed : @SymMonClosed (Proset P).
    Proof using H.
      unshelve refine {| smc_is_symmetric := smp_symmetric D;
                         exponent_obj := @cmp_hom _ _ _ D H; exp_iso := _ |}.
      - intros a v w. unshelve refine (@Build_Isomorphism Sets _ _ _ _ _ _).
        + unshelve refine {| morphism := proj1 (cmp_resid a v w) |};
            intros f g _; apply (proset_thin P).
        + unshelve refine {| morphism := proj2 (cmp_resid a v w) |};
            intros f g _; apply (proset_thin P).
        + intro f; apply (proset_thin P).
        + intro f; apply (proset_thin P).
      - intros a v w f.
        refine {| unique_obj := proj1 (cmp_resid a v w) f |};
          intros; apply (proset_thin P).
    Defined.
    Definition tensor_hom_galois (v : A) : GaloisConnection R R := {|
      gal_l := fun a => smp_tensor a v;
      gal_r := cmp_hom v;
      gal_mono_l := tensor_left_monotone v;
      gal_mono_r := hom_element_monotone v;
      gal_to := fun a w => proj1 (cmp_resid a v w);
      gal_from := fun a w => proj2 (cmp_resid a v w)
    |}.

    Definition preorder_hom_right (v : A) : Proset P ⟶ Proset P :=
      GaloisFunctor_r P P (tensor_hom_galois v).

    (** The two presentations of tensoring agree on objects by reduction.
        Their functor law proofs need not be convertible. *)
    Definition tensor_galois_left_iso (v : A) :
      preorder_tensor_left v ≈ GaloisFunctor_l P P (tensor_hom_galois v).
    Proof using H.
      refine (fun x => @iso_id (Proset P) (smp_tensor x v); _).
      intros; apply (proset_thin P).
    Defined.

    Definition tensor_hom_adjunction (v : A) :
      preorder_tensor_left v ⊣ preorder_hom_right v :=
      adjunction_along_left_iso (tensor_galois_left_iso v)
        (GaloisAdjunction P P (tensor_hom_galois v)).

    Definition closed_tensor_has_right_adjoint (v : A) :
      HasRightAdjoint (preorder_tensor_left v) :=
      (preorder_hom_right v; tensor_hom_adjunction v).
  End Forward.

  Definition closed_of_tensor_right_adjoint
      (U : forall v, HasRightAdjoint (preorder_tensor_left v)) :
      ClosedMonoidalPreorder P D := {|
    cmp_hom := fun v w => projT1 (U v) w;
    cmp_resid := fun a v w =>
      let G := GaloisOfAdjunction P P _ _ (projT2 (U v)) in
      conj (gal_to G a w) (gal_from G a w)
  |}.

  Definition closed_iff_tensor_has_right_adjoint :
    ClosedMonoidalPreorder P D ↔ (forall v, HasRightAdjoint (preorder_tensor_left v)) :=
    (closed_tensor_has_right_adjoint, closed_of_tensor_right_adjoint).
End TensorAdjunction.
