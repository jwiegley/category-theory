Require Import Category.Lib.
Require Import Category.Lib.Setoid.Propositional.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Proset.Order.
Require Import Category.Instance.Proset.Limit.
Require Import Category.Structure.Monoidal.Preorder.Weak.
Require Import Category.Structure.Monoidal.Preorder.
Require Import Category.Structure.Quantale.
Require Import Category.Structure.Quantale.Closed.
Require Import Category.Instance.Quantale.Bool.
Require Import Category.Theory.Algebra.Rig.
Require Import Stdlib.Classes.RelationClasses.
Require Import Stdlib.Relations.Relation_Definitions.

(** * The rig of a quantale (Seven Sketches, Example 5.39)

    Addition and zero are the chosen binary and empty joins. Their laws
    hold up to mutual order: no antisymmetry or quotient is needed.
    Addition is always idempotent, so not every rig arises this way:
    in [Nat_Rig], one plus one is not one. Multiplication here is also
    commutative because [Quantale] uses a symmetric tensor.

    The Boolean identification takes the explicit hypothesis of
    [bool_quantale]; no choice principle is used for the general rig.
    The classical extended-real model is kept in a separate module. *)
Section QuantaleRig.
  Context {A : Type} {R : relation A} {P : PreOrder R} (Q : Quantale P).
  Local Abbreviation D := (@q_monoidal _ _ P Q).
  Local Abbreviation mul := (@smp_tensor _ _ P D).
  Local Abbreviation zero := (quantale_bottom Q).

  Definition mutual_order_setoid : SetoidObject.
  Proof using P.
    refine {| carrier := A; is_setoid := {| Category.Lib.Setoid.equiv := mutual_order R |} |}.
    constructor.
    - intro x. split; reflexivity.
    - intros x y [h k]. now split.
    - intros x y z [h k] [u v]. split; transitivity y; assumption.
  Defined.

  Definition quantale_add (a b : A) := quantale_join Q (pair_family a b).

  Lemma quantale_add_le (a b z : A) : R (quantale_add a b) z <-> R a z /\ R b z.
  Proof.
    pose (L := quantale_join_lub Q (pair_family a b)). split.
    - intro h. split; transitivity (quantale_add a b); try exact h.
      + exact (fst L true).
      + exact (fst L false).
    - intros [h k]. apply (snd L z). intros []; assumption.
  Qed.

  Local Lemma same_upper_bounds (x y : A) :
    (forall z, R x z <-> R y z) -> mutual_order R x y.
  Proof using P.
    intro H. split; [apply (proj2 (H y)) | apply (proj1 (H x))]; reflexivity.
  Qed.

  (** Apply Proposition 2.98 to the two-element family. The image
      family agrees pointwise with the pair of products. *)
  Lemma quantale_distr_r (a b c : A) :
    mutual_order R (mul (quantale_add a b) c) (quantale_add (mul a c) (mul b c)).
  Proof.
    pose (L := quantale_implies_distributive Q c bool (pair_family a b)
      (quantale_add a b) (quantale_join_lub Q (pair_family a b))).
    split.
    - apply (snd L). intro i.
      pose proof (fst (quantale_join_lub Q (pair_family (mul a c) (mul b c))) i) as h.
      destruct i; exact h.
    - apply (proj2 (quantale_add_le _ _ _)). split.
      + exact (fst L true).
      + exact (fst L false).
  Qed.

  (** The nullary case is already [quantale_tensor_bottom]. *)
  Definition Rig_of_Quantale : RigObject.
  Proof using Q.
    unshelve refine {|
      rig_setoid := mutual_order_setoid;
      rig_zero := zero; rig_add := quantale_add;
      rig_one := @smp_unit _ _ P D; rig_mul := mul;
      rig_prop := @PropEquiv_of_relation A (is_setoid mutual_order_setoid) (mutual_order R)
        (fun _ _ h => h) (fun _ _ h => h)
    |}.
    - intros a b [ab ba] c d [cd dc]. apply same_upper_bounds. intro z.
      rewrite !quantale_add_le. split; intros [h k]; split.
      + transitivity a; assumption.
      + transitivity c; assumption.
      + transitivity b; assumption.
      + transitivity d; assumption.
    - intros a b [ab ba] c d [cd dc]. split; apply smp_monotone; assumption.
    - intros a b c. apply same_upper_bounds. intro z. rewrite !quantale_add_le. tauto.
    - intros a b. apply same_upper_bounds. intro z. rewrite !quantale_add_le. tauto.
    - intro a. apply same_upper_bounds. intro z. rewrite quantale_add_le.
      pose proof (quantale_bottom_least Q z). tauto.
    - exact (@weak_assoc _ _ P (strict_to_weak D)).
    - exact (@weak_unit_left _ _ P (strict_to_weak D)).
    - exact (@weak_unit_right _ _ P (strict_to_weak D)).
    - intros a b c. change (mutual_order R (mul a (quantale_add b c))
        (quantale_add (mul a b) (mul a c))).
      rewrite (smp_comm a), (smp_comm a b), (smp_comm a c). apply quantale_distr_r.
    - exact quantale_distr_r.
    - intro a. destruct (quantale_tensor_bottom Q a). now split.
    - intro a. change (mutual_order R (mul a zero) zero).
      rewrite smp_comm. destruct (quantale_tensor_bottom Q a). now split.
  Defined.

  Lemma rig_of_quantale_idempotent (a : carrier (rig_setoid Rig_of_Quantale)) :
    rig_add Rig_of_Quantale a a ≈ a.
  Proof.
    change (mutual_order R (quantale_add a a) a).
    apply same_upper_bounds. intro z. rewrite quantale_add_le. tauto.
  Qed.
End QuantaleRig.

Section Boolean.
  #[local] Existing Instance bool_PreOrder.
  Context (wlem : forall P : Prop, (~P) + (~~P)).
  Local Abbreviation BQ := (bool_quantale wlem).

  Local Lemma bool_mutual_eq (a b : bool) : mutual_order bool_le a b -> a = b.
  Proof.
    intros [h k]. exact (TotalOrder_Antisymmetric bool_TotalOrder a b h k).
  Qed.

  Lemma bool_quantale_add (a b : bool) : quantale_add BQ a b = orb a b.
  Proof.
    apply bool_mutual_eq. split.
    - apply (proj2 (quantale_add_le BQ a b _)).
      destruct a, b; unfold bool_le; simpl; intuition congruence.
    - destruct (proj1 (quantale_add_le BQ a b _) (PreOrder_Reflexive _)) as [h k].
      destruct a, b; simpl; assumption.
  Qed.

  Lemma bool_quantale_zero : quantale_bottom BQ = false.
  Proof.
    apply bool_mutual_eq. split.
    - apply quantale_bottom_least.
    - unfold bool_le. discriminate.
  Qed.

  (** Both maps are the identity on bits. The chosen joins need not
      compute through the supplied weak excluded middle. *)
  Definition Bool_Rig_iso_Rig_of_Bool_quantale :
    Bool_Rig ≅[Rig] Rig_of_Quantale BQ.
  Proof.
    unshelve refine (@Build_Isomorphism Rig Bool_Rig (Rig_of_Quantale BQ)
      (@Build_RigHom Bool_Rig (Rig_of_Quantale BQ)
        (@Build_SetoidMorphism _ _ _ _ (fun b => b) _) _ _ _ _)
      (@Build_RigHom (Rig_of_Quantale BQ) Bool_Rig
        (@Build_SetoidMorphism _ _ _ _ (fun b => b) _) _ _ _ _) _ _).
    - change (mutual_order bool_le false (quantale_bottom BQ)).
      rewrite bool_quantale_zero. split; reflexivity.
    - intros a b. change (mutual_order bool_le (orb a b) (quantale_add BQ a b)).
      rewrite bool_quantale_add. split; reflexivity.
    - split; reflexivity.
    - intros a b. split; reflexivity.
    - intros a b. apply bool_mutual_eq.
    - exact bool_quantale_zero.
    - exact bool_quantale_add.
    - reflexivity.
    - intros a b. reflexivity.
    - intro a. reflexivity.
    - intro a. reflexivity.
  Defined.
End Boolean.
