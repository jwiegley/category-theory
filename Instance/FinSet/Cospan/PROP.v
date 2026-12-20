Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Functor.Bifunctor.
Require Import Category.Structure.Monoidal.
Require Import Category.Structure.Monoidal.Strict.
Require Import Category.Structure.Monoidal.Braided.
Require Import Category.Structure.Monoidal.Symmetric.
Require Import Category.Structure.Cocartesian.
Require Import Category.Structure.Initial.
Require Import Category.Structure.Pushout.
Require Import Category.Construction.Cospan.Category.
Require Import Category.Construction.Cospan.Hypergraph.
Require Import Category.Construction.Cospan.Symmetric.
Require Import Category.Construction.PROP.
Require Import Category.Construction.PROP.StrictPROP.
Require Import Category.Instance.FinSet.
Require Import Category.Instance.FinSet.Monoidal.
Require Import Category.Instance.FinSet.PROP.
Require Import Category.Instance.FinSet.Pushout.
Require Import Category.Instance.FinSet.Cospan.Operad.
Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Vectors.Fin.
Local Open Scope nat_scope.

(** * The strict symmetric PROP of finite cospans *)

(* Theorem 6.58 of Fong and Spivak, Seven Sketches, uses the PROP of
   finite-set cospans as its target.  [FinSetCospan] and its symmetric
   monoidal structure are already named by [Instance/FinSet/Cospan/Operad.v].
   Its tensor on objects is addition.  The cospan associator and unitors
   are lifts of the corresponding finite-set isomorphisms.  The strictness
   proof lifts [FinSet_StrictMonoidal]'s transported-identity laws through
   [mor_as_cospan], preserving the cospan hom-setoid.  This assembles the
   target without creating a second cospan category or assuming its laws. *)

Lemma finset_cospan_lift_cast (a b : nat) (e : a = b) :
  @cospan_equiv FinSet a b
    (@mor_as_cospan FinSet a b
      (match e in _ = q return Fin.t a -> Fin.t q with eq_refl => fun x => x end))
    (match e in _ = q return @CospanArrow FinSet a q with eq_refl => @cospan_id FinSet a end).
Proof. destruct e; apply cospan_equiv_refl. Qed.

Program Definition FinSetCospan_StrictMonoidal : @StrictMonoidal FinSetCospan := {|
  strict_is_monoidal := @Cospan_Monoidal FinSet FinSet_Cocartesian FinSet_Initial FinSet_HasPushouts;
  strict_assoc_obj := fun x y z => eq_sym (Nat.add_assoc x y z);
  strict_unit_left_obj := fun _ => eq_refl;
  strict_unit_right_obj := fun x => Nat.add_0_r x
|}.
Next Obligation.
  eapply cospan_equiv_trans.
  - apply mor_as_cospan_proper.
    exact (@strict_assoc_to FinSet FinSet_StrictMonoidal X Y Z).
  - apply finset_cospan_lift_cast.
Qed.
Next Obligation. exact (@mor_as_cospan_id FinSet X). Qed.
Next Obligation.
  eapply cospan_equiv_trans.
  - apply mor_as_cospan_proper.
    exact (@strict_unit_right_to FinSet FinSet_StrictMonoidal X).
  - apply finset_cospan_lift_cast.
Qed.


Definition FinSetCospan_PROP : PROP := {|
  prop_cat := FinSetCospan;
  prop_strict := FinSetCospan_StrictMonoidal;
  prop_symmetric := FinSetCospan_Symmetric;
  prop_monoidal_coherence := eq_refl;
  prop_of_nat := fun n => n;
  prop_unit_zero := eq_refl;
  prop_tensor_plus := fun _ _ => eq_refl
|}.
#[export] Instance FinSetCospan_StrictPROP : @StrictPROP FinSetCospan_PROP.
Proof.
  refine {| prop_of_nat_bijective := _ |}; intro x.
  refine {| unique_obj := x; unique_property := eq_refl; uniqueness := _ |}.
  intros n E; symmetry; exact E.
Defined.
