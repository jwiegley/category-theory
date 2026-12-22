Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Functor.Bifunctor.
Require Import Category.Construction.Opposite.
Require Import Category.Structure.Monoidal.
Require Import Category.Structure.Monoidal.Braided.
Require Import Category.Structure.Monoidal.Symmetric.
Require Import Category.Theory.Algebra.Monoid.
Require Import Category.Theory.Algebra.Comonoid.
Require Import Category.Theory.Algebra.CommutativeMonoid.
Require Import Category.Theory.Algebra.CommutativeComonoid.
Require Import Category.Construction.Opposite.Monoidal.
Require Import Category.Structure.Monoidal.Braided.Proofs.
Require Import Category.Theory.Algebra.Rig.
Require Import Category.Instance.Matr.
Require Import Category.Instance.Matr.PROP.
Require Import Category.Theory.Algebra.Bimonoid.

(** * One wire in the matrix PROP (Seven Sketches, Examples 5.68 and 5.70)

    These are the add, zero, copy and discard equations imposed by
    the presentation in §5.4.1. We work directly with the matrices,
    so even the carrier equality hypothesis for naming amplifiers
    in the free signal-flow PROP is unnecessary here. *)
Section Wire.
Context (R : RigObject).
Local Abbreviation C := (Mat R).
Local Abbreviation S := (Mat_Symmetric R).
Local Abbreviation M := (Mat_Monoidal R).
Local Abbreviation one := (1%nat : C).

Definition Mat_add : Matrix R 2 1 := fun _ _ => rig_one R.
Definition Mat_zero : Matrix R 0 1 := fun _ _ => rig_zero R.
Definition Mat_copy : Matrix R 1 2 := fun _ _ => rig_one R.
Definition Mat_discard : Matrix R 1 0 := fun _ _ => rig_zero R.

Local Ltac fin_cases i :=
  match type of i with
  | Fin.t 0 => inversion i
  | Fin.t (Datatypes.S _) => let k := fresh in
    apply (Fin.caseS' i); [|intro k; fin_cases k]
  end.

(** Each summand is a product of zeroes and ones. Evaluate its left
    factor first so a zero skips the rest of the product. *)
Local Ltac scalar :=
  lazymatch goal with
  | |- rig_mul ?r ?x ?y ≈ _ =>
    etransitivity; [apply rig_mul_respects; [scalar | reflexivity] |
      first [apply rig_mul_zero_l | etransitivity; [apply rig_mul_one_l|scalar]]]
  | |- rig_add ?r ?x ?y ≈ _ =>
    etransitivity; [apply rig_add_respects; [scalar | scalar] |
      first [apply rig_add_zero_l | apply rig_add_zero_r]]
  | _ => reflexivity
  end.

Local Ltac entry := etransitivity; [scalar |symmetry; scalar].
Local Ltac entries :=
  intros i j; cbn in i, j; fin_cases i; fin_cases j; cbn; entry.

Definition Mat_one_Monoid : @Monoid C M one.
Proof.
  refine (@Build_Monoid C M one Mat_add Mat_zero _ _ _); entries.
Defined.

Definition Mat_one_CommutativeMonoid : @CommutativeMonoid C S one.
Proof.
  refine (@Build_CommutativeMonoid C S one Mat_one_Monoid _). entries.
Defined.

Definition Mat_one_Comonoid : @Comonoid C M one.
Proof.
  refine (@Build_Comonoid C M one Mat_copy Mat_discard _ _ _); entries.
Defined.

Definition Mat_one_CommutativeComonoid : @CommutativeComonoid C S one.
Proof.
  refine (@Build_CommutativeComonoid C S one Mat_one_Comonoid _). entries.
Defined.

(** Second proof of Example 5.70. Check the monoid laws in the
    opposite independently, without using the direct comonoid. *)
Definition Mat_op_one_Monoid : @Monoid (C^op) (@Monoidal_op C M) one.
Proof.
  refine (@Build_Monoid (C^op) (@Monoidal_op C M) one Mat_copy Mat_discard _ _ _);
    entries.
Defined.

Definition Mat_op_one_CommutativeMonoid :
    @CommutativeMonoid (C^op) (@Symmetric_op C S) one.
Proof.
  refine (@Build_CommutativeMonoid _ (@Symmetric_op C S) one Mat_op_one_Monoid _).
  entries.
Defined.

Definition Mat_one_via_op : @CommutativeComonoid C S one :=
  op_CommutativeMonoid_to_Comonoid Mat_op_one_CommutativeMonoid.

Lemma Mat_one_via_op_agrees :
  ccomon_delta Mat_one_via_op ≈ ccomon_delta Mat_one_CommutativeComonoid ∧
  ccomon_epsilon Mat_one_via_op ≈ ccomon_epsilon Mat_one_CommutativeComonoid.
Proof. split; reflexivity. Qed.

(** On these concrete finite ordinals reassociation does not move a
    position. Eliminate it before expanding the four-wire product. *)
Local Lemma Mat_middle :
  @swap_inner C S one one one one ≈[C]
    direct_sum R (@id C one) (direct_sum R (Mat_braid R 1 1) (@id C one)).
Proof.
  assert (A : to (@tensor_assoc C M one one 2%nat) ≈[C] @id C 4%nat) by entries.
  assert (B : from (@tensor_assoc C M one one 2%nat) ≈[C] @id C 4%nat) by entries.
  assert (D : to (@tensor_assoc C M one one one) ≈[C] @id C 3%nat) by entries.
  assert (E : from (@tensor_assoc C M one one one) ≈[C] @id C 3%nat) by entries.
  unfold swap_inner. rewrite A, B, D, E, !bimap_id_id, !id_left, !id_right.
  reflexivity.
Qed.

Definition Mat_one_Bimonoid : @Bimonoid C S one.
Proof.
  refine (@Build_Bimonoid C S one Mat_one_CommutativeMonoid
    Mat_one_CommutativeComonoid _ _ _ _).
  - rewrite Mat_middle. entries.
  - entries.
  - entries.
  - entries.
Defined.
End Wire.
