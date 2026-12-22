Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Instance.Proset.Order.
Require Import Category.Instance.Proset.Limit.
Require Import Category.Instance.Quantale.Bool.
Require Import Category.Structure.Quantale.
Require Import Category.Theory.Algebra.Rig.Quantale.
Require Import Category.Instance.Matr.
Require Import Category.Structure.Quantale.Matrix.
Require Import Stdlib.Arith.PeanoNat.

(** Exercise 2.103. We display the two rows in false, true order.
    The numerical identity needs only the multiplicative unit and
    bottom. The usual order on the naturals has no join of all naturals,
    so it cannot instantiate [Mat]. Its finite identity is the actual
    [Matr_N] Kronecker matrix, not a claim that its sums are joins. *)
Lemma nat_no_quantale : Quantale Nat.le_preorder → False.
Proof.
  intro Q. pose (m := quantale_join Q (fun i : nat => i)).
  exact (Nat.nle_succ_diag_l m (fst (quantale_join_lub Q (fun i : nat => i)) (S m))).
Qed.

Definition identity_two {A : Type} (one bottom : A) (i j : bool) : A :=
  if Bool.eqb i j then one else bottom.

Definition two_rows {A : Type} (M : bool → bool → A) :=
  ((M false false, M false true), (M true false, M true true)).

Definition two_index (i : bool) : Fin.t 2 := if i then Fin.FS Fin.F1 else Fin.F1.

Example nat_identity_two : two_rows (identity_two 1%nat 0%nat) =
  ((1, 0), (0, 1))%nat := eq_refl.
Example nat_identity_entries (i j : bool) :
  @id Matr_N 2%nat (two_index i) (two_index j) =
  identity_two 1%nat 0%nat i j.
Proof. destruct i, j; reflexivity. Qed.

Example bool_identity_two : two_rows (identity_two true false) =
  ((true, false), (false, true)) := eq_refl.

Lemma bool_identity_entries (wlem : forall P : Prop, (~P) + (~~P)) (i j : bool) :
  vmatrix_id (bool_quantale wlem) bool i j = identity_two true false i j.
Proof.
  destruct (Bool.bool_dec i j) as [e|ne].
  - subst. destruct (vmatrix_id_diag (bool_quantale wlem) j) as [h k].
    unfold identity_two. rewrite Bool.eqb_reflx. exact (k eq_refl).
  - destruct (vmatrix_id_off (bool_quantale wlem) i j ne) as [h k].
    rewrite bool_quantale_zero in h, k.
    transitivity false.
    + exact (TotalOrder_Antisymmetric bool_TotalOrder _ _ h k).
    + destruct i, j; congruence || reflexivity.
Qed.
