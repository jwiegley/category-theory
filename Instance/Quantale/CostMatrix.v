Require Import Category.Lib.
Require Import Category.Structure.Quantale.
Require Import Category.Instance.Quantale.Cost.
Require Import Category.Instance.Quantale.CostRig.
Require Import Category.Structure.Quantale.Matrix.
Require Import Category.Instance.Quantale.Identities.

(** Exercise 2.103, extended costs. Only this specialization uses the
    classical real model of [cost_quantale]. *)
Example cost_identity_two : two_rows (identity_two cost_zero cost_infinity) =
  ((cost_zero, cost_infinity), (cost_infinity, cost_zero)) := eq_refl.

Lemma cost_identity_entries (i j : bool) :
  vmatrix_id cost_quantale bool i j = identity_two cost_zero cost_infinity i j.
Proof.
  destruct (Bool.bool_dec i j) as [e|ne].
  - subst. destruct (vmatrix_id_diag cost_quantale j) as [h k].
    unfold identity_two. rewrite Bool.eqb_reflx. exact (cost_antisymmetric _ _ h k).
  - destruct (vmatrix_id_off cost_quantale i j ne) as [h k].
    transitivity (quantale_bottom cost_quantale).
    + exact (cost_antisymmetric _ _ h k).
    + transitivity cost_infinity; [exact cost_rig_zero |].
      destruct i, j; congruence || reflexivity.
Qed.
