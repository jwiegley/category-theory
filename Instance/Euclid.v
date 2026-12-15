Require Import Stdlib.Reals.Rdefinitions.
Require Import Stdlib.Reals.Raxioms.
Require Import Stdlib.Reals.RIneq.
Require Import Stdlib.micromega.Lra.
Require Import Category.Lib.
Require Import Category.Lib.Setoid.Propositional.
Require Import Category.Theory.Category.
Require Import Category.Theory.Algebra.Rig.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Met.
Require Import Category.Instance.CMon.
Require Import Category.Instance.Ab.
Require Import Category.Instance.Rng.
Require Import Category.Instance.Mod.
Require Import Category.Instance.Matr.
Require Import Category.Instance.FdVect.
Require Import Category.Instance.Euclid.Coordinates.

(** * Finite-dimensional real inner-product spaces

    We present a Euclidean space by a real vector space with chosen
    orthonormal coordinates. This gives a positive-definite symmetric
    bilinear form without requiring a construction of an orthonormal
    basis from an arbitrary positive-definite matrix. The arrows may
    change coordinates: they are all linear maps preserving this form.
    The classical real numbers here are the standard library's [R],
    with the same setoid as the real line of [Instance/Met.v]. *)
#[local] Obligation Tactic := idtac.

Program Definition real_rig : RigObject := {|
  rig_setoid := R_Setoid;
  rig_zero := R0;
  rig_add := Rplus;
  rig_one := R1;
  rig_mul := Rmult;
  rig_prop := @PropEquiv_of_relation R (is_setoid R_Setoid) (@eq R)
                (fun _ _ h => h) (fun _ _ h => h)
|}.
Next Obligation. exact Rplus_assoc. Qed.
Next Obligation. exact Rplus_comm. Qed.
Next Obligation. exact Rplus_0_l. Qed.
Next Obligation. exact Rmult_assoc. Qed.
Next Obligation. exact Rmult_1_l. Qed.
Next Obligation. exact Rmult_1_r. Qed.
Next Obligation. exact Rmult_plus_distr_l. Qed.
Next Obligation. exact Rmult_plus_distr_r. Qed.
Next Obligation. exact Rmult_0_l. Qed.
Next Obligation. exact Rmult_0_r. Qed.

Program Definition real_ring : RingObject := {|
  ring_rig := real_rig;
  ring_neg := Ropp
|}.
Next Obligation. exact Rplus_opp_l. Qed.

Program Definition real_field : FieldObject := {|
  field_ring := real_ring;
  finv := Rinv
|}.
Next Obligation. exact Rmult_comm. Qed.
Next Obligation. exact R1_neq_R0. Qed.
Next Obligation. exact Rinv_l. Qed.

Definition Euclid : Category := OrthogonalSpaces real_field.
Definition euclidean_inner := coordinate_pairing real_field.

Local Open Scope R_scope.
Definition euclidean_sum_squares {n : nat} (x : Fin.t n → R) : R :=
  fin_sum real_ring (fun i => x i * x i).

Lemma euclidean_sum_squares_nonnegative {n : nat} (x : Fin.t n → R) : 0 <= euclidean_sum_squares x.
Proof.
  induction n as [|n ih].
  - apply Rle_refl.
  - change (0 <= x Fin.F1 * x Fin.F1 + euclidean_sum_squares (fun i => x (Fin.FS i))).
    specialize (ih (fun i => x (Fin.FS i))); nra.
Qed.

Lemma euclidean_sum_squares_zero {n : nat} (x : Fin.t n → R) :
  euclidean_sum_squares x = 0 → ∀ i, x i = 0.
Proof.
  induction n as [|n ih].
  - intros _ i; inversion i.
  - change (x Fin.F1 * x Fin.F1 + euclidean_sum_squares (fun i => x (Fin.FS i)) = 0 → ∀ i, x i = 0).
    intro e; pose proof (euclidean_sum_squares_nonnegative (fun i => x (Fin.FS i))) as h.
    intro i; refine (Fin.caseS' i (fun j => x j = 0) _ _).
    + nra.
    + apply (ih (fun i => x (Fin.FS i))); nra.
Qed.

Section Positivity.
Context (V : FdVectObject real_field) (x : carrier (cmon_setoid V)).

Theorem euclidean_nonnegative : 0 <= euclidean_inner V x x.
Proof. exact (euclidean_sum_squares_nonnegative (fdv_coord V x)). Qed.

Theorem euclidean_definite : euclidean_inner V x x ≈ R0 → x ≈ cmon_zero V.
Proof.
  intro e; rewrite <- (fdv_expand_coord V x), <- (fdv_expand_coord V (cmon_zero V)).
  apply fdv_expand_respects; intro i.
  transitivity R0.
  - exact (euclidean_sum_squares_zero (fdv_coord V x) e i).
  - symmetry; exact (fdv_coord_zero V i).
Qed.

Theorem euclidean_positive :
  (x ≈ cmon_zero V → False) → 0 < euclidean_inner V x x.
Proof.
  intro h; destruct (Rle_lt_or_eq_dec _ _ euclidean_nonnegative) as [p|e].
  - exact p.
  - exfalso; exact (h (euclidean_definite (eq_sym e))).
Qed.
End Positivity.
