Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Algebra.Rig.
Require Import Category.Instance.Matr.
Require Import Category.Instance.Matr.PROP.
Require Import Category.Instance.SignalFlow.
Require Import Category.Construction.PROP.Term.
Require Import Category.Instance.SignalFlow.Semantics.
Require Import Stdlib.micromega.Lia.
Local Open Scope nat_scope.

(** Exercise 5.43 (printed p. 162, arXiv:1803.05316v3). The drawing
    has THREE black and THREE white nodes, not two of each as counted
    in #844. The bottom branch first forms 3y+y. One copy of x joins
    that branch; the resulting sum is copied to both outputs. The other
    copy of x passes through 5 and 3 before the final addition. *)
Local Abbreviation wire := (@T_id (SFSig Nat_Rig) 1).
Definition lower_branch : Term (SFSig Nat_Rig) 1 1 :=
  T_comp (sf_add Nat_Rig)
    (T_comp (T_tens (sf_amp Nat_Rig 3) wire) (sf_copy Nat_Rig)).
Definition diagram_5_43 : Term (SFSig Nat_Rig) 2 2 :=
  T_comp (T_tens (sf_add Nat_Rig) wire)
    (T_comp (T_tens (T_comp (sf_amp Nat_Rig 3) (sf_amp Nat_Rig 5)) (sf_copy Nat_Rig))
      (T_comp (T_tens wire (sf_add Nat_Rig)) (T_tens (sf_copy Nat_Rig) lower_branch))).

Local Abbreviation top := (@Fin.F1 1).
Local Abbreviation bottom := (Fin.FS (@Fin.F1 0)).
Definition matrix_5_43 := signal_matrix Nat_Rig diagram_5_43.
Example exercise_5_43 :
  ((matrix_5_43 top top, matrix_5_43 top bottom),
   (matrix_5_43 bottom top, matrix_5_43 bottom bottom)) = ((16,1),(4,4)) := eq_refl.

Definition output_5_43 (x y : nat) : Matrix Nat_Rig 1 2 :=
  @compose (Mat Nat_Rig) 1 2 2 matrix_5_43
    (fun _ j => if Fin.eq_dec j top then x else y).

Lemma exercise_5_43_outputs (x y : nat) :
  (output_5_43 x y Fin.F1 top, output_5_43 x y Fin.F1 bottom) =
  (16*x + 4*y, x + 4*y).
Proof.
  change ((x*16 + (y*4 + 0), x*1 + (y*4 + 0)) = (16*x + 4*y, x + 4*y)).
  f_equal; lia.
Qed.

(** Exercise 5.55. Both calculations are over the arbitrary base,
    not merely the natural numbers. *)
Section Copy.
Context (R : RigObject) `{L : RigCarrierLeibniz R}.
Definition copy_upper : Term (SFSig R) 1 3 :=
  T_comp (T_tens (sf_copy R) (T_id 1)) (sf_copy R).
Definition copy_lower : Term (SFSig R) 1 3 :=
  T_comp (T_tens (T_id 1) (sf_copy R)) (sf_copy R).

Local Ltac compute_copy_row :=
  let j := fresh in let k := fresh in let l := fresh in let e := fresh in
  intros i j; apply (Fin.caseS' j); [|intro k; apply (Fin.caseS' k);
    [|intro l; apply (Fin.caseS' l); [|intro e; inversion e]]];
  cbn; rewrite ?rig_mul_one_l, ?rig_mul_one_r, ?rig_mul_zero_l,
    ?rig_mul_zero_r, ?rig_add_zero_l, ?rig_add_zero_r; reflexivity.

Lemma copy_upper_entries : signal_matrix R copy_upper ≈[Mat R] (fun _ _ => rig_one R).
Proof.
  compute_copy_row.
Qed.

Lemma copy_lower_entries : signal_matrix R copy_lower ≈[Mat R] (fun _ _ => rig_one R).
Proof.
  compute_copy_row.
Qed.

Theorem exercise_5_55 : signal_matrix R copy_upper ≈[Mat R] signal_matrix R copy_lower.
Proof. etransitivity; [exact copy_upper_entries | symmetry; exact copy_lower_entries]. Qed.
End Copy.
