Require Import Category.Lib.
Require Import Category.Theory.Algebra.Rig.
Require Import Category.Instance.Met.Extended.
Require Import Category.Instance.Quantale.Cost.
Require Import Category.Theory.Algebra.Rig.Quantale.

(** The tropical rig of extended nonnegative reals (Seven Sketches,
    Example 5.39). The classical assumptions of [cost_quantale] remain
    confined to this specialization; see doc/AXIOMS.md. *)
Definition Cost_Rig : RigObject := Rig_of_Quantale cost_quantale.

Example cost_rig_one : rig_one Cost_Rig = cost_zero := eq_refl.
Example cost_rig_mul (a b : Cost) : rig_mul Cost_Rig a b = cost_plus a b := eq_refl.

Lemma cost_rig_zero : rig_zero Cost_Rig = cost_infinity.
Proof.
  apply cost_antisymmetric.
  - exact (Category.Structure.Quantale.quantale_bottom_least cost_quantale cost_infinity).
  - apply Rinf_le_RInf.
Qed.

(** The universal property of minimum in the ordinary numerical order:
    z ≤ min(a,b) exactly when z ≤ a and z ≤ b. *)
Definition cost_rig_min (a b z : Cost) :
  Rinf_le (proj1_sig z) (proj1_sig (rig_add Cost_Rig a b)) <->
  Rinf_le (proj1_sig z) (proj1_sig a) /\ Rinf_le (proj1_sig z) (proj1_sig b) :=
  quantale_add_le cost_quantale a b z.
