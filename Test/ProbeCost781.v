Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Construction.Opposite.
Require Import Category.Construction.Opposite.Monoidal.
Require Import Category.Structure.Monoidal.
Require Import Category.Structure.Monoidal.Symmetric.
Require Import Category.Structure.Monoidal.Preorder.
Require Import Category.Structure.Monoidal.Preorder.OrderedMonoid.
Require Import Category.Instance.Proset.
Require Import Category.Instance.Proset.Order.
Require Import Category.Instance.Met.Extended.
Require Import Category.Instance.Quantale.Cost.
Require Import Category.Instance.Cost.
Require Import Stdlib.Reals.Reals.
Require Import Stdlib.micromega.Lra.

(** Boundaries of #781: Seven Sketches Example 2.37 and Exercise 2.40. *)

Check (Cost_TotalOrder : TotalOrder cost_order).
Check (Cost_SymmetricMonoidalPreorder : SymmetricMonoidalPreorder cost_preorder).

Example cost_from_recipe : Cost_SymmetricMonoidalPreorder =
  OrderedMonoid_SymmetricMonoidalPreorder Cost_OrderedMonoid := eq_refl.

Example cost_op_from_generic : Cost_op_SymmetricMonoidal =
  @Symmetric_op _ Cost_SymmetricMonoidal := eq_refl.

(* The order is reversed, and strictly so at the two extremes. *)
Example cost_order_reversed (a b : Cost) : cost_order a b = cost_le b a := eq_refl.

Example cost_infinity_not_top : cost_order cost_zero cost_infinity -> False.
Proof. exact (fun h => h). Qed.

Definition cost_one : Cost := exist _ (RFin 1) Rle_0_1.

Example cost_one_strict :
  cost_order cost_one cost_zero /\ (cost_order cost_zero cost_one -> False).
Proof. split; [exact Rle_0_1 | unfold cost_order; cbn; lra]. Qed.

(* In the opposite the arrow runs from zero to one, and not back. *)
Example cost_op_arrow : cost_zero ~{(Proset cost_preorder)^op}~> cost_one.
Proof. exact Rle_0_1. Qed.

Example cost_op_no_arrow :
  (cost_one ~{(Proset cost_preorder)^op}~> cost_zero) -> False.
Proof. cbn; unfold cost_order; cbn; lra. Qed.

Example cost_one_plus_one :
  proj1_sig (cost_plus cost_one cost_one) = RFin (1 + 1) := eq_refl.
