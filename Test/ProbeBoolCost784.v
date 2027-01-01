Require Import Category.Lib.
Require Import Category.Structure.Monoidal.Preorder.Weak.
Require Import Category.Functor.Structure.Monoidal.Preorder.
Require Import Category.Instance.Proset.Order.
Require Import Category.Instance.Quantale.Cost.
Require Import Category.Instance.Cost.
Require Import Category.Instance.Cost.Bool.

(** Boundaries of #784: Seven Sketches Exercises 2.43 and 2.44. *)

Check (bool_to_cost_strict : StrictMonoidalMonotone bool_weak cost_weak).
Check (cost_to_bool_zero_strict : StrictMonoidalMonotone cost_weak bool_weak).
Check (cost_to_bool_finite_strict : StrictMonoidalMonotone cost_weak bool_weak).

Example p784_maps :
  (stm_map _ _ bool_to_cost_strict, stm_map _ _ cost_to_bool_zero_strict,
   stm_map _ _ cost_to_bool_finite_strict)
  = (bool_to_cost, cost_to_bool_zero, cost_to_bool_finite) := eq_refl.

Example p784_lax : MonoidalMonotone cost_weak bool_weak :=
  strong_is_lax _ _ (strict_is_strong _ _ cost_to_bool_finite_strict).

Example p784_values :
  (bool_to_cost false, bool_to_cost true) = (cost_infinity, cost_zero)
  := eq_refl.

(* The direction matters: the swapped assignment is not monotone. *)
Example p784_swapped_not_monotone :
  (forall a b, bool_le a b ->
     cost_order (bool_to_cost (negb a)) (bool_to_cost (negb b))) -> False.
Proof. intro h; exact (h false true (fun _ => eq_refl)). Qed.

(* No single map answers both questions. *)
Example p784_not_equal : cost_to_bool_zero = cost_to_bool_finite -> False.
Proof.
  intro e; destruct cost_to_bool_maps_differ as [z f].
  rewrite e, f in z; discriminate z.
Qed.
