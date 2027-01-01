Require Import Stdlib.Reals.Rdefinitions.
Require Import Stdlib.Arith.PeanoNat.
Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Structure.Monoidal.Symmetric.
Require Import Category.Structure.Monoidal.Preorder.
Require Import Category.Structure.Monoidal.Preorder.OrderedMonoid.
Require Import Category.Instance.Proset.
Require Import Category.Instance.Poset.Numeric.
Require Import Category.Instance.Reals.Monoidal.

(** Seven Sketches Example 2.4 (#774). The reals instance is the recipe
    applied to an ordered monoid, in the class of Definition 2.2. *)
Example p774_instance :
  Reals_Additive_MonoidalPreorder =
  OrderedMonoid_SymmetricMonoidalPreorder Reals_Additive_OrderedMonoid := eq_refl.

Check (Reals_Additive_MonoidalPreorder : SymmetricMonoidalPreorder R_PreOrder).
Check (Reals_Additive_SymmetricMonoidal : @SymmetricMonoidal R_Proset).

Example p774_unit_tensor :
  (@smp_unit _ _ _ Reals_Additive_MonoidalPreorder,
   @smp_tensor _ _ _ Reals_Additive_MonoidalPreorder) = (0%R, Rplus) := eq_refl.

(** The recipe on the naturals returns the existing unit and tensor. *)
Example p774_nat :
  (@smp_unit _ _ _ (OrderedMonoid_SymmetricMonoidalPreorder nat_ordered_monoid),
   @smp_tensor _ _ _ (OrderedMonoid_SymmetricMonoidalPreorder nat_ordered_monoid))
  = (0%nat, Nat.add) := eq_refl.

(** Monotonicity is a real hypothesis: truncated subtraction is not
    monotone in its second argument, so it is no ordered monoid. *)
Example p774_sub_not_monotone :
  ~ (forall x y z, (x <= y)%nat -> (z - x <= z - y)%nat).
Proof. intro h. pose proof (h 0 1 1 (le_S _ _ (le_n 0)))%nat as k. inversion k. Qed.
