Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.ZArith.ZArith.
Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Structure.Monoidal.Preorder.
Require Import Category.Structure.Monoidal.Preorder.OrderedMonoid.
Require Import Category.Functor.Structure.Monoidal.Preorder.
Require Import Category.Instance.Proset.
Require Import Category.Instance.Poset.Divisibility.
Require Import Category.Instance.Poset.Numeric.
Require Import Category.Instance.Nat.Monoidal.
Require Import Category.Instance.Nat.Divisibility.
Require Import Category.Instance.Int.Monoidal.

(** Seven Sketches §2.2.4 and Exercise 2.45 (#775). Both structures sit on
    the one preorder, and the additive one is the existing [nat_addition]. *)
Check (Nat_Add_MonoidalPreorder : SymmetricMonoidalPreorder Nat.le_preorder).
Check (Nat_Mul_MonoidalPreorder : SymmetricMonoidalPreorder Nat.le_preorder).

Example p775_units_tensors :
  (@smp_unit _ _ _ Nat_Add_MonoidalPreorder, @smp_tensor _ _ _ Nat_Add_MonoidalPreorder,
   @smp_unit _ _ _ Nat_Mul_MonoidalPreorder, @smp_tensor _ _ _ Nat_Mul_MonoidalPreorder)
  = (0%nat, Nat.add, 1%nat, Nat.mul) := eq_refl.

Example p775_add_is_existing :
  (@smp_unit _ _ _ Nat_Add_MonoidalPreorder, @smp_tensor _ _ _ Nat_Add_MonoidalPreorder)
  = (@smp_unit _ _ _ nat_addition, @smp_tensor _ _ _ nat_addition) := eq_refl.

Example p775_divisibility :
  (@smp_unit _ _ _ Divisibility_Mul_MonoidalPreorder,
   @smp_tensor _ _ _ Divisibility_Mul_MonoidalPreorder) = (1%nat, Nat.mul) := eq_refl.

(** The witnesses of the two refutations, computed. *)
Example p775_add_witness :
  (divisibilityb 1 1, divisibilityb 1 2, divisibilityb (1 + 1) (1 + 2))
  = (true, true, false) := eq_refl.
Example p775_z_witness :
  ((-1 <=? 0)%Z, ((-1) * (-1) <=? 0 * 0)%Z) = (true, false) := eq_refl.

(** The exhibited monoidal monotone, at values. *)
Example p775_pow2 : (pow2_strict 0, pow2_strict 3, pow2_strict 10)%nat
  = (1, 8, 1024)%nat := eq_refl.
Check (pow2_monoidal_monotone : MonoidalMonotone nat_add_weak nat_mul_weak).
