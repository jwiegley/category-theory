Require Import Stdlib.ZArith.ZArith.
Require Import Stdlib.Reals.Rdefinitions.
Require Import Stdlib.Reals.Raxioms.
Require Import Category.Lib.
Require Import Category.Structure.Monoidal.Preorder.
Require Import Category.Functor.Structure.Monoidal.Preorder.
Require Import Category.Instance.Poset.Numeric.
Require Import Category.Instance.Reals.Monoidal.
Require Import Category.Instance.Nat.Monoidal.
Require Import Category.Instance.Poset.Numeric.Monoidal.

(** Seven Sketches Example 2.42 (#783). Both monotones are inhabitants of
    the library records, over the existing bases. *)
Check (nat_into_R_strict_monotone :
  StrictMonoidalMonotone nat_add_base reals_add_weak).
Check (floor_lax_monotone : MonoidalMonotone reals_add_weak Z_add_weak).

Example p783_bases :
  (@smp_unit _ _ _ Reals_Additive_MonoidalPreorder,
   @smp_tensor _ _ _ Reals_Additive_MonoidalPreorder,
   @smp_unit _ _ _ Z_Add_MonoidalPreorder,
   @smp_tensor _ _ _ Z_Add_MonoidalPreorder) = (0%R, Rplus, 0%Z, Z.add) := eq_refl.

Example p783_underlying_maps :
  (stm_map _ _ nat_into_R_strict_monotone, mm_map _ _ floor_lax_monotone)
  = (INR, floorZ) := eq_refl.

(** The separating values at x = y = 1/2. *)
Example p783_separation :
  (floorZ (/ 2) + floorZ (/ 2))%Z = 0%Z /\ floorZ (/ 2 + / 2) = 1%Z.
Proof. rewrite floorZ_half, floorZ_two_halves. split; reflexivity. Qed.

(** The refutations quantify over every structure on the given map. *)
Check (floor_not_strong :
  forall f : StrongMonoidalMonotone reals_add_weak Z_add_weak,
    (forall x, f x = floorZ x) -> False).
Check (clamped_floor_not_lax :
  forall f : MonoidalMonotone reals_add_weak nat_add_base,
    (forall x, f x = floorN x) -> False).

(** Floor after the inclusion returns the natural number. *)
Example p783_floor_inclusion : floorZ (INR 7) = 7%Z := floorZ_INR 7.
