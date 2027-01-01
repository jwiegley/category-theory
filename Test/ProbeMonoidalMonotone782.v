Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Functor.Bifunctor.
Require Import Category.Structure.Thin.
Require Import Category.Structure.Monoidal.
Require Import Category.Structure.Monoidal.Preorder.Weak.
Require Import Category.Structure.Monoidal.Preorder.
Require Import Category.Functor.Structure.Monoidal.
Require Import Category.Functor.Structure.Monoidal.Oplax.
Require Import Category.Functor.Structure.Monoidal.Preorder.
Require Import Category.Instance.Proset.
From Stdlib Require Import Arith.PeanoNat Lia.

(** Seven Sketches Definition 2.41 (#782). The lax class is built from
    the two comparisons alone; [square_not_strong] in the library shows
    that nothing forces them to be invertible. *)
Check (@lax_of_comparisons : forall C D MC MD F, Thin D ->
         @LaxComparisons C D MC MD F -> @LaxMonoidalFunctor C D MC MD F).

(** The oplax comparisons point the other way in both clauses. *)
Check (@oplax_pure : forall C D MC MD F, @OplaxMonoidalFunctor C D MC MD F ->
         F (@I C MC) ~{D}~> @I D MD).
Check (@oplax_ap : forall C D MC MD F, @OplaxMonoidalFunctor C D MC MD F ->
         forall x y, F (x ⨂ y)%object ~{D}~> (F x ⨂ F y)%object).

(** Round trips on the underlying map are definitional. *)
Example p782_round (f : MonoidalMonotone nat_add_weak nat_add_weak) (n : nat) :
  monotone_of_lax _ _ (lax_of_monotone _ _ f) n = f n := eq_refl.

Example p782_oplax_round
    (f : OplaxMonoidalMonotone nat_add_weak nat_add_weak) (n : nat) :
  monotone_of_oplax _ _ (oplax_of_monotone _ _ f) n = f n := eq_refl.

(** Each level has a witness. Lax is separated from strong and oplax from
    lax; strong is not separated from strict on this antisymmetric base. *)
Example p782_strict_values :
  (double_strict 0, double_strict 3)%nat = (0, 6)%nat := eq_refl.
Example p782_lax_values : (square_lax 2, square_lax 3)%nat = (4, 9)%nat := eq_refl.
Example p782_oplax_values : (cap_oplax 0, cap_oplax 5)%nat = (0, 1)%nat := eq_refl.

Example p782_strong_from_strict :
  StrongMonoidalMonotone nat_add_weak nat_add_weak :=
  strict_is_strong _ _ double_strict.
Example p782_lax_from_strict : MonoidalMonotone nat_add_weak nat_add_weak :=
  strong_is_lax _ _ (strict_is_strong _ _ double_strict).

(** Squaring has no reverse tensor comparison at (1,1): 4 ≤ 2 is false. *)
Example p782_square_gap : ~ ((1 + 1) * (1 + 1) <= 1 * 1 + 1 * 1)%nat.
Proof. cbn; lia. Qed.

(** The cap has no lax tensor comparison at (1,1): 2 ≤ 1 is false. *)
Example p782_cap_gap : ~ (Nat.min 1 1 + Nat.min 1 1 <= Nat.min (1 + 1) 1)%nat.
Proof. cbn; lia. Qed.

(** The lax functor obtained from squaring is an actual instance of the
    library class between the two prosets. *)
Example p782_square_functor :
  { F : Proset Nat.le_preorder ⟶ Proset Nat.le_preorder &
    @LaxMonoidalFunctor _ _ (weak_preorder_monoidal nat_add_weak)
                        (weak_preorder_monoidal nat_add_weak) F } :=
  lax_of_monotone _ _ square_lax.
