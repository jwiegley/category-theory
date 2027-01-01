Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.micromega.Lia.
Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Structure.Monoidal.Symmetric.
Require Import Category.Structure.Monoidal.Preorder.Weak.
Require Import Category.Structure.Monoidal.Preorder.
Require Import Category.Structure.Monoidal.Preorder.OrderedMonoid.
Require Import Category.Functor.Structure.Monoidal.Preorder.
Require Import Category.Instance.Proset.

(** * Two monoidal structures on (ℕ, ≤)

    Fong and Spivak, Seven Sketches, Example 2.30, Exercise 2.31 and
    Exercise 2.45 (1)-(2) (printed pp. 53, 56). Addition with unit 0 and
    multiplication with unit 1 are both monotone for [≤], so the recipe of
    Structure/Monoidal/Preorder/OrderedMonoid.v gives two symmetric
    monoidal preorders on the one carrier [Nat.le_preorder].
    [pow2_strict] is a strict monoidal monotone from the first to the
    second. Everything here is closed under the global context. *)

(** The additive structure is the existing [nat_addition], read as an
    ordered monoid by [nat_ordered_monoid]; no second copy is built. *)
Definition Nat_Add_OrderedMonoid : OrderedCommutativeMonoid Nat.le_preorder :=
  nat_ordered_monoid.

Definition Nat_Mul_OrderedMonoid : OrderedCommutativeMonoid Nat.le_preorder :=
  {| ocm_unit := 1%nat; ocm_op := Nat.mul;
     ocm_monotone_left := fun x y z h => Nat.mul_le_mono_r x y z h;
     ocm_unit_left := Nat.mul_1_l;
     ocm_assoc := fun x y z => eq_sym (Nat.mul_assoc x y z);
     ocm_comm := Nat.mul_comm |}.

Definition Nat_Add_MonoidalPreorder : SymmetricMonoidalPreorder Nat.le_preorder :=
  OrderedMonoid_SymmetricMonoidalPreorder Nat_Add_OrderedMonoid.

Definition Nat_Mul_MonoidalPreorder : SymmetricMonoidalPreorder Nat.le_preorder :=
  OrderedMonoid_SymmetricMonoidalPreorder Nat_Mul_OrderedMonoid.

(** Example 2.30 and Exercise 2.31 jointly: one preorder, two structures. *)
Lemma nat_add_mul_distinct :
  @smp_unit _ _ _ Nat_Add_MonoidalPreorder <>
  @smp_unit _ _ _ Nat_Mul_MonoidalPreorder.
Proof. discriminate. Qed.

Lemma nat_add_mul_tensors_distinct :
  @smp_tensor _ _ _ Nat_Add_MonoidalPreorder 2%nat 3%nat <>
  @smp_tensor _ _ _ Nat_Mul_MonoidalPreorder 2%nat 3%nat.
Proof. discriminate. Qed.

(** ** Exercise 2.45 (2) *)

Definition nat_mul_weak : WeakSymmetricMonoidalPreorder Nat.le_preorder :=
  strict_to_weak Nat_Mul_MonoidalPreorder.

(** n ↦ 2^n carries (ℕ, ≤, 0, +) to (ℕ, ≤, 1, ·) strictly. *)
Definition pow2_strict : StrictMonoidalMonotone nat_add_weak nat_mul_weak.
Proof.
  refine {| stm_map := Nat.pow 2%nat |}.
  - intros x y h. apply Nat.pow_le_mono_r; [discriminate|exact h].
  - reflexivity.
  - intros x y. cbn. symmetry. apply Nat.pow_add_r.
Defined.

Definition pow2_monoidal_monotone : MonoidalMonotone nat_add_weak nat_mul_weak :=
  strong_is_lax _ _ (strict_is_strong _ _ pow2_strict).

(** The identity is not such a monotone: 0 is not above the unit 1. *)
Lemma identity_not_add_to_mul (f : MonoidalMonotone nat_add_weak nat_mul_weak) :
  (forall n, f n = n) -> False.
Proof. intro e. pose proof (mm_unit _ _ f) as h. cbn in h. rewrite e in h. lia. Qed.
