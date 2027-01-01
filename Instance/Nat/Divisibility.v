Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.micromega.Lia.
Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Structure.Monoidal.Symmetric.
Require Import Category.Structure.Monoidal.Preorder.Weak.
Require Import Category.Structure.Monoidal.Preorder.
Require Import Category.Structure.Monoidal.Preorder.OrderedMonoid.
Require Import Category.Instance.Proset.
Require Import Category.Instance.Poset.Divisibility.

(** * Divisibility under multiplication, and not under addition

    Fong and Spivak, Seven Sketches, Example 2.32 and Exercise 2.33
    (printed pp. 53-54). The preorder is [divisibility_preorder] of
    Instance/Poset/Divisibility.v. Multiplication with unit 1 is monotone
    for it; addition is not, by the witness 1 | 1 and 1 | 2 against
    2 | 3. Everything here is closed under the global context. *)

(** The book's argument: x·p = y gives (x·z)·p = y·z. *)
Lemma divide_mul_monotone_left (x y z : nat) :
  Nat.divide x y -> Nat.divide (x * z) (y * z).
Proof. intros [p e]. exists p. subst. lia. Qed.

Definition Divisibility_Mul_OrderedMonoid :
  OrderedCommutativeMonoid divisibility_preorder :=
  {| ocm_unit := 1%nat; ocm_op := Nat.mul;
     ocm_monotone_left := divide_mul_monotone_left;
     ocm_unit_left := Nat.mul_1_l;
     ocm_assoc := fun x y z => eq_sym (Nat.mul_assoc x y z);
     ocm_comm := Nat.mul_comm |}.

Definition Divisibility_Mul_MonoidalPreorder :
  SymmetricMonoidalPreorder divisibility_preorder :=
  OrderedMonoid_SymmetricMonoidalPreorder Divisibility_Mul_OrderedMonoid.

(** Exercise 2.33: addition is not monotone for divisibility. *)
Theorem divides_add_not_monotone :
  (forall x y z w, Nat.divide x y -> Nat.divide z w ->
     Nat.divide (x + z) (y + w)) -> False.
Proof.
  intro h.
  exact (two_does_not_divide_three
           (h 1 1 1 2 (Nat.divide_refl 1) (Nat.divide_1_l 2))%nat).
Qed.

Corollary divisibility_add_not_monoidal
    (D : SymmetricMonoidalPreorder divisibility_preorder) :
  (forall x y, @smp_tensor _ _ _ D x y = (x + y)%nat) -> False.
Proof.
  intro e. apply divides_add_not_monotone. intros x y z w h k.
  rewrite <- !e. exact (@smp_monotone _ _ _ D x y z w h k).
Qed.
