Require Import Stdlib.ZArith.ZArith.
Require Import Stdlib.micromega.Lia.
Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Structure.Monoidal.Symmetric.
Require Import Category.Structure.Monoidal.Preorder.Weak.
Require Import Category.Structure.Monoidal.Preorder.
Require Import Category.Structure.Monoidal.Preorder.OrderedMonoid.
Require Import Category.Instance.Poset.Numeric.

(** * Multiplication is not monoidal for (ℤ, ≤)

    Fong and Spivak, Seven Sketches, Exercise 2.45 (3) (printed p. 56).
    The carrier is [Z_PreOrder] of Instance/Poset/Numeric.v. The witness
    is -1 ≤ 0 twice, against (-1)·(-1) ≤ 0·0. Everything here is closed
    under the global context. *)

(** Multiplication is not monotone for ≤ on ℤ. *)
Theorem Z_mul_not_monotone :
  (forall x y z w : Z, (x <= y)%Z -> (z <= w)%Z -> (x * z <= y * w)%Z) -> False.
Proof. intro h. pose proof (h (-1) 0 (-1) 0 ltac:(lia) ltac:(lia))%Z. lia. Qed.

Corollary Z_mul_not_monoidal (D : SymmetricMonoidalPreorder Z_PreOrder) :
  (forall x y, @smp_tensor _ _ _ D x y = (x * y)%Z) -> False.
Proof.
  intro e. apply Z_mul_not_monotone. intros x y z w h k.
  rewrite <- !e. exact (@smp_monotone _ _ _ D x y z w h k).
Qed.
