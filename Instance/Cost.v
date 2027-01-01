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
Require Import Stdlib.Reals.Reals.

(** * Cost, the monoidal preorder of distances, and its opposite

    Seven Sketches Example 2.37 and Exercise 2.40 (printed pp. 54-55).
    The carrier [0, oo], its order and its addition are those of
    Instance/Quantale/Cost.v, where [cost_monoidal] is an instance of the
    ordered-monoid recipe. This file adds totality, the clauses of
    Definition 2.2 by name, and the opposite.

    THE ORDER IS REVERSED: [cost_order a b] means a >= b as distances, so
    infinity is the BOTTOM element and zero is the top.

    [Cost_op_identification] answers Exercise 2.40: the opposite has the
    usual order [cost_le], the same unit and the same tensor. Its monoidal
    structure is the general [Symmetric_op], not a new construction.

    AXIOMS. Inherited from the classical real line and from [cost_ext];
    listed by constant in doc/AXIOMS.md. This file adds none. *)

Definition Cost_TotalOrder : TotalOrder cost_order.
Proof.
  refine {| total_preorder := cost_preorder;
            total_antisym := cost_antisymmetric |}.
  intros [[a|] Ha] [[b|] Hb]; unfold comparable, cost_order; cbn.
  - destruct (Rle_dec b a) as [h|h]; [left; exact h|].
    right; exact (Rlt_le _ _ (Rnot_le_lt _ _ h)).
  - right; exact Logic.I.
  - left; exact Logic.I.
  - left; exact Logic.I.
Defined.

Lemma cost_infinity_bottom (a : Cost) : cost_order cost_infinity a.
Proof. exact (Rinf_le_RInf (proj1_sig a)). Qed.

Lemma cost_zero_top (a : Cost) : cost_order a cost_zero.
Proof. exact (proj2_sig a). Qed.

Definition Cost_SymmetricMonoidalPreorder :
  SymmetricMonoidalPreorder cost_preorder := cost_monoidal.

Definition Cost_SymmetricMonoidal : @SymmetricMonoidal (Proset cost_preorder) :=
  OrderedMonoid_SymmetricMonoidal Cost_OrderedMonoid.

Example cost_unit_tensor :
  (@I _ Cost_SymmetricMonoidal,
   fun x y : Cost => (x ⨂[Cost_SymmetricMonoidal] y)%object)
  = (cost_zero, cost_plus) := eq_refl.

Lemma cost_plus_infinity (a : Cost) : cost_plus a cost_infinity = cost_infinity.
Proof. destruct a as [[a|] Ha]; apply cost_ext; reflexivity. Qed.

Lemma cost_plus_monotone (x y z w : Cost) :
  cost_order x y -> cost_order z w ->
  cost_order (cost_plus x z) (cost_plus y w).
Proof. exact (@smp_monotone _ _ _ Cost_SymmetricMonoidalPreorder x y z w). Qed.

Lemma cost_plus_unit (x : Cost) :
  cost_plus cost_zero x = x /\ cost_plus x cost_zero = x.
Proof.
  split; [exact (@smp_unit_left _ _ _ Cost_SymmetricMonoidalPreorder x)
         |exact (@smp_unit_right _ _ _ Cost_SymmetricMonoidalPreorder x)].
Qed.

Lemma cost_plus_assoc (x y z : Cost) :
  cost_plus (cost_plus x y) z = cost_plus x (cost_plus y z).
Proof. exact (@smp_assoc _ _ _ Cost_SymmetricMonoidalPreorder x y z). Qed.

Lemma cost_plus_comm (x y : Cost) : cost_plus x y = cost_plus y x.
Proof. exact (@smp_comm _ _ _ Cost_SymmetricMonoidalPreorder x y). Qed.

Definition cost_le (a b : Cost) : Prop := Rinf_le (proj1_sig a) (proj1_sig b).

Definition Cost_op_SymmetricMonoidal :
  @SymmetricMonoidal ((Proset cost_preorder)^op) :=
  @Symmetric_op _ Cost_SymmetricMonoidal.

Theorem Cost_op_identification :
  ((forall a b : Cost, (a ~{(Proset cost_preorder)^op}~> b) = cost_le a b) *
   (@I _ Cost_op_SymmetricMonoidal = cost_zero) *
   (forall a b : Cost,
     (a ⨂[Cost_op_SymmetricMonoidal] b)%object = cost_plus a b))%type.
Proof. repeat split. Qed.
