Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Instance.Proset.
Require Import Category.Structure.Monoidal.Symmetric.
Require Import Category.Structure.Monoidal.Preorder.Weak.
Require Import Category.Structure.Monoidal.Preorder.
Require Import Stdlib.Classes.RelationClasses.
Require Import Stdlib.Relations.Relation_Definitions.

(** * Ordered commutative monoids give symmetric monoidal preorders

    Fong and Spivak, Seven Sketches, Definition 2.2 and Example 2.4
    (printed pp. 41-42). A commutative monoid on a preordered type whose
    operation is monotone is a symmetric monoidal preorder. The record asks
    for monotonicity in one argument and the left unit law only; the other
    halves follow from commutativity. The result is built with the smart
    constructor of [Structure/Monoidal/Preorder.v], so it is the same
    [SymmetricMonoidalPreorder] class and not a parallel one.

    Conversely every symmetric monoidal preorder is one of these
    ([OrderedMonoid_of_smp]); the round trip on unit and tensor is
    [eq_refl]. Equality of records or proof fields is not claimed. *)

(** An ordered commutative monoid: a commutative monoid on a preordered
    type whose operation is monotone in each argument separately. *)
Record OrderedCommutativeMonoid {A : Type} {R : relation A}
    (P : PreOrder R) : Type := {
  ocm_unit : A;
  ocm_op : A -> A -> A;
  ocm_monotone_left : forall x y z, R x y -> R (ocm_op x z) (ocm_op y z);
  ocm_unit_left : forall x, ocm_op ocm_unit x = x;
  ocm_assoc : forall x y z, ocm_op (ocm_op x y) z = ocm_op x (ocm_op y z);
  ocm_comm : forall x y, ocm_op x y = ocm_op y x
}.

Arguments ocm_unit {A R P} _.
Arguments ocm_op {A R P} _ _ _.
Arguments ocm_monotone_left {A R P} _ _ _ _ _.
Arguments ocm_unit_left {A R P} _ _.
Arguments ocm_assoc {A R P} _ _ _ _.
Arguments ocm_comm {A R P} _ _ _.

Section Recipe.
  Context {A : Type} {R : relation A} {P : PreOrder R}
          (M : OrderedCommutativeMonoid P).

  Lemma ocm_monotone_right (x y z : A) :
    R x y -> R (ocm_op M z x) (ocm_op M z y).
  Proof.
    intro h. rewrite (ocm_comm M z x), (ocm_comm M z y).
    exact (ocm_monotone_left M x y z h).
  Qed.

  (** Clause (a) of Seven Sketches Definition 2.2. *)
  Lemma ocm_monotone (x y z w : A) :
    R x y -> R z w -> R (ocm_op M x z) (ocm_op M y w).
  Proof using P.
    intros h k.
    exact (@PreOrder_Transitive A R P _ _ _
             (ocm_monotone_left M x y z h) (ocm_monotone_right z w y k)).
  Qed.

  Lemma ocm_unit_right (x : A) : ocm_op M x (ocm_unit M) = x.
  Proof. rewrite ocm_comm. apply ocm_unit_left. Qed.

  Definition OrderedMonoid_SymmetricMonoidalPreorder :
    SymmetricMonoidalPreorder P :=
    symmetric_monoidal_preorder P (ocm_unit M) (ocm_op M) ocm_monotone
      (ocm_unit_left M) ocm_unit_right (ocm_assoc M) (ocm_comm M).

  Definition OrderedMonoid_SymmetricMonoidal : @SymmetricMonoidal (Proset P) :=
    smp_symmetric OrderedMonoid_SymmetricMonoidalPreorder.
End Recipe.

(** Every symmetric monoidal preorder arises this way. *)
Definition OrderedMonoid_of_smp {A : Type} {R : relation A} {P : PreOrder R}
    (D : SymmetricMonoidalPreorder P) : OrderedCommutativeMonoid P :=
  {| ocm_unit := smp_unit; ocm_op := smp_tensor;
     ocm_monotone_left := fun x y z h =>
       smp_monotone x y z z h (@PreOrder_Reflexive A R P z);
     ocm_unit_left := smp_unit_left; ocm_assoc := smp_assoc;
     ocm_comm := smp_comm |}.

Example ordered_monoid_round {A : Type} {R : relation A} {P : PreOrder R}
    (D : SymmetricMonoidalPreorder P) :
  (@smp_unit _ _ _ (OrderedMonoid_SymmetricMonoidalPreorder (OrderedMonoid_of_smp D)),
   @smp_tensor _ _ _ (OrderedMonoid_SymmetricMonoidalPreorder (OrderedMonoid_of_smp D)))
  = (@smp_unit _ _ _ D, @smp_tensor _ _ _ D) := eq_refl.

Definition nat_ordered_monoid : OrderedCommutativeMonoid PeanoNat.Nat.le_preorder :=
  OrderedMonoid_of_smp nat_addition.
