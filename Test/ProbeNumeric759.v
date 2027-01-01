Require Import Stdlib.ZArith.ZArith.
Require Import Stdlib.Reals.Rdefinitions.
Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Structure.Limit.Product.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Proset.
Require Import Category.Instance.Proset.Order.
Require Import Category.Instance.Proset.Limit.
Require Import Category.Instance.CMon.
Require Import Category.Instance.Met.
Require Import Category.Instance.Poset.Numeric.

(** Seven Sketches Example 1.9 (#759): the three carriers as sets. *)
Example p759_carriers :
  (carrier Nat_Setoid, carrier Z_Setoid, carrier R_Setoid) = (nat, Z, R) :=
  eq_refl.

(** The orders are the standard ones, and arrows are inequalities. *)
Example p759_z_arrow : (-3)%Z ~{Z_Proset}~> 2%Z.
Proof. cbn. apply Z.leb_le. reflexivity. Qed.
Example p759_z_no_arrow : (2%Z ~{Z_Proset}~> (-3)%Z) -> False.
Proof. cbn. intro h. apply Z.leb_le in h. discriminate. Qed.

Check (R_TotalOrder : TotalOrder Rle).
Check (Z_TotalOrder : TotalOrder Z.le).

(** Exercise 1.10 at particular integers. *)
Example p759_five_natural : nat_in_Z 5%Z := ex_intro _ 5%nat eq_refl.
Example p759_minus_one_not_natural : nat_in_Z (-1)%Z -> False.
Proof. intro h. apply comprehension_nat_nonneg in h. apply Z.leb_le in h. discriminate. Qed.
Example p759_zero_separates : nat_in_Z 0%Z /\ ~ (1 <= 0)%Z.
Proof. split; [exact (ex_intro _ 0%nat eq_refl)|]. intro h. apply Z.leb_le in h. discriminate. Qed.

(** Exercise 1.80, in both readings. *)
Check (inv_succ_infimum_zero : IsGLB Rle harm 0%R).
Check (inv_succ_meet_zero :
  IsIndexedProduct (C:=R_Proset) harm 0%R (fst inv_succ_infimum_zero)).

(** Exercise 1.1: the refutations quantify over the library's own notions
    of monotone map and additive map, not over ad hoc predicates. *)
Check (order_preserving_not_additive :
  { F : R_Proset ⟶ R_Proset &
    (forall x, F x = shift x) ∧
    (forall h : CMonHom R_Add_CMon R_Add_CMon, (forall x, h x = shift x) -> False) }).
Check (additive_not_order_preserving :
  { h : CMonHom R_Add_CMon R_Add_CMon &
    (forall x, h x = negate x) ∧
    (forall F : R_Proset ⟶ R_Proset, (forall x, F x = negate x) -> False) }).
