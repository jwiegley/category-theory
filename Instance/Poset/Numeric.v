Require Import Stdlib.ZArith.ZArith.
Require Import Stdlib.Reals.Rdefinitions.
Require Import Stdlib.Reals.Raxioms.
Require Import Stdlib.Reals.RIneq.
Require Import Stdlib.Reals.Rfunctions.
Require Import Stdlib.micromega.Lra.
Require Import Stdlib.micromega.Lia.
Require Import Category.Lib.
Require Import Category.Lib.Setoid.Propositional.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Structure.Limit.Product.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Proset.
Require Import Category.Instance.Proset.Order.
Require Import Category.Instance.Proset.Limit.
Require Import Category.Instance.CMon.
Require Import Category.Instance.Met.

Generalizable All Variables.

(** * The integers and the reals as ordered carriers

    Fong and Spivak, Seven Sketches: Exercise 1.1 (order and addition
    clauses), Example 1.9 and Exercise 1.10, Example 1.47 and Exercise
    1.48, and Exercise 1.80.

    [Z] and [R] are given as setoids under Leibniz equality ([Z_Setoid]
    here; [R_Setoid] and [Nat_Setoid] are those of Instance/Met.v), as
    prosets under their standard orders, and as [TotalOrder]s.

    AXIOMS. [R] is the standard library's classical real line. Of the 28
    named constants here, 9 are closed under the global context (the
    integer-side ones and [R_PropEquiv]), 7 carry
    [ClassicalDedekindReals.sig_forall_dec] alone, and 12 carry it together
    with [functional_extensionality_dep]; doc/AXIOMS.md lists each group by
    name. This file adds no axiom of its own.

    NOT HERE. The metric-preservation clause of Exercise 1.1 needs
    Lawvere metric spaces, which is Chapter 2 material (#787). *)

(** ** Carriers *)

Definition Z_Setoid : SetoidObject :=
  {| carrier := Z; is_setoid := {| equiv := @eq Z |} |}.

Definition Z_PreOrder : RelationClasses.PreOrder Z.le :=
  RelationClasses.Build_PreOrder _ Z.le_refl Z.le_trans.

Definition R_PreOrder : RelationClasses.PreOrder Rle :=
  RelationClasses.Build_PreOrder _ Rle_refl Rle_trans.

Definition Z_Proset : Category := Proset Z_PreOrder.
Definition R_Proset : Category := Proset R_PreOrder.

Definition Z_TotalOrder : TotalOrder Z.le := {|
  total_preorder := Z_PreOrder;
  total_antisym := Z.le_antisymm;
  total_comparable := fun x y =>
    match Z_le_gt_dec x y with
    | left h => inl h
    | right h => inr (Z.lt_le_incl _ _ (Z.gt_lt _ _ h))
    end
|}.

(** Exercise 1.48. *)
Definition R_TotalOrder : TotalOrder Rle := {|
  total_preorder := R_PreOrder;
  total_antisym := Rle_antisym;
  total_comparable := fun x y =>
    match Rle_dec x y with
    | left h => inl h
    | right h => inr (Rlt_le _ _ (Rnot_le_lt _ _ h))
    end
|}.

(** ** Exercise 1.10 *)

Definition nat_in_Z (z : Z) : Prop := exists n : nat, Z.of_nat n = z.

Lemma comprehension_nat_nonneg (z : Z) : nat_in_Z z ↔ (0 <= z)%Z.
Proof.
  split.
  - intros [n e]; subst; apply Nat2Z.is_nonneg.
  - intro h; exists (Z.to_nat z); now apply Z2Nat.id.
Qed.

Lemma comprehension_nat_not_positive :
  (∀ z : Z, nat_in_Z z ↔ (1 <= z)%Z) → False.
Proof.
  intro h. pose proof (fst (h 0%Z) (ex_intro _ 0%nat eq_refl)). lia.
Qed.

Lemma comprehension_empty (z : Z) : (1 < z < 2)%Z → False.
Proof. lia. Qed.

(** ** Exercise 1.80 *)

(** The sequence 1/(n+1) is [harm] of Instance/Met.v, whose archimedean
    modulus [harm_mod_spec] gives the greatest-lower-bound clause. *)
Theorem inv_succ_infimum_zero : IsGLB Rle harm 0%R.
Proof.
  split.
  - intro n; apply Rlt_le, harm_pos.
  - intros b hb.
    destruct (Rle_dec b 0) as [h|h]; [exact h|exfalso].
    apply Rnot_le_lt in h.
    pose proof (harm_mod_spec b h) as hlt.
    pose proof (hb (harm_mod b)) as hle.
    lra.
Qed.

(** The same statement as a universal property. *)
Definition inv_succ_meet_zero :
  IsIndexedProduct (C:=R_Proset) harm 0%R (fst inv_succ_infimum_zero) :=
  Proset_IsIndexedProduct R_PreOrder harm 0%R inv_succ_infimum_zero.

(** ** Exercise 1.1 *)

Definition R_PropEquiv : PropEquiv (is_setoid R_Setoid) :=
  @PropEquiv_of_relation R (is_setoid R_Setoid) (@eq R)
    (fun _ _ h => h) (fun _ _ h => h).

Definition R_Add_CMon : CMonObject.
Proof.
  refine (@Build_CMonObject R_Setoid (0%R : carrier R_Setoid) Rplus
            _ Rplus_assoc Rplus_comm Rplus_0_l R_PropEquiv).
Defined.

Definition R_order_preserving (f : R → R) : Prop :=
  ∀ x y, (x <= y)%R → (f x <= f y)%R.

Definition R_additive (f : R → R) : Prop :=
  f 0%R = 0%R /\ ∀ x y, f (x + y)%R = (f x + f y)%R.

Definition R_monotone_functor (f : R → R) (m : R_order_preserving f) :
  R_Proset ⟶ R_Proset.
Proof.
  refine (@Build_Functor R_Proset R_Proset f m _ _ _).
  - intros x y g h e; exact Logic.I.
  - intros; exact Logic.I.
  - intros; exact Logic.I.
Defined.

Definition R_additive_hom (f : R → R) (a : R_additive f) :
  CMonHom R_Add_CMon R_Add_CMon.
Proof.
  unshelve refine (@Build_CMonHom R_Add_CMon R_Add_CMon
    (@Build_SetoidMorphism R (is_setoid R_Setoid) R (is_setoid R_Setoid) f _)
    (proj1 a) (proj2 a)).
Defined.

Definition shift (x : R) : R := (x + 1)%R.
Definition negate (x : R) : R := (- x)%R.

Lemma shift_order_preserving : R_order_preserving shift.
Proof. unfold R_order_preserving, shift; intros; lra. Qed.

Lemma shift_not_additive : R_additive shift → False.
Proof. unfold R_additive, shift; intros [h _]; lra. Qed.

Lemma negate_additive : R_additive negate.
Proof. unfold R_additive, negate; split; intros; lra. Qed.

Lemma negate_not_order_preserving : R_order_preserving negate → False.
Proof.
  unfold R_order_preserving, negate; intro h.
  pose proof (h 0%R 1%R ltac:(lra)). lra.
Qed.

(** Refutations against the library notions themselves. *)
Theorem order_preserving_not_additive :
  { F : R_Proset ⟶ R_Proset &
    (∀ x, F x = shift x) ∧
    (∀ h : CMonHom R_Add_CMon R_Add_CMon, (∀ x, h x = shift x) → False) }.
Proof.
  exists (R_monotone_functor shift shift_order_preserving); split.
  - reflexivity.
  - intros h e. pose proof (cmon_map_zero h) as z. cbn in z.
    rewrite e in z. unfold shift in z. lra.
Qed.

Theorem additive_not_order_preserving :
  { h : CMonHom R_Add_CMon R_Add_CMon &
    (∀ x, h x = negate x) ∧
    (∀ F : R_Proset ⟶ R_Proset, (∀ x, F x = negate x) → False) }.
Proof.
  exists (R_additive_hom negate negate_additive); split.
  - reflexivity.
  - intros F e.
    pose proof (@fmap _ _ F 0%R 1%R ltac:(cbn; lra)) as h.
    cbn in h. rewrite !e in h. unfold negate in h. lra.
Qed.

Definition identity_both :
  (R_Proset ⟶ R_Proset) * CMonHom R_Add_CMon R_Add_CMon.
Proof.
  split.
  - exact (R_monotone_functor (fun x => x) (fun _ _ h => h)).
  - refine (R_additive_hom (fun x => x) _); split; intros; reflexivity.
Defined.
