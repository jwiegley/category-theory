Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Structure.Monoidal.
Require Import Category.Structure.Monoidal.Preorder.
Require Import Category.Structure.Monoidal.Preorder.Weak.
Require Import Category.Functor.Structure.Monoidal.Preorder.
Require Import Category.Instance.Proset.Order.
Require Import Category.Instance.Two.
Require Import Category.Instance.Two.Monoidal.
Require Import Category.Instance.Met.Extended.
Require Import Category.Instance.Quantale.Bool.
Require Import Category.Instance.Quantale.Cost.
Require Import Category.Instance.Cost.
Require Import Stdlib.Reals.Reals.
Require Import Stdlib.micromega.Lra.

(** * The monoidal monotones between Bool and Cost

    Seven Sketches §2.2.5, Exercises 2.43 and 2.44 (printed p. 56).

    [bool_to_cost] sends false to infinity and true to zero. Back again,
    [cost_to_bool_zero] asks whether a cost is zero and
    [cost_to_bool_finite] whether it is finite. All three underlie STRICT
    monoidal monotones, the constants with the suffix [_strict], so every question of the two exercises has a
    positive answer and there is nothing to refute. The two maps back
    are different ([cost_to_bool_maps_differ], at cost one); they are the
    base changes from Cost to Bool.

    The order of Cost is reversed: infinity is its bottom, as false is
    the bottom of Bool.

    Bool here is [bool_tensor] of Instance/Quantale/Bool.v, a preorder on
    [bool], because the monotone records are stated over preorders.
    [bool_two_order], [bool_two_unit] and [bool_two_tensor] compare it
    with the walking arrow [_2] and its [Two_Monoidal].

    AXIOMS. The Cost side inherits those of Instance/Cost.v, listed by
    constant in doc/AXIOMS.md. This file adds none. *)

(** ** Bool and the walking arrow *)

Definition two_of_bool (b : bool) : TwoObj := if b then TwoY else TwoX.

Definition bool_two_order (a b : bool) :
  bool_le a b ↔ (two_of_bool a ~{_2}~> two_of_bool b).
Proof.
  destruct a, b; split; intro h; cbn in *.
  - exact TwoIdY.
  - intro e; exact e.
  - discriminate (h eq_refl).
  - destruct (TwoHom_Y_X_absurd h).
  - exact TwoXY.
  - intro e; reflexivity.
  - exact TwoIdX.
  - intro e; exact e.
Defined.

Example bool_two_unit :
  two_of_bool (@smp_unit _ _ _ bool_tensor) = @I _ Two_Monoidal := eq_refl.

Lemma bool_two_tensor (a b : bool) :
  two_of_bool (@smp_tensor _ _ _ bool_tensor a b) =
    (two_of_bool a ⨂[Two_Monoidal] two_of_bool b)%object.
Proof. destruct a, b; reflexivity. Qed.

(** ** The maps *)

Definition bool_weak := strict_to_weak bool_tensor.
Definition cost_weak := strict_to_weak Cost_SymmetricMonoidalPreorder.

Definition bool_to_cost (b : bool) : Cost :=
  if b then cost_zero else cost_infinity.

Definition cost_to_bool_zero (a : Cost) : bool :=
  match proj1_sig a with
  | RFin r => if Req_EM_T r 0 then true else false
  | RInf => false
  end.

Definition cost_to_bool_finite (a : Cost) : bool :=
  match proj1_sig a with RFin _ => true | RInf => false end.

(** ** Exercise 2.43 *)

Definition bool_to_cost_strict : StrictMonoidalMonotone bool_weak cost_weak.
Proof.
  refine {| stm_map := bool_to_cost |}.
  - intros [] [] h; unfold cost_order; cbn.
    + exact (Rle_refl 0).
    + discriminate (h eq_refl).
    + exact Logic.I.
    + exact Logic.I.
  - reflexivity.
  - intros [] []; apply cost_ext; cbn; try reflexivity.
    now rewrite Rplus_0_l.
Defined.

Lemma bool_to_cost_monotone (a b : bool) :
  bool_le a b -> cost_order (bool_to_cost a) (bool_to_cost b).
Proof. exact (stm_monotone _ _ bool_to_cost_strict a b). Qed.

Lemma bool_to_cost_unit : cost_zero = bool_to_cost true.
Proof. exact (stm_unit _ _ bool_to_cost_strict). Qed.

Lemma bool_to_cost_tensor (a b : bool) :
  cost_plus (bool_to_cost a) (bool_to_cost b) = bool_to_cost (andb a b).
Proof. exact (stm_tensor _ _ bool_to_cost_strict a b). Qed.

(** ** Exercise 2.44: is the cost zero? *)

Definition cost_to_bool_zero_strict : StrictMonoidalMonotone cost_weak bool_weak.
Proof.
  refine {| stm_map := cost_to_bool_zero |}.
  - intros [[x|] hx] [[y|] hy]; unfold cost_order, bool_le, cost_to_bool_zero;
      cbn in *; intros h e; try contradiction; try discriminate e.
    destruct (Req_EM_T x 0); [|discriminate e].
    destruct (Req_EM_T y 0); [reflexivity|exfalso; lra].
  - unfold cost_to_bool_zero; cbn; destruct (Req_EM_T 0 0); [reflexivity|lra].
  - intros [[x|] hx] [[y|] hy]; unfold cost_to_bool_zero; cbn in *;
      repeat destruct (Req_EM_T _ _); cbn; try reflexivity; exfalso; lra.
Defined.

Lemma cost_to_bool_zero_monotone (a b : Cost) :
  cost_order a b -> bool_le (cost_to_bool_zero a) (cost_to_bool_zero b).
Proof. exact (stm_monotone _ _ cost_to_bool_zero_strict a b). Qed.

Lemma cost_to_bool_zero_unit : true = cost_to_bool_zero cost_zero.
Proof. exact (stm_unit _ _ cost_to_bool_zero_strict). Qed.

Lemma cost_to_bool_zero_tensor (a b : Cost) :
  andb (cost_to_bool_zero a) (cost_to_bool_zero b) =
    cost_to_bool_zero (cost_plus a b).
Proof. exact (stm_tensor _ _ cost_to_bool_zero_strict a b). Qed.

(** The defining property: true exactly at zero. *)
Lemma cost_to_bool_zero_spec (a : Cost) :
  cost_to_bool_zero a = true <-> a = cost_zero.
Proof.
  split.
  - destruct a as [[x|] hx]; unfold cost_to_bool_zero; cbn; [|discriminate].
    destruct (Req_EM_T x 0) as [e|]; [|discriminate].
    intros _; apply cost_ext; cbn; now rewrite e.
  - intros ->; symmetry; exact cost_to_bool_zero_unit.
Qed.

(** ** Exercise 2.44: is the cost finite? *)

Definition cost_to_bool_finite_strict : StrictMonoidalMonotone cost_weak bool_weak.
Proof.
  refine {| stm_map := cost_to_bool_finite |}.
  - intros [[x|] hx] [[y|] hy]; unfold cost_order, bool_le; cbn in *;
      intros h e; first [contradiction | discriminate e | reflexivity].
  - reflexivity.
  - intros [[x|] hx] [[y|] hy]; reflexivity.
Defined.

Lemma cost_to_bool_finite_monotone (a b : Cost) :
  cost_order a b -> bool_le (cost_to_bool_finite a) (cost_to_bool_finite b).
Proof. exact (stm_monotone _ _ cost_to_bool_finite_strict a b). Qed.

Lemma cost_to_bool_finite_unit : true = cost_to_bool_finite cost_zero.
Proof. exact (stm_unit _ _ cost_to_bool_finite_strict). Qed.

Lemma cost_to_bool_finite_tensor (a b : Cost) :
  andb (cost_to_bool_finite a) (cost_to_bool_finite b) =
    cost_to_bool_finite (cost_plus a b).
Proof. exact (stm_tensor _ _ cost_to_bool_finite_strict a b). Qed.

(** The defining property: true exactly away from infinity. *)
Lemma cost_to_bool_finite_spec (a : Cost) :
  cost_to_bool_finite a = true <-> (a = cost_infinity -> False).
Proof.
  split.
  - intros h ->; discriminate h.
  - destruct a as [[x|] hx]; intro h; [reflexivity|].
    exfalso; apply h; apply cost_ext; reflexivity.
Qed.

(** ** The two maps back are different *)

Definition cost_one : Cost := exist _ (RFin 1) Rle_0_1.

Theorem cost_to_bool_maps_differ :
  cost_to_bool_zero cost_one = false /\ cost_to_bool_finite cost_one = true.
Proof.
  split; [|reflexivity].
  unfold cost_to_bool_zero; cbn.
  destruct (Req_EM_T 1 0) as [e|]; [exfalso; lra|reflexivity].
Qed.

(** Each undoes [bool_to_cost]. *)
Lemma cost_to_bool_zero_section (b : bool) :
  cost_to_bool_zero (bool_to_cost b) = b.
Proof.
  destruct b; [symmetry; exact cost_to_bool_zero_unit|reflexivity].
Qed.

Lemma cost_to_bool_finite_section (b : bool) :
  cost_to_bool_finite (bool_to_cost b) = b.
Proof. destruct b; reflexivity. Qed.
