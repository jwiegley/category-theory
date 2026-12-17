Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Construction.Product.
Require Import Category.Construction.Opposite.
Require Import Category.Construction.Quotient.
Require Import Category.Functor.Opposite.
Require Import Category.Instance.Fun.
Require Import Category.Instance.Fun.Eval.
Require Import Category.Instance.Fun.Creation.
Require Import Category.Instance.Parallel.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.End.
Require Import Category.Instance.Sets.Coend.
Require Import Category.Structure.Wedge.
Require Import Category.Structure.End.
Require Import Category.Structure.Coend.
Require Import Category.Structure.End.Preservation.
Require Import Category.Structure.End.Pointwise.
Require Import Category.Structure.End.Parameter.
Require Import Category.Structure.End.Creation.

Local Abbreviation J := (Parallel^op ∏ Parallel)%category.
Definition parameter_select : Parallel ∏ J ⟶ Sets := APair pick_true pick_false ◯ @Fst Parallel J.
Local Abbreviation S := (parameter_transpose parameter_select).
Local Abbreviation E := (fun p => Sets_End (fibre parameter_select p)).
Local Abbreviation K := (fun p => SetsCoend (fibre parameter_select p)).
Local Abbreviation U := (end_parameter_functor parameter_select E).
Local Abbreviation V := (coend_parameter_functor parameter_select K).
Local Abbreviation one_arrow := ((true; ParOne) : ParX ~{Parallel}~> ParY).
Local Abbreviation two_arrow := ((false; ParTwo) : ParX ~{Parallel}~> ParY).
Definition source_tuple : end_family (fibre parameter_select ParX) :=
  ((fun _ => ttt); fun _ _ _ => eq_refl).

Example parameter_end_two_answers :
  (end_projection (fibre parameter_select ParY) ParX (fmap[U] one_arrow source_tuple) = true) *
  (end_projection (fibre parameter_select ParY) ParX (fmap[U] two_arrow source_tuple) = false).
Proof.
  split; [exact (end_parameter_leg parameter_select E one_arrow ParX source_tuple)|
          exact (end_parameter_leg parameter_select E two_arrow ParX source_tuple)].
Qed.

Definition decode_parameter_coend : coend_obj (K ParY) ~{Sets}~> bool_setoid_object.
Proof.
  refine (coend_med (K ParY) bool_setoid_object (fun _ => id) _).
  intros a b f t; reflexivity.
Defined.
Lemma decode_parameter_injection (c : Parallel) (b : bool) :
  decode_parameter_coend (@coend_inj _ _ _ (K ParY) c b) = b.
Proof.
  unfold decode_parameter_coend.
  exact (coend_med_inj (K ParY) bool_setoid_object (fun _ => id) _ c b).
Qed.
Example parameter_coend_two_answers :
  (decode_parameter_coend (fmap[V] one_arrow (@coend_inj _ _ _ (K ParX) ParY ttt)) = true) *
  (decode_parameter_coend (fmap[V] two_arrow (@coend_inj _ _ _ (K ParX) ParY ttt)) = false).
Proof.
  split.
  - transitivity (decode_parameter_coend (@coend_inj _ _ _ (K ParY) ParY true)).
    + exact (proper_morphism decode_parameter_coend _ _ (coend_parameter_leg parameter_select K one_arrow ParY ttt)).
    + apply decode_parameter_injection.
  - transitivity (decode_parameter_coend (@coend_inj _ _ _ (K ParY) ParY false)).
    + exact (proper_morphism decode_parameter_coend _ _ (coend_parameter_leg parameter_select K two_arrow ParY ttt)).
    + apply decode_parameter_injection.
Qed.

Definition parallel_dec : ObjDecEq Parallel.
Proof. intros a b; destruct a, b; [left|right|right|left]; congruence. Defined.

Local Abbreviation R := (@Res Parallel Sets).
Local Abbreviation D := (R ◯ S).
Definition discrete_chosen_end : End D := pointwise_end D (fun p => Sets_End ((Eval p) ◯ D)).
Definition created_parameter_end : End S :=
  created_universal_end S R (discrete_inclusion_creates_ends_dec parallel_dec S) discrete_chosen_end.

Definition discrete_chosen_coend : Coend D := pointwise_coend D (fun p => SetsCoend ((Eval p) ◯ D)).
Definition created_parameter_coend : Coend S :=
  created_universal_coend S R (discrete_inclusion_creates_coends_dec parallel_dec S) discrete_chosen_coend.

Example created_end_action :
  transform[@wedge_map _ _ S (@end_wedge _ _ _ created_parameter_end) ParX] ParY
    (fmap[(created_parameter_end : [Parallel, Sets])] one_arrow source_tuple) = true.
Proof.
  exact (naturality_sym (@wedge_map _ _ S (@end_wedge _ _ _ created_parameter_end) ParX)
    ParX ParY one_arrow source_tuple).
Qed.
Example created_coend_action :
  fmap[coend_obj created_parameter_coend] two_arrow (transform[@coend_inj _ _ _ created_parameter_coend ParY] ParX ttt) ≈
  transform[@coend_inj _ _ _ created_parameter_coend ParY] ParY false.
Proof. exact (naturality (@coend_inj _ _ _ created_parameter_coend ParY) ParX ParY two_arrow ttt). Qed.
