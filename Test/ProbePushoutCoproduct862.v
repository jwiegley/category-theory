Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Construction.Opposite.
Require Import Category.Structure.Initial.
Require Import Category.Structure.Terminal.
Require Import Category.Structure.Cartesian.
Require Import Category.Structure.Cocartesian.
Require Import Category.Structure.Pullback.
Require Import Category.Structure.Pushout.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Cartesian.
Require Import Category.Instance.Sets.Cocartesian.
Require Import Category.Instance.Sets.Pushout.
Require Import Category.Instance.Sets.Pullback.
Require Import Category.Functor.Hom.Limit.
Require Import Category.Structure.Pushout.Coproduct.

Definition unit_coproduct_witness :
  @IsCartesianProduct (Sets^op) unit_setoid_object unit_setoid_object
    (@Coprod Sets Sets_Cocartesian unit_setoid_object unit_setoid_object) :=
  @cartesian_IsCartesianProduct (Sets^op) Sets_Cocartesian unit_setoid_object unit_setoid_object.

Example unit_coproduct_roundtrip :
  @equiv _ (@CartesianProductStructuresEquiv (Sets^op) unit_setoid_object unit_setoid_object
    (@Coprod Sets Sets_Cocartesian unit_setoid_object unit_setoid_object))
    (@pushout_over_initial_is_coproduct Sets Sets_Initial _ _
      (@coproduct_is_pushout_over_initial Sets Sets_Initial _ _ _ unit_coproduct_witness))
    unit_coproduct_witness :=
  @coproduct_pushout_roundtrip Sets Sets_Initial unit_setoid_object unit_setoid_object
    (@Coprod Sets Sets_Cocartesian unit_setoid_object unit_setoid_object) unit_coproduct_witness.

Definition unit_pushout :=
  @coproduct_is_pushout_over_initial Sets Sets_Initial unit_setoid_object unit_setoid_object
    (@Coprod Sets Sets_Cocartesian unit_setoid_object unit_setoid_object) unit_coproduct_witness.

Example unit_pushout_leg_left : pushout_in1 unit_pushout ≈ @inl Sets Sets_Cocartesian unit_setoid_object unit_setoid_object.
Proof. reflexivity. Qed.
Example unit_pushout_leg_right : pushout_in2 unit_pushout ≈ @inr Sets Sets_Cocartesian unit_setoid_object unit_setoid_object.
Proof. reflexivity. Qed.

Definition chosen_unit_pushout :=
  @chosen_coproduct_is_pushout Sets Sets_Initial Sets_Cocartesian unit_setoid_object unit_setoid_object.
Example chosen_unit_apex : pushout_apex chosen_unit_pushout =
  @Coprod Sets Sets_Cocartesian unit_setoid_object unit_setoid_object := eq_refl.
Example chosen_unit_left : pushout_in1 chosen_unit_pushout ≈
  @inl Sets Sets_Cocartesian unit_setoid_object unit_setoid_object.
Proof. reflexivity. Qed.
Example chosen_unit_right : pushout_in2 chosen_unit_pushout ≈
  @inr Sets Sets_Cocartesian unit_setoid_object unit_setoid_object.
Proof. reflexivity. Qed.

Definition unit_pair_map :=
  unique_obj (@coproduct_initial_mediator Sets unit_setoid_object unit_setoid_object
    (@Coprod Sets Sets_Cocartesian unit_setoid_object unit_setoid_object) unit_coproduct_witness
    bool_setoid_object pick_true pick_false).

Example unit_pair_left_true : unit_pair_map (@inl Sets Sets_Cocartesian unit_setoid_object unit_setoid_object ttt) = true.
Proof.
  pose proof (fst (unique_property (@coproduct_initial_mediator Sets unit_setoid_object unit_setoid_object
    (@Coprod Sets Sets_Cocartesian unit_setoid_object unit_setoid_object) unit_coproduct_witness
    bool_setoid_object pick_true pick_false))) as H.
  exact (H ttt).
Qed.
Example unit_pair_right_false : unit_pair_map (@inr Sets Sets_Cocartesian unit_setoid_object unit_setoid_object ttt) = false.
Proof.
  pose proof (snd (unique_property (@coproduct_initial_mediator Sets unit_setoid_object unit_setoid_object
    (@Coprod Sets Sets_Cocartesian unit_setoid_object unit_setoid_object) unit_coproduct_witness
    bool_setoid_object pick_true pick_false))) as H.
  exact (H ttt).
Qed.

Definition sets_pushout := @pushout Sets Sets_HasPushouts _ unit_setoid_object unit_setoid_object
  (@zero Sets Sets_Initial _) (@zero Sets Sets_Initial _).
Definition sets_pushout_product := @pushout_over_initial_is_coproduct Sets Sets_Initial _ _ sets_pushout.
Definition sets_pushout_iso := @pushout_coproduct_iso Sets Sets_Initial Sets_Cocartesian _ _ sets_pushout.
Definition sets_pushout_iso_any :=
  @pushout_coproduct_iso_any Sets Sets_Initial unit_setoid_object unit_setoid_object
    (@Coprod Sets Sets_Cocartesian unit_setoid_object unit_setoid_object)
    unit_coproduct_witness sets_pushout.
Example sets_pushout_any_in1 : to sets_pushout_iso_any ∘[Sets] pushout_in1 sets_pushout ≈[Sets]
  @exl' (Sets^op) unit_setoid_object unit_setoid_object
    (@Coprod Sets Sets_Cocartesian unit_setoid_object unit_setoid_object) unit_coproduct_witness :=
  @pushout_coproduct_iso_any_in1 Sets Sets_Initial _ _ _ unit_coproduct_witness sets_pushout.
Example sets_pushout_any_in2 : to sets_pushout_iso_any ∘[Sets] pushout_in2 sets_pushout ≈[Sets]
  @exr' (Sets^op) unit_setoid_object unit_setoid_object
    (@Coprod Sets Sets_Cocartesian unit_setoid_object unit_setoid_object) unit_coproduct_witness :=
  @pushout_coproduct_iso_any_in2 Sets Sets_Initial _ _ _ unit_coproduct_witness sets_pushout.
Example sets_pushout_chosen_in1 : to sets_pushout_iso ∘[Sets] pushout_in1 sets_pushout ≈[Sets]
  @inl Sets Sets_Cocartesian unit_setoid_object unit_setoid_object :=
  @pushout_coproduct_iso_in1 Sets Sets_Initial Sets_Cocartesian _ _ sets_pushout.
Example sets_pushout_chosen_in2 : to sets_pushout_iso ∘[Sets] pushout_in2 sets_pushout ≈[Sets]
  @inr Sets Sets_Cocartesian unit_setoid_object unit_setoid_object :=
  @pushout_coproduct_iso_in2 Sets Sets_Initial Sets_Cocartesian _ _ sets_pushout.

Definition sets_product_pullback := @product_is_pullback_over_terminal Sets Sets_Terminal Sets_Cartesian
  bool_setoid_object unit_setoid_object.
Example sets_product_pullback_first_true :
  pullback_fst _ _ sets_product_pullback (true, ttt) = true.
Proof. reflexivity. Qed.
Example sets_product_pullback_first_false :
  pullback_fst _ _ sets_product_pullback (false, ttt) = false.
Proof. reflexivity. Qed.

Definition bool_bool_product_pullback :=
  @product_is_pullback_over_terminal Sets Sets_Terminal Sets_Cartesian bool_setoid_object bool_setoid_object.
Example bool_product_snd_true : pullback_snd _ _ bool_bool_product_pullback (false, true) = true.
Proof. reflexivity. Qed.
Example bool_product_snd_false : pullback_snd _ _ bool_bool_product_pullback (true, false) = false.
Proof. reflexivity. Qed.

Definition sets_existing_pullback :=
  @pullback Sets Sets_HasPullbacks bool_setoid_object unit_setoid_object
    (@terminal_obj Sets Sets_Terminal) (@one Sets Sets_Terminal bool_setoid_object)
    (@one Sets Sets_Terminal unit_setoid_object).
Definition sets_pullback_product := @pullback_over_terminal_is_product Sets Sets_Terminal _ _ sets_existing_pullback.
Definition sets_pullback_iso := @pullback_product_iso Sets Sets_Terminal Sets_Cartesian _ _ sets_existing_pullback.
Definition bool_unit_product_witness :=
  @cartesian_IsCartesianProduct Sets Sets_Cartesian bool_setoid_object unit_setoid_object.
Example bool_unit_product_roundtrip :
  @equiv _ (@CartesianProductStructuresEquiv Sets bool_setoid_object unit_setoid_object
    (@product_obj Sets Sets_Cartesian bool_setoid_object unit_setoid_object))
    (@pullback_over_terminal_is_product Sets Sets_Terminal _ _
      (@coproduct_is_pushout_over_initial (Sets^op) Sets_Terminal _ _ _ bool_unit_product_witness))
    bool_unit_product_witness :=
  @product_pullback_roundtrip Sets Sets_Terminal bool_setoid_object unit_setoid_object
    (@product_obj Sets Sets_Cartesian bool_setoid_object unit_setoid_object) bool_unit_product_witness.
Definition sets_pullback_iso_any :=
  @pullback_product_iso_any Sets Sets_Terminal bool_setoid_object unit_setoid_object
    (@product_obj Sets Sets_Cartesian bool_setoid_object unit_setoid_object)
    bool_unit_product_witness sets_existing_pullback.
Example sets_pullback_any_fst :
  @exl' Sets bool_setoid_object unit_setoid_object
    (@product_obj Sets Sets_Cartesian bool_setoid_object unit_setoid_object) bool_unit_product_witness
    ∘[Sets] to sets_pullback_iso_any ≈[Sets] pullback_fst _ _ sets_existing_pullback :=
  @pullback_product_iso_any_fst Sets Sets_Terminal _ _ _ bool_unit_product_witness sets_existing_pullback.
Example sets_pullback_any_snd :
  @exr' Sets bool_setoid_object unit_setoid_object
    (@product_obj Sets Sets_Cartesian bool_setoid_object unit_setoid_object) bool_unit_product_witness
    ∘[Sets] to sets_pullback_iso_any ≈[Sets] pullback_snd _ _ sets_existing_pullback :=
  @pullback_product_iso_any_snd Sets Sets_Terminal _ _ _ bool_unit_product_witness sets_existing_pullback.
Example sets_pullback_chosen_fst :
  @exl Sets Sets_Cartesian bool_setoid_object unit_setoid_object
    ∘[Sets] to sets_pullback_iso ≈[Sets] pullback_fst _ _ sets_existing_pullback :=
  @pullback_product_iso_fst Sets Sets_Terminal Sets_Cartesian _ _ sets_existing_pullback.
Example sets_pullback_chosen_snd :
  @exr Sets Sets_Cartesian bool_setoid_object unit_setoid_object
    ∘[Sets] to sets_pullback_iso ≈[Sets] pullback_snd _ _ sets_existing_pullback :=
  @pullback_product_iso_snd Sets Sets_Terminal Sets_Cartesian _ _ sets_existing_pullback.
Example sets_pushout_coproduct_in1 :
  @exl' (Sets^op) unit_setoid_object unit_setoid_object (pushout_apex sets_pushout) sets_pushout_product
    ≈[Sets] pushout_in1 sets_pushout :=
  @pushout_coproduct_in1 Sets Sets_Initial _ _ sets_pushout.
Example sets_pushout_coproduct_in2 :
  @exr' (Sets^op) unit_setoid_object unit_setoid_object (pushout_apex sets_pushout) sets_pushout_product
    ≈[Sets] pushout_in2 sets_pushout :=
  @pushout_coproduct_in2 Sets Sets_Initial _ _ sets_pushout.
