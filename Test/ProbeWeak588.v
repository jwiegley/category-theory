Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Construction.Opposite.
Require Import Category.Construction.Elements.
Require Import Category.Instance.One.
Require Import Category.Instance.Discrete.
Require Import Category.Instance.Sets.
Require Import Category.Structure.Cone.
Require Import Category.Structure.Limit.Preservation.
Require Import Category.Structure.Limit.Product.
Require Import Category.Theory.WeaklyInitial.
Require Import Category.Theory.Universal.Element.
Require Import Category.Theory.Universal.Weak.
Require Import Category.Structure.Limit.Weak.

Section Sizes.
Universes h j c.
Constraint h < j, j < c.
Context {J : Category@{j h h}} {C : Category@{c h h}} (F : J ⟶ C) (x : C).
Definition weak_limits_sizes := WeakLimit F.
Definition weak_colimits_sizes := WeakColimit F.
Definition weak_arrows_sizes := WeakUniversalArrow F x.
End Sizes.

(* Both members are necessary: in the discrete Boolean category a
   covering arrow can only come from the member equal to its target. *)
Definition bool_family : WeaklyInitialFamily (DiscreteCat bool) :=
  @Build_WeaklyInitialFamily (DiscreteCat bool) bool (fun b => b)
    (fun b => @existT bool (fun i => i ~{DiscreteCat bool}~> b) b (@id (DiscreteCat bool) b)).

Definition bool_weak_family := weak_family_from_wif bool_family.
Example bool_family_selects (b : bool) :
  `1 (wif_cover (wif_from_weak_family bool_weak_family) b) = b := eq_refl.
Example bool_member_misses_other (b : bool) :
  WeaklyInitial (C:=DiscreteCat bool) b → False.
Proof. intro w; specialize (w (negb b)); destruct b; discriminate w. Qed.

Definition singleton_map (b : bool) : SetsOne ~{Sets}~> bool_setoid_object :=
  @global_element bool_setoid_object b.

Definition const_true : bool_setoid_object ~{Sets}~> bool_setoid_object.
Proof. exists (fun _ => true); intros x y _; reflexivity. Defined.

Definition weak_bool_arrow : WeakUniversalArrow Id[Sets] SetsOne.
Proof.
  refine (@Build_WeakUniversalArrow Sets Sets Id[Sets] SetsOne
    bool_setoid_object (singleton_map true) _).
  intros d f. unshelve eexists.
  - exists (fun _ => f ttt); intros b b' _; reflexivity.
  - intros []; reflexivity.
Defined.

Example weak_bool_arrow_two_factors :
  (singleton_map true ≈ id{Sets} ∘ weak_arrow weak_bool_arrow) *
  (singleton_map true ≈ const_true ∘ weak_arrow weak_bool_arrow) *
  ((@id Sets bool_setoid_object ≈ const_true) → False).
Proof.
  repeat split; try (intros []; reflexivity).
  intro H; discriminate (H false).
Qed.

Definition one_family (_ : poly_unit) : Sets := SetsOne.
Definition bool_to_one : bool_setoid_object ~{Sets}~> SetsOne.
Proof. exists (fun _ => ttt); intros x y _; reflexivity. Defined.
Definition one_weak_product : WeakProduct one_family.
Proof.
  exists (family_cone one_family bool_setoid_object (fun _ => bool_to_one)).
  intro M. unshelve eexists.
  - exists (fun _ => true); intros x y _; reflexivity.
  - intros j x; destruct (cone_leg M j x); reflexivity.
Defined.

Example weak_product_two_factors :
  (∀ j : poly_unit, cone_leg (`1 one_weak_product) j ∘ singleton_map true ≈ id{Sets}) *
  (∀ j : poly_unit, cone_leg (`1 one_weak_product) j ∘ singleton_map false ≈ id{Sets}) *
  ((singleton_map true ≈ singleton_map false) → False).
Proof. repeat split; try (intros j []; reflexivity). intro H; discriminate (H ttt). Qed.

Definition one_weak_coproduct : WeakCoproduct one_family.
Proof.
  exists (weak_family_cocone one_family bool_setoid_object (fun _ => singleton_map true)).
  intro M. unshelve eexists.
  - exists (fun _ => cone_leg M ttt ttt); intros x y _; reflexivity.
  - intros [] []; reflexivity.
Defined.

Example weak_coproduct_two_factors :
  (∀ j : poly_unit, id{Sets} ∘ cone_leg (`1 one_weak_coproduct) j ≈ singleton_map true) *
  (∀ j : poly_unit, const_true ∘ cone_leg (`1 one_weak_coproduct) j ≈ singleton_map true) *
  ((@id Sets bool_setoid_object ≈ const_true) → False).
Proof. repeat split; try (intros j []; reflexivity). intro H; discriminate (H false). Qed.

Example weak_product_cone_not_limiting : ¬ IsLimitCone (`1 one_weak_product).
Proof.
  intro H.
  pose (M := family_cone one_family SetsOne (fun _ => id{Sets})).
  destruct weak_product_two_factors as [[Ht Hf] Hneq].
  apply Hneq. transitivity (unique_obj (H M)).
  - symmetry; exact (uniqueness (H M) _ Ht).
  - exact (uniqueness (H M) _ Hf).
Qed.

Example chosen_product_factor :
  `1 (weak_product_factor one_weak_product (fun _ => @id Sets SetsOne)) ≈ singleton_map true.
Proof. intros []; reflexivity. Qed.

Example chosen_coproduct_factor :
  `1 (weak_coproduct_factor one_weak_coproduct (fun _ => singleton_map true)) ≈ const_true.
Proof. intro b; reflexivity. Qed.
