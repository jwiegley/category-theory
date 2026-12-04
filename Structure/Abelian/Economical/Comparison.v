Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Morphisms.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Cartesian.
Require Import Category.Structure.Cocartesian.
Require Import Category.Structure.Equalizer.Fork.
Require Import Category.Structure.Coequalizer.
Require Import Category.Structure.Kernel.
Require Import Category.Structure.Bicartesian.Matrix.
Require Import Category.Structure.Semiadditive.
Require Export Category.Structure.Abelian.Economical.ZeroTests.

(** * The coproduct-to-product comparison from normality

    Unlike [can_comparison_iso] (#534), the argument below uses no
    addition. A map killed by the comparison factors through the first
    injection and has zero first component. Dually, a map killing the
    comparison descends through the second projection and vanishes on
    its section. *)

Section Coproduct.
Context {C : Category} {Z : @ZeroObject C} {D : @Cocartesian C}.
Context (x y : C).

Definition coprod_snd_cokernel : IsCokernel (@inl C D x y) (zero_mor ▽ id).
Proof.
  unshelve refine {| cofork := _ |}.
  - rewrite inl_merge. symmetry; apply zero_mor_left.
  - intros z h Hh. rewrite zero_mor_left in Hh.
    unshelve refine {| unique_obj := h ∘ inr |}.
    + apply merge_ext.
      * rewrite <- comp_assoc, inl_merge, zero_mor_left. symmetry; exact Hh.
      * rewrite <- comp_assoc, inr_merge, id_right. reflexivity.
    + intros v Hv. rewrite <- Hv, <- comp_assoc, inr_merge. apply id_right.
Defined.

Definition normal_inl_kernel (M : AllMonosNormal C) :
  IsKernel (zero_mor ▽ id) (@inl C D x y).
Proof.
  destruct (M _ _ _ (inl_Monic x y)) as [k [h K]].
  exact (kernel_of_any_cokernel K coprod_snd_cokernel).
Defined.

End Coproduct.

Section Product.
Context {C : Category} {Z : @ZeroObject C} {P : @Cartesian C}.
Context (x y : C).

Definition prod_axis_kernel : IsKernel (@exr C P x y) (id △ zero_mor).
Proof.
  unshelve refine {| fork_eq := _ |}.
  - rewrite exr_fork. symmetry; apply zero_mor_right.
  - intros z h Hh. rewrite zero_mor_right in Hh.
    unshelve refine {| unique_obj := exl ∘ h |}.
    + apply fork_ext.
      * rewrite comp_assoc, exl_fork, id_left. reflexivity.
      * rewrite comp_assoc, exr_fork, zero_mor_right. symmetry; exact Hh.
    + intros v Hv. rewrite <- Hv, comp_assoc, exl_fork. apply id_left.
Defined.

Definition conormal_exr_cokernel (E : AllEpisConormal C) :
  IsCokernel (id △ zero_mor) (@exr C P x y).
Proof.
  assert (R : Epic (@exr C P x y)).
  { apply retractions_are_epic. exists (zero_mor △ id). apply exr_fork. }
  destruct (E _ _ _ R) as [k [h Q]].
  exact (cokernel_of_any_kernel Q prod_axis_kernel).
Defined.

End Product.

Section Comparison.
Context {C : Category} {Z : @ZeroObject C} {P : @Cartesian C} {D : @Cocartesian C}.
Context (M : AllMonosNormal C) (E : AllEpisConormal C).

Lemma comparison_first_row {x y : C} : exl ∘ can_comparison x y ≈ id ▽ zero_mor.
Proof.
  apply merge_ext.
  - rewrite inl_merge. apply exl_can_inl.
  - rewrite inr_merge. apply exl_can_inr.
Qed.

Lemma comparison_second_row {x y : C} : exr ∘ can_comparison x y ≈ zero_mor ▽ id.
Proof.
  apply merge_ext.
  - rewrite inl_merge. apply exr_can_inl.
  - rewrite inr_merge. apply exr_can_inr.
Qed.

Lemma normal_comparison_monic (x y : C) : Monic (can_comparison x y).
Proof using M E.
  apply (monic_from_conormal_zero_test E); intros z h Hh.
  assert (Hs : (zero_mor ▽ id) ∘ h ≈ zero_mor).
  { rewrite <- (@comparison_second_row x y), <- comp_assoc, Hh. apply zero_mor_left. }
  pose proof (kernel_desc (normal_inl_kernel x y M) h Hs) as U.
  assert (Hu : unique_obj U ≈ zero_mor).
  { transitivity (exl ∘ (can_comparison x y ∘ h)).
    - rewrite <- (unique_property U), !comp_assoc, exl_can_inl. symmetry; apply id_left.
    - rewrite Hh. apply zero_mor_left. }
  rewrite <- (unique_property U), Hu. apply zero_mor_left.
Qed.

Lemma conormal_comparison_epic (x y : C) : Epic (can_comparison x y).
Proof using M E.
  apply (epic_from_normal_zero_test M); intros z h Hh.
  assert (Hl : h ∘ (id △ zero_mor) ≈ zero_mor).
  { rewrite <- (@can_inl C Z P D x y), comp_assoc, Hh. apply zero_mor_right. }
  pose proof (cokernel_desc (conormal_exr_cokernel x y E) h Hl) as U.
  assert (Hu : unique_obj U ≈ zero_mor).
  { transitivity (h ∘ (can_comparison x y ∘ inr)).
    - rewrite <- (unique_property U), comp_assoc, <- !comp_assoc,
        can_inr, comp_assoc.
      rewrite <- comp_assoc, exr_fork. symmetry; apply id_right.
    - rewrite comp_assoc, Hh. apply zero_mor_right. }
  rewrite <- (unique_property U), Hu. apply zero_mor_right.
Qed.

Definition abelian_can_comparison_iso (x y : C) : IsIsomorphism (can_comparison x y) :=
  conormal_balanced E _ (normal_comparison_monic x y) (conormal_comparison_epic x y).

End Comparison.
