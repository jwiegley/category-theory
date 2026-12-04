Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Morphisms.
Require Import Category.Structure.Cartesian.
Require Import Category.Structure.Cocartesian.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Kernel.
Require Import Category.Structure.Preadditive.
Require Import Category.Structure.Semiadditive.
Require Import Category.Structure.Additive.
Require Import Category.Structure.Additive.FromSemiadditive.
Require Import Category.Structure.Abelian.
Require Export Category.Structure.Abelian.Economical.Comparison.

(** * The economical axioms for an abelian category

    Mac Lane, VIII.3 (Freyd–Schubert); Riehl, E.5.1. Start with a zero
    object, binary products and coproducts, kernels and cokernels, every
    mono a kernel and every epi a cokernel. The comparison theorem gives
    the convolution addition without assuming enrichment. To find the
    negative of an identity, project the kernel of the fold onto its first
    coordinate. This projection is invertible, and the second coordinate
    over the identity is the required negative. *)

Section Economical.
Context {C : Category} {Z : @ZeroObject C} {P : @Cartesian C} {D : @Cocartesian C}.
Context (M : AllMonosNormal C) (E : AllEpisConormal C).
Let cmp := @abelian_can_comparison_iso C Z P D M E.

Definition economical_preadditive : Preadditive C :=
  @bicartesian_preadditive C Z P D cmp.

#[local] Existing Instance economical_preadditive.

Section Fold.
Context (a : C).
Let fold_ : a + a ~{C}~> a := id ▽ id.
Let p1 : a + a ~{C}~> a := id ▽ zero_mor.
Let p2 : a + a ~{C}~> a := zero_mor ▽ id.

Lemma fold_components {b : C} (h : b ~> a + a) :
  fold_ ∘ h ≈ padd (p1 ∘ h) (p2 ∘ h).
Proof.
  assert (S : padd p1 p2 ≈ fold_).
  { apply merge_ext; unfold p1, p2, fold_.
    - rewrite compose_padd_right, !inl_merge.
      exact (@padd_zero_right C economical_preadditive a a id).
    - rewrite compose_padd_right, !inr_merge.
      exact (@padd_zero_left C economical_preadditive a a id). }
  rewrite <- S; apply compose_padd_right.
Qed.

Section AnyKernel.
Context {k : C} (i : k ~> a + a) (K : IsKernel fold_ i).

Lemma fold_kernel_first_monic : Monic (p1 ∘ i).
Proof using M E K cmp P.
  apply (monic_from_conormal_zero_test E); intros b h Hh.
  assert (H1 : p1 ∘ (i ∘ h) ≈ zero_mor) by (rewrite comp_assoc; exact Hh).
  pose proof (fold_components (i ∘ h)) as S.
  rewrite H1 in S.
  change (fold_ ∘ (i ∘ h) ≈ padd pzero (p2 ∘ (i ∘ h))) in S.
  rewrite padd_zero_left, comp_assoc, (kernel_comp_zero K), zero_mor_right in S.
  apply (@monic C _ _ i (kernel_monic K) b h zero_mor).
  rewrite zero_mor_left.
  apply (@monic C _ _ _ (normal_comparison_monic M E a a) b (i ∘ h) zero_mor).
  rewrite zero_mor_left. apply fork_ext.
  - rewrite comp_assoc, comparison_first_row, zero_mor_left. exact H1.
  - rewrite comp_assoc, comparison_second_row, zero_mor_left. symmetry; exact S.
Qed.

Lemma fold_kernel_first_epic : Epic (p1 ∘ i).
Proof using M E K P.
  apply (epic_from_normal_zero_test M); intros b u Hu.
  assert (F : Epic fold_).
  { apply retractions_are_epic. exists (@inl C D a a); apply inl_merge. }
  destruct (E _ _ _ F) as [t [v Q]].
  assert (H : (u ∘ p1) ∘ i ≈ zero_mor) by (rewrite <- comp_assoc; exact Hu).
  pose proof (cokernel_desc (cokernel_of_any_kernel Q K) (u ∘ p1) H) as U.
  (* Precomposing the descent equation with inr gives unique_obj U ≈ zero_mor;
     precomposing it with inl gives unique_obj U ≈ u. *)
  assert (V : unique_obj U ≈ zero_mor).
  { transitivity ((unique_obj U ∘ fold_) ∘ inr).
    - rewrite <- comp_assoc. unfold fold_. now rewrite inr_merge, id_right.
    - rewrite (unique_property U), <- comp_assoc. unfold p1.
      rewrite inr_merge. apply zero_mor_left. }
  transitivity ((u ∘ p1) ∘ inl).
  - rewrite <- comp_assoc. unfold p1. now rewrite inl_merge, id_right.
  - rewrite <- (unique_property U), V, !zero_mor_right. reflexivity.
Qed.

Definition fold_kernel_first_iso : IsIsomorphism (p1 ∘ i) :=
  conormal_balanced E _ fold_kernel_first_monic fold_kernel_first_epic.

End AnyKernel.

Context {HK : @HasKernels C Z}.
Let i := `1 (`2 (kernel fold_)).
Let K : IsKernel fold_ i := `2 (`2 (kernel fold_)).
Let U := fold_kernel_first_iso i K.
Let over_id := i ∘ @two_sided_inverse C _ _ _ U.

Definition economical_negative_identity : a ~> a := p2 ∘ over_id.

Lemma economical_negative_identity_law : padd economical_negative_identity id ≈ pzero.
Proof.
  assert (fst_id : p1 ∘ over_id ≈ id).
  { unfold over_id. rewrite comp_assoc. exact (@is_right_inverse C _ _ _ U). }
  transitivity (fold_ ∘ over_id).
  - rewrite (fold_components over_id), fst_id. apply padd_comm.
  - unfold over_id. rewrite comp_assoc, (kernel_comp_zero K). apply zero_mor_right.
Qed.

End Fold.

Context {HK : @HasKernels C Z}.

Definition economical_additive : @Additive C :=
  @additive_from_negation_witnesses C Z P D cmp
    (fun a => economical_negative_identity a)
    (fun a => economical_negative_identity_law a).

Context {HQ : @HasCokernels C Z}.

Definition abelian_from_economical_axioms : Abelian C :=
  {| abelian_additive := economical_additive;
     abelian_kernels := HK;
     abelian_cokernels := HQ;
     abelian_monic_normal := fun x y f H =>
       normal_mono_kernel_of_cokernel f (M x y f H);
     abelian_epic_normal := fun x y f H =>
       normal_epi_cokernel_of_kernel f (E x y f H) |}.

End Economical.
