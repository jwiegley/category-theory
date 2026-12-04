Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Morphisms.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Cartesian.
Require Import Category.Structure.Cocartesian.
Require Import Category.Structure.Kernel.
Require Import Category.Structure.Regular.
Require Import Category.Structure.Factorization.StrongEpi.

(** * Cancellation from normality, before addition

    A zero test can distinguish arbitrary parallel arrows: copair them,
    and use the fact that the fold is a cokernel. The dual test uses the
    diagonal. Neither argument takes a difference of arrows. *)

Definition AllMonosNormal (C : Category) {Z : @ZeroObject C} :=
  ∀ (x y : C) (f : x ~> y), Monic f → normal_mono f.

Definition AllEpisConormal (C : Category) {Z : @ZeroObject C} :=
  ∀ (x y : C) (f : x ~> y), Epic f → normal_epi f.

Section ZeroTests.
Context {C : Category} {Z : @ZeroObject C}.

Lemma monic_from_conormal_zero_test {O : @Cocartesian C}
  (N : AllEpisConormal C) {x y : C} (f : x ~> y)
  (test : ∀ (z : C) (u : z ~> x), f ∘ u ≈ zero_mor → u ≈ zero_mor) :
  Monic f.
Proof.
  constructor; intros z a b Hab.
  pose (d := @id C z ▽ @id C z).
  assert (Ed : Epic d).
  { apply retractions_are_epic. exists (@inl C O z z). apply inl_merge. }
  destruct (N _ _ d Ed) as [k [i Ki]].
  assert (pair_eq : f ∘ (a ▽ b) ≈ (f ∘ a) ∘ d).
  { unfold d. rewrite <- !merge_comp, !id_right, Hab. reflexivity. }
  assert (killed : (a ▽ b) ∘ i ≈ zero_mor).
  { apply test. rewrite comp_assoc, pair_eq, <- comp_assoc, (cokernel_comp_zero Ki).
    apply zero_mor_left. }
  pose proof (cokernel_desc Ki (a ▽ b) killed) as U.
  transitivity (unique_obj U).
  - transitivity ((a ▽ b) ∘ inl); [symmetry; apply inl_merge|].
    rewrite <- (unique_property U), <- comp_assoc. unfold d.
    rewrite inl_merge. apply id_right.
  - symmetry. transitivity ((a ▽ b) ∘ inr); [symmetry; apply inr_merge|].
    rewrite <- (unique_property U), <- comp_assoc. unfold d.
    rewrite inr_merge. apply id_right.
Qed.

Lemma epic_from_normal_zero_test {P : @Cartesian C}
  (N : AllMonosNormal C) {x y : C} (f : x ~> y)
  (test : ∀ (z : C) (u : y ~> z), u ∘ f ≈ zero_mor → u ≈ zero_mor) :
  Epic f.
Proof.
  constructor; intros z a b Hab.
  pose (d := @id C z △ @id C z).
  assert (Md : Monic d).
  { apply sections_are_monic. exists (@exl C P z z). apply exl_fork. }
  destruct (N _ _ d Md) as [k [e Ke]].
  assert (pair_eq : (a △ b) ∘ f ≈ d ∘ (a ∘ f)).
  { unfold d. rewrite <- !fork_comp, !id_left, Hab. reflexivity. }
  assert (killed : e ∘ (a △ b) ≈ zero_mor).
  { apply test. rewrite <- comp_assoc, pair_eq, comp_assoc, (kernel_comp_zero Ke).
    apply zero_mor_right. }
  pose proof (kernel_desc Ke (a △ b) killed) as U.
  transitivity (unique_obj U).
  - transitivity (exl ∘ (a △ b)); [symmetry; apply exl_fork|].
    rewrite <- (unique_property U), comp_assoc. unfold d.
    rewrite exl_fork. apply id_left.
  - symmetry. transitivity (exr ∘ (a △ b)); [symmetry; apply exr_fork|].
    rewrite <- (unique_property U), comp_assoc. unfold d.
    rewrite exr_fork. apply id_left.
Qed.

Definition conormal_balanced (N : AllEpisConormal C) {x y : C}
  (f : x ~> y) (M : Monic f) (E : Epic f) : IsIsomorphism f.
Proof.
  apply (strong_epi_mono_is_iso f); [|exact M].
  apply regular_epi_strong. destruct (N _ _ f E) as [k [i U]].
  exact (cokernel_regular_epi U).
Defined.

End ZeroTests.
