From Stdlib Require Import ZArith.
Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Morphisms.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Algebra.Rig.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Kernel.
Require Import Category.Structure.Additive.
Require Import Category.Structure.Abelian.
Require Import Category.Structure.Abelian.Image.
Require Import Category.Structure.Abelian.Exact.
Require Import Category.Structure.Abelian.Subquotient.
Require Import Category.Instance.Sets.
Require Import Category.Instance.CMon.
Require Import Category.Instance.Ab.
Require Import Category.Instance.Mod.
Require Import Category.Instance.Mod.Coproduct.
Require Import Category.Instance.Mod.Quotient.
Require Import Category.Instance.Mod.Quotient.Isomorphism.
Require Import Category.Instance.Mod.Noetherian.Submodules.
Require Import Category.Instance.Mod.Subquotient.

Section Comparison.
Context {C : Category} `{A : @Abelian C}.
Context {a b c : C} (f : a ~> b) (g : b ~> c) (H : g ∘ f ≈ zero_mor).
Local Abbreviation I := (image_le_kernel_of_zero f g H).
Local Abbreviation D := (coimage_le_coker_of_zero f g H).

(** A map killed by g acquires a class that the dual presentation
    sends to its original projection in coker(f). *)
Example p550_cycle_class {z : C} (k : z ~> b) (K : g ∘ k ≈ zero_mor) :
  ∃ h : z ~> subquotient I,
    (dual_subquotient_incl D ∘ to (subquotient_iso f g H)) ∘ h ≈ abelian_coker f ∘ k.
Proof.
  pose (u := kernel_desc (abelian_kernel_is g) k K).
  exists (subquotient_proj I ∘ unique_obj u).
  rewrite comp_assoc, (subquotient_iso_comm f g H), <- comp_assoc, (unique_property u).
  reflexivity.
Qed.

Example p550_comparison_unique (h : subquotient I ~> dual_subquotient D)
  (T : (dual_subquotient_incl D ∘ h) ∘ subquotient_proj I ≈ abelian_coker f ∘ abelian_kernel g) :
  h ≈ to (subquotient_iso f g H).
Proof.
  apply (@monic C _ _ _ (kernel_monic (dual_subquotient_is D))).
  apply (@epic C _ _ _ (cokernel_epic (subquotient_is I))).
  etransitivity; [exact T | symmetry; apply subquotient_iso_comm].
Qed.
End Comparison.

(** 2ℤ / 4ℤ as the categorical quotient, not division on integers. *)
Section Integers.
Local Abbreviation J := (submodule_le_subobject FourSub EvenSub four_in_even).
Local Abbreviation CK := (RMod_HasCokernels Int_Ring).
Local Abbreviation Q := (subquotient (CK := CK) J).
Local Abbreviation q := (subquotient_proj (CK := CK) J).
Local Abbreviation S := (rmod_inverse_sub (smod_incl EvenSub) FourSub).

Let two : smod_carrier EvenSub := (2%Z; (1%Z; eq_refl)).
Let four_in_U : smod_carrier FourSub := (4%Z; (1%Z; eq_refl)).
Let four : smod_carrier EvenSub := (4%Z; four_in_even 4%Z (`2 four_in_U)).

Example p550_four_vanishes : cmon_map (rm_hom q) four ≈ cmon_zero Q.
Proof.
  etransitivity; [exact (cokernel_comp_zero (subquotient_is (CK := CK) J) four_in_U) |].
  apply rmod_zero_mor_value.
Qed.

Example p550_two_survives : cmon_map (rm_hom q) two ≈ cmon_zero Q -> False.
Proof.
  intro E. pose (i := rmod_subquotient_iso FourSub EvenSub four_in_even CK).
  assert (Z : cmon_map (rm_hom (mquot_proj S)) two ≈ cmon_zero (QuotientMod S)).
  { etransitivity; [symmetry; exact (rmod_subquotient_iso_proj FourSub EvenSub four_in_even CK two) |].
    etransitivity; [exact (proper_morphism (cmon_map (rm_hom (to i))) _ _ E) | apply cmon_map_zero]. }
  destruct (fst (mquot_proj_kernel S two) Z) as [h]. exact (four_in_even_strict h).
Qed.
End Integers.
