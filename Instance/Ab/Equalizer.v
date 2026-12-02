Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Instance.Sets.
Require Import Category.Instance.CMon.
Require Import Category.Instance.Ab.
Require Import Category.Instance.Ab.Subtract.
Require Import Category.Structure.AbCategory.
Require Import Category.Structure.Equalizer.Fork.
Require Import Category.Structure.Equalizer.Difference.
Require Import Category.Structure.Kernel.Universal.Examples.

(** * Equalizers in Ab (Awodey, Category Theory, Chapter 3)

    Take the existing kernel of the pointwise difference. Its elements
    are exactly those on which the two maps agree; its inclusion, not
    just some isomorphic subobject, has the equalizer universal property. *)

Lemma ab_difference_member {A B : AbObject} (f g : A ~{Ab}~> B)
  (a : carrier (cmon_setoid A)) :
  cmon_map (ab_difference f g) a ≈ cmon_zero B ↔ cmon_map f a ≈ cmon_map g a.
Proof. apply ab_sub_eq_zero_iff. Qed.

Definition ab_equalizer_on_kernel {A B : AbObject} (f g : A ~{Ab}~> B) :
  IsEqualizer f g _ (ab_kernel_incl (ab_difference f g)) :=
  snd (@equalizer_iff_kernel_sub Ab Ab_AbEnriched Ab_Zero _ _ _ f g _)
      (ab_kernel_IsKernel (ab_difference f g)).

Definition Ab_kernel_equalizers : HasEqualizers Ab.
Proof.
  constructor; intros A B f g.
  exists (AbKernel (ab_difference f g)), (ab_kernel_incl (ab_difference f g)).
  exact (ab_equalizer_on_kernel f g).
Defined.
