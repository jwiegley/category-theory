Require Import Category.Lib.
Require Import Category.Lib.Setoid.Propositional.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Morphisms.
Require Import Category.Theory.Algebra.Rig.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Classifier.OneLevel.
Require Import Category.Instance.Sets.Propositional.Full.
Require Import Category.Instance.CMon.
Require Import Category.Instance.Ab.
Require Import Category.Instance.Mod.
Require Import Category.Instance.Mod.Quotient.
Require Import Category.Instance.Mod.FiniteGeneration.
Require Import Category.Instance.Mod.Noetherian.Structure.
Require Import Category.Structure.Abelian.

(** Why witness selection appears in the abelian instance. Given a
    merely inhabited type [T], tag membership in the regular module
    by either equality to zero or an element of [T]. The submodule is
    merely cyclic, which is enough for membership in [FGMod]. *)

Section Necessity.
Context {R : RingObject} (T : Type).
Local Abbreviation Reg := (Ring_RMod R).

Local Definition tagged_ideal : Submodule Reg.
Proof using R T.
  refine (@Build_Submodule R Reg
    (fun x => ((x ≈ cmon_zero Reg) + T)%type) _ _ _ _).
  - intros x y E [Z|t].
    + left; etransitivity; [symmetry; exact E | exact Z].
    + right; exact t.
  - left; reflexivity.
  - intros x y [H|t] [K|u]; try (right; assumption).
    left; rewrite H, K; apply cmon_plus_zero_l.
  - intros r x [Z|t]; [left | right; exact t].
    rewrite Z; apply rm_smul_zero_r.
Defined.

Context (HT : inhabited T).
Local Lemma tagged_fg : FinitelyGenerated (SubmoduleMod tagged_ideal).
Proof using R T HT.
  destruct HT as [t].
  apply (fg_cyclic (SubmoduleMod tagged_ideal)
    (existT (smod_mem tagged_ideal) (rig_one R) (inr t))).
  intro x; exists (projT1 x); apply rig_mul_one_r.
Qed.

Local Definition tagged_obj : FGMod R := (SubmoduleMod tagged_ideal; tagged_fg).
Local Definition regular_obj : FGMod R := (Reg; fg_regular R).
Local Definition tagged_incl : tagged_obj ~{FGMod R}~> regular_obj :=
  @fg_arrow R tagged_obj regular_obj (smod_incl tagged_ideal).

Local Lemma tagged_mono : Monic tagged_incl.
Proof.
  constructor; intros D u v H.
  exact (@monic (RMod R) _ _ _ (smod_incl_monic tagged_ideal)
    (projT1 D) (projT1 u) (projT1 v) H).
Qed.

Local Lemma tagged_epi : Epic tagged_incl.
Proof using HT T R.
  assert (surj : RModPropSurjective (smod_incl tagged_ideal)).
  { intro b; destruct HT as [t].
    exists (existT (smod_mem tagged_ideal) b (inr t)).
    apply pequiv_from; reflexivity. }
  constructor; intros D u v H.
  exact (@epic (RMod R) _ _ _ (rmod_prop_surjective_epic _ surj)
    (projT1 D) (projT1 u) (projT1 v) H).
Qed.

(** An abelian category is balanced. Evaluate the inverse of the
    inclusion at one: its zero tag is ruled out by nontriviality. *)
Local Definition tagged_choice (A : Abelian (FGMod R))
  (nonzero : rig_one R ≈ rig_zero R -> False) : T.
Proof using R T HT.
  pose (J := @abelian_balanced (FGMod R) A _ _ tagged_incl tagged_mono tagged_epi).
  pose (g := @two_sided_inverse (FGMod R) _ _ tagged_incl J).
  pose (x := cmon_map (rm_hom (projT1 g)) (rig_one R)).
  assert (H : projT1 x ≈ rig_one R) by
    exact ((@is_right_inverse (FGMod R) _ _ tagged_incl J) (rig_one R)).
  destruct (projT2 x) as [Z|t]; [ | exact t].
  exfalso. apply nonzero. etransitivity; [symmetry; exact H | exact Z].
Defined.
End Necessity.

Definition fg_abelian_untruncate {R : RingObject}
  (nonzero : rig_one R ≈ rig_zero R -> False) (A : Abelian (FGMod R)) : Untruncate :=
  untr_of_choice (fun T HT => tagged_choice T HT A nonzero).
