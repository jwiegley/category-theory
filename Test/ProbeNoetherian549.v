From Stdlib Require Import ZArith Lia.
Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Morphisms.
Require Import Category.Theory.Algebra.Rig.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Classifier.OneLevel.
Require Import Category.Instance.Sets.Propositional.Full.
Require Import Category.Instance.CMon.
Require Import Category.Instance.Ab.
Require Import Category.Instance.Mod.
Require Import Category.Instance.Mod.Quotient.
Require Import Category.Instance.Mod.Representable.
Require Import Category.Instance.Mod.Noetherian.
Require Import Category.Instance.Mod.Noetherian.Necessity.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Kernel.
Require Import Category.Structure.Abelian.

(** Doubling on ℤ and the projection to ℤ/2ℤ, with their actual
    linear maps in the full subcategory. Neither quotient formation
    nor the distinction between its two classes needs selection. *)
Section Integers.
Local Abbreviation C := (FGMod Int_Ring).
Let Zr : C := (Int_RMod; fg_regular Int_Ring).
Let Q : C := (QuotientMod EvenSub; fg_quotient EvenSub (fg_regular Int_Ring)).
Let d : Zr ~{C}~> Zr := @fg_arrow Int_Ring Zr Zr (rmod_by_element Int_Ring Int_RMod 2%Z).
Let p : Zr ~{C}~> Q := @fg_arrow Int_Ring Zr Q (mquot_proj EvenSub).

Local Lemma kills_double : p ∘ d ≈ @zero_mor C FGMod_Zero Zr Q.
Proof. intro a; apply (mquot_proj_kills EvenSub); exists a; apply Z.mul_comm. Qed.

Example p549_mod2_descent :
  ∃! u : fg_coker_obj d ~{C}~> Q, u ∘ fg_coker d ≈ p :=
  cokernel_desc (projT2 (projT2 (cokernel (HasCokernels := FGMod_HasCokernels Int_Ring) d)))
    p kills_double.

Example p549_two_vanishes :
  cmon_map (rm_hom (projT1 (fg_coker d))) 2%Z ≈ cmon_zero (projT1 (fg_coker_obj d)) :=
  (cokernel_comp_zero (fg_coker_is d)) 1%Z.

Example p549_one_survives :
  cmon_map (rm_hom (projT1 (fg_coker d))) 1%Z ≈
  cmon_map (rm_hom (projT1 (fg_coker d))) 0%Z -> False.
Proof.
  intro E; apply Z_mod_2Z_not_collapsed.
  pose (u := unique_obj p549_mod2_descent).
  eapply mquot_rel_trans; [apply mquot_rel_sym; exact (unique_property p549_mod2_descent 1%Z) | ].
  eapply mquot_rel_trans; [exact (proper_morphism (cmon_map (rm_hom (projT1 u))) _ _ E) | ].
  exact (unique_property p549_mod2_descent 0%Z).
Qed.

Context (H : LeftNoetherian Int_Ring).
Example p549_kernel_lift :
  ∃! u : Zr ~{C}~> fg_kernel_obj p H, fg_kernel p H ∘ u ≈ d :=
  kernel_desc (projT2 (projT2 (kernel (HasKernels := FGMod_HasKernels H) p)))
    d kills_double.

Local Lemma double_monic : Monic d.
Proof.
  constructor; intros D u v E a. specialize (E a).
  change ((cmon_map (rm_hom (projT1 u)) a * 2)%Z =
          (cmon_map (rm_hom (projT1 v)) a * 2)%Z) in E.
  change (cmon_map (rm_hom (projT1 u)) a = cmon_map (rm_hom (projT1 v)) a).
  lia.
Qed.

Local Lemma proj_epic : Epic p.
Proof.
  constructor; intros D u v E.
  exact (@epic (RMod Int_Ring) _ _ _ (mquot_proj_epic EvenSub)
    (projT1 D) (projT1 u) (projT1 v) E).
Qed.

Context (U : Untruncate).
Example p549_double_normal :
  @IsKernel C FGMod_Zero Zr (fg_coker_obj d) Zr (fg_coker d) d :=
  @abelian_monic_normal C (fg_module_Abelian H U) Zr Zr d double_monic.

Example p549_proj_conormal :
  @IsCokernel C FGMod_Zero (fg_kernel_obj p H) Zr Q (fg_kernel p H) p :=
  @abelian_epic_normal C (fg_module_Abelian H U) Zr Q p proj_epic.
End Integers.

(** Conversely, no Noetherianity premise is needed to recover a witness
    from any abelian structure here, since one and zero differ in ℤ. *)
Definition p549_recovers_witness (A : Abelian (FGMod Int_Ring))
  (T : Type) (HT : inhabited T) : T.
Proof.
  refine (choice_of_untr (@fg_abelian_untruncate Int_Ring _ A) T HT).
  discriminate.
Defined.
