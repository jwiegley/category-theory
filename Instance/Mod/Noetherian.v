Require Import Category.Lib.
Require Import Category.Lib.Setoid.Propositional.
Require Import Category.Theory.Category.
Require Import Category.Theory.Morphisms.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Algebra.Rig.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Classifier.OneLevel.
Require Import Category.Instance.Sets.Propositional.Full.
Require Import Category.Instance.CMon.
Require Import Category.Instance.Ab.
Require Import Category.Instance.Mod.
Require Import Category.Instance.Mod.Quotient.
Require Import Category.Instance.Mod.Quotient.Isomorphism.
Require Import Category.Instance.Mod.Spanning.
Require Import Category.Instance.Mod.Representable.
Require Export Category.Instance.Mod.FiniteGeneration.
Require Export Category.Instance.Mod.Noetherian.Submodules.
Require Export Category.Instance.Mod.Noetherian.Structure.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Equalizer.Fork.
Require Import Category.Structure.Coequalizer.
Require Import Category.Structure.Kernel.
Require Import Category.Structure.Abelian.

(** Mac Lane, VIII.3, Exercise 5. Finite generation is propositional.
    The left Noetherian hypothesis keeps kernels in the full subcategory.
    [Untruncate] is separate: it supplies representatives for the two
    normality factorizations, not generators for kernels or quotients. *)

#[local] Obligation Tactic := idtac.
Program Definition rmod_sub_factor {R : RingObject} {D M : RModObject R}
  (S : Submodule M) (h : RModHom D M)
  (mem : forall d, smod_mem S (cmon_map (rm_hom h) d)) :
  RModHom D (SubmoduleMod S) := {|
  rm_hom := {| cmon_map := {| morphism := fun d =>
    existT (smod_mem S) (cmon_map (rm_hom h) d) (mem d) |} |}
|}.
Next Obligation.
  intros R D M S h mem x y E; exact (proper_morphism (cmon_map (rm_hom h)) _ _ E).
Qed.
Next Obligation. intros R D M S h mem; exact (cmon_map_zero (rm_hom h)). Qed.
Next Obligation. intros R D M S h mem x y; exact (cmon_map_plus (rm_hom h) _ _). Qed.
Next Obligation. intros R D M S h mem a x; exact (rm_map_smul h a _). Qed.

Section Morphism.
Context {R : RingObject} {X Y : FGMod R} (f : X ~{FGMod R}~> Y).
Local Abbreviation C := (FGMod R).
Local Abbreviation F := (projT1 f).

Definition fg_kernel_obj (H : LeftNoetherian R) : C :=
  (SubmoduleMod (KernelSub F); fg_submodule H (projT2 X) (KernelSub F)).
Definition fg_kernel (H : LeftNoetherian R) : fg_kernel_obj H ~{C}~> X :=
  @fg_arrow R (fg_kernel_obj H) X (smod_incl (KernelSub F)).

Definition fg_kernel_is (H : LeftNoetherian R) :
  @IsKernel C FGMod_Zero X Y (fg_kernel_obj H) f (fg_kernel H).
Proof.
  constructor.
  - intros [a Ha]; exact Ha.
  - intros Z h E. refine {| unique_obj := @fg_arrow R Z (fg_kernel_obj H)
      (rmod_sub_factor (KernelSub F) (projT1 h) (fun d => E d)) |}.
    + intro d; reflexivity.
    + intros v Hv d; symmetry; exact (Hv d).
Defined.

Definition fg_coker_obj : C :=
  (QuotientMod (ImageSubmod F); fg_quotient (ImageSubmod F) (projT2 Y)).
Definition fg_coker : Y ~{C}~> fg_coker_obj :=
  @fg_arrow R Y fg_coker_obj (mquot_proj (ImageSubmod F)).

Definition fg_coker_is : @IsCokernel C FGMod_Zero X Y fg_coker_obj f fg_coker.
Proof.
  constructor.
  - intro a; apply (mquot_proj_kills (ImageSubmod F)). exists a; reflexivity.
  - intros Z h E.
    assert (kill : forall b, smod_mem (ImageSubmod F) b ->
      cmon_map (rm_hom (projT1 h)) b ≈ cmon_zero (projT1 Z)).
    { intros b [a Ha]; rewrite <- Ha.
      etransitivity; [exact (E a) | apply cmon_map_zero]. }
    pose (t := existT _ (projT1 h) kill : MKills (ImageSubmod F) (projT1 Z)).
    refine {| unique_obj := @fg_arrow R fg_coker_obj Z (mquot_med _ t) |}.
    + intro b; reflexivity.
    + intros v Hv b; symmetry; exact (Hv b).
Defined.

(** The regular module is cyclic, so testing a monomorphism on maps
    from it detects equality of elements. *)
Lemma fg_monic_injective : Monic f -> RModInjective F.
Proof.
  intros J a b E. pose (T := ((Ring_RMod R; fg_regular R) : C)).
  pose (u := @fg_arrow R T X (rmod_by_element R (projT1 X) a)).
  pose (v := @fg_arrow R T X (rmod_by_element R (projT1 X) b)).
  assert (K : f ∘ u ≈ f ∘ v).
  { intro s; change (cmon_map (rm_hom F) (rm_smul (projT1 X) s a) ≈
                     cmon_map (rm_hom F) (rm_smul (projT1 X) s b)).
    now rewrite !rm_map_smul, E. }
  pose proof ((@monic C _ _ f J T u v K) (rig_one R)) as L.
  change (rm_smul (projT1 X) (rig_one R) a ≈ rm_smul (projT1 X) (rig_one R) b) in L.
  now rewrite !rm_smul_one in L.
Qed.

Lemma fg_epic_image (J : Epic f) (b : carrier (cmon_setoid (projT1 Y))) :
  inhabited (smod_mem (ImageSubmod F) b).
Proof.
  apply (fst (mquot_proj_kernel (ImageSubmod F) b)).
  pose (z := @zero_mor C FGMod_Zero Y fg_coker_obj).
  assert (E : fg_coker ∘ f ≈ z ∘ f).
  { etransitivity; [exact (cokernel_comp_zero fg_coker_is) | symmetry; apply zero_mor_right]. }
  exact ((@epic C _ _ f J fg_coker_obj fg_coker z E) b).
Qed.

Definition fg_epic_surjective (U : Untruncate) (J : Epic f) : RModSurjective F :=
  fun b => choice_of_untr U _ (fg_epic_image J b).

Definition fg_monic_normal (U : Untruncate) (J : Monic f) :
  @IsKernel C FGMod_Zero Y fg_coker_obj X fg_coker f.
Proof.
  constructor.
  - etransitivity; [exact (cokernel_comp_zero fg_coker_is) | symmetry; apply zero_mor_right].
  - intros D h Eh.
    assert (pre : forall d, smod_mem (ImageSubmod F) (cmon_map (rm_hom (projT1 h)) d)).
    { intro d; apply (choice_of_untr U), (fst (mquot_proj_kernel _ _)); exact (Eh d). }
    pose (into := rmod_sub_factor (ImageSubmod F) (projT1 h) pre).
    pose (ret := rmod_image_retract F (rmod_injective_monic F (fg_monic_injective J))).
    pose (u := @fg_arrow R D X (rmod_hom_compose ret into)).
    assert (factor : f ∘ u ≈ h) by (intro d; exact (projT2 (pre d))).
    refine {| unique_obj := u; unique_property := factor |}.
    intros v Hv; apply (@monic C _ _ f J D).
    etransitivity; [exact factor | symmetry; exact Hv].
Defined.

Definition fg_epic_normal (H : LeftNoetherian R) (U : Untruncate) (J : Epic f) :
  @IsCokernel C FGMod_Zero (fg_kernel_obj H) X Y (fg_kernel H) f.
Proof.
  constructor.
  - etransitivity; [exact (kernel_comp_zero (fg_kernel_is H)) | symmetry; apply zero_mor_left].
  - intros D h Eh.
    assert (kill : forall a, smod_mem (KernelSub F) a ->
      cmon_map (rm_hom (projT1 h)) a ≈ cmon_zero (projT1 D)).
    { intros a Ha. etransitivity; [exact (Eh (existT (smod_mem (KernelSub F)) a Ha)) | apply cmon_map_zero]. }
    pose (t := existT _ (projT1 h) kill : MKills (KernelSub F) (projT1 D)).
    pose (pre := fg_epic_surjective U J).
    pose (s := @from (RMod R) _ _ (mod_surjective_image_iso F pre)).
    pose (u := @fg_arrow R Y D (rmod_hom_compose (mod_image_med F t) s)).
    assert (factor : u ∘ f ≈ h).
    { intro a; apply (mod_image_med_wd F t); exact (projT2 (pre (cmon_map (rm_hom F) a))). }
    refine {| unique_obj := u; unique_property := factor |}.
    intros v Hv; apply (@epic C _ _ f J D).
    etransitivity; [exact factor | symmetry; exact Hv].
Defined.
End Morphism.

Definition fg_module_Abelian {R : RingObject} (H : LeftNoetherian R) (U : Untruncate) :
  Abelian (FGMod R) :=
  @Build_Abelian (FGMod R) FGMod_Additive
    (@Build_HasKernels (FGMod R) FGMod_Zero
      (fun _ _ f => (fg_kernel_obj f H; (fg_kernel f H; fg_kernel_is f H))))
    (@Build_HasCokernels (FGMod R) FGMod_Zero
      (fun _ _ f => (fg_coker_obj f; (fg_coker f; fg_coker_is f))))
    (fun _ _ f => fg_monic_normal f U) (fun _ _ f => fg_epic_normal f H U).
