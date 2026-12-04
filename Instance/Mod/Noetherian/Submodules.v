From Stdlib Require Import Lists.List.
Require Import Category.Lib.
Require Import Category.Lib.Setoid.Propositional.
Require Import Category.Theory.Category.
Require Import Category.Theory.Algebra.Rig.
Require Import Category.Instance.Sets.
Require Import Category.Instance.CMon.
Require Import Category.Instance.Ab.
Require Import Category.Instance.Ab.Subtract.
Require Import Category.Instance.Ab.Character.Finite.
Require Import Category.Instance.Rng.
Require Import Category.Instance.Rng.Quotient.
Require Import Category.Instance.Mod.
Require Import Category.Instance.Mod.Coproduct.
Require Import Category.Instance.Mod.Quotient.
Require Import Category.Instance.Mod.Quotient.Isomorphism.
Require Import Category.Instance.Mod.Representable.
Require Import Category.Instance.Mod.Spanning.
Require Import Category.Instance.Mod.FiniteGeneration.

(** A left ideal is a submodule of the regular LEFT module; right
    absorption is neither assumed nor used. All finiteness assertions
    here are propositions. *)
Definition left_ideal_submodule {R : RingObject} (I : LeftIdeal R)
  : Submodule (Ring_RMod R) :=
  @Build_Submodule R (Ring_RMod R) (lidl_mem I) (lidl_resp I)
    (lidl_zero I) (lidl_plus I) (lidl_absorb_l I).

Definition LeftNoetherian (R : RingObject) : Prop :=
  forall I : LeftIdeal R, FinitelyGenerated (SubmoduleMod (left_ideal_submodule I)).

Definition NoetherianModule {R : RingObject} (M : RModObject R) : Prop :=
  forall S : Submodule M, FinitelyGenerated (SubmoduleMod S).

Lemma noetherian_regular {R : RingObject} (H : LeftNoetherian R) :
  NoetherianModule (Ring_RMod R).
Proof.
  intro S. exact (H (@Build_LeftIdeal R (smod_mem S) (smod_resp S)
                       (smod_zero S) (smod_plus S) (smod_smul S))).
Qed.

Lemma noetherian_trivial (R : RingObject) : NoetherianModule (RMod_trivial R).
Proof.
  intro S; exists nil; intros [a Ha]; destruct a; constructor.
  eapply mgen_resp with (a := cmon_zero (SubmoduleMod S)); [reflexivity | apply mgen_zero].
Qed.

(** The section of an image on carriers need not respect setoid
    equality. Lift actual list entries, not arbitrary equivalent
    representatives. *)
Local Lemma lift_list_entry {A B : Type} `{SA : Setoid A} `{SB : Setoid B}
  (g : A -> B) (f : B -> A) (fg : forall a, f (g a) ≈ a)
  (xs : list A) (a : A) :
  TIn a xs -> { b : B & TIn b (List.map g xs) ∧ f b ≈ a }.
Proof.
  induction xs as [|x xs IH]; simpl; intro H; [contradiction | ].
  destruct H as [E|H].
  - exists (g x); split; [left; reflexivity | ].
    etransitivity; [apply fg | symmetry; exact E].
  - destruct (IH H) as [b [Hb Eb]]. exists b; split; [right; exact Hb | exact Eb].
Qed.

(** Generators for the kernel, together with lifts of generators for the
    image, span the source. Membership in [ImageSubmod] already carries
    the lift; this lemma does not use witness selection. *)
Lemma fg_kernel_image {R : RingObject} {M N : RModObject R} (f : RModHom M N) :
  FinitelyGenerated (SubmoduleMod (KernelSub f)) ->
  FinitelyGenerated (ImageMod f) -> FinitelyGenerated M.
Proof.
  intros [ks K] [xs X].
  pose (k := smod_incl (KernelSub f)).
  pose (e := mod_image_cores f).
  pose (lift := fun p : smod_carrier (ImageSubmod f) => projT1 (projT2 p)).
  pose (gs := (List.map lift xs ++ List.map (cmon_map (rm_hom k)) ks)%list).
  exists gs. intro a; destruct (X (cmon_map (rm_hom e) a)) as [D].
  pose (T := @SubGenMod R M (fun x => TIn x gs)).
  pose (j := @rmod_hom_compose R _ _ _ e (smod_incl T)).
  assert (all_xs : forall x, TIn x xs -> smod_mem (ImageSubmod j) x).
  { intros x H.
    destruct (@lift_list_entry _ _ (is_setoid (cmon_setoid (ImageMod f)))
        (is_setoid (cmon_setoid M)) lift (cmon_map (rm_hom e))
        (fun p => projT2 (projT2 p)) xs x H) as [b [Hb E]].
    assert (Db : smod_mem T b).
    { apply mgen_base, mod_tin_app_l; exact Hb. }
    exists (existT (smod_mem T) b Db); exact E. }
  destruct (mgen_least _ (ImageSubmod j) all_xs _ D) as [[b Db] E].
  change (cmon_map (rm_hom f) b ≈ cmon_map (rm_hom f) a) in E.
  assert (Z : smod_mem (KernelSub f) (ab_sub M a b)).
  { change (cmon_map (rm_hom f) (ab_sub M a b) ≈ cmon_zero N).
    rewrite ab_map_sub, E; apply ab_sub_self. }
  pose (diff := existT (smod_mem (KernelSub f)) (ab_sub M a b) Z).
  destruct (K diff) as [Dk]. constructor.
  eapply mgen_resp; [exact (ab_add_sub_cancel M a b) | ].
  apply mgen_plus; [exact Db | ].
  exact (mod_span_linear k ks gs
    (fun x H => mgen_base _ _ (mod_tin_app_r _ _ _ (mod_tin_map k ks x H))) diff Dk).
Qed.

(** An injective map identifies its source with its image. The image
    retraction reads the witness in the submodule rather than selecting
    a representative from a proposition. *)
Lemma fg_of_noetherian_embedding {R : RingObject} {M N : RModObject R}
  (i : RModHom M N) : RModInjective i -> NoetherianModule N -> FinitelyGenerated M.
Proof.
  intros inj H. pose (g := rmod_image_retract i (rmod_injective_monic i inj)).
  apply (fg_surjective g).
  - apply rmod_surjective_prop. intro a.
    exists (cmon_map (rm_hom (mod_image_cores i)) a); reflexivity.
  - exact (H (ImageSubmod i)).
Qed.

(** Project a submodule of a direct sum onto the first summand. Its
    image lies in that summand, and its kernel embeds in the second. *)
Lemma noetherian_product {R : RingObject} (M N : RModObject R) :
  NoetherianModule M -> NoetherianModule N -> NoetherianModule (RMod_product M N).
Proof.
  intros HM HN S.
  pose (u := rmod_hom_compose (RMod_exl M N) (smod_incl S)).
  pose (v := rmod_hom_compose (RMod_exr M N)
    (rmod_hom_compose (smod_incl S) (smod_incl (KernelSub u)))).
  apply (fg_kernel_image u).
  - apply (fg_of_noetherian_embedding v); [ | exact HN].
    intros [[[x y] P] Z] [[[x' y'] P'] Z'] E. split.
    + etransitivity; [exact Z | symmetry; exact Z'].
    + exact E.
  - exact (HM (ImageSubmod u)).
Qed.

(** Inverse image along a module map, with the induced map onto the
    original submodule when the ambient map is surjective. *)
Definition rmod_inverse_sub {R : RingObject} {M N : RModObject R}
  (f : RModHom M N) (S : Submodule N) : Submodule M.
Proof.
  refine (@Build_Submodule R M (fun x => smod_mem S (cmon_map (rm_hom f) x)) _ _ _ _).
  - intros x y E; apply smod_at. exact (proper_morphism (cmon_map (rm_hom f)) _ _ E).
  - apply (smod_at S (a := cmon_zero N)); [symmetry; apply cmon_map_zero | apply smod_zero].
  - intros x y H K. eapply smod_at; [symmetry; apply cmon_map_plus | now apply smod_plus].
  - intros a x H. eapply smod_at; [symmetry; apply rm_map_smul | now apply smod_smul].
Defined.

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

Definition rmod_inverse_sub_map {R : RingObject} {M N : RModObject R}
  (f : RModHom M N) (S : Submodule N) :
  RModHom (SubmoduleMod (rmod_inverse_sub f S)) (SubmoduleMod S) :=
  rmod_sub_factor S (rmod_hom_compose f (smod_incl (rmod_inverse_sub f S)))
    (fun x => projT2 x).

Lemma noetherian_surjective {R : RingObject} {M N : RModObject R}
  (f : RModHom M N) : RModPropSurjective f -> NoetherianModule M -> NoetherianModule N.
Proof.
  intros onto HM S. apply (fg_surjective (rmod_inverse_sub_map f S)); [ | apply HM].
  intros [b Hb]; destruct (onto b) as [a E].
  pose (H := @pequiv_to _ _ (cmon_prop N) _ _ E).
  assert (Ha : smod_mem (rmod_inverse_sub f S) a).
  { eapply (smod_at S (a := b)); [symmetry; exact H | exact Hb]. }
  exists (existT (smod_mem (rmod_inverse_sub f S)) a Ha).
  apply pequiv_from; exact H.
Qed.

(** The coordinate map from a finite power of the regular module.
    Each new coordinate contributes the multiple of one generator;
    the empty tuple maps to zero. *)
Fixpoint regular_power (R : RingObject) (n : nat) : RModObject R :=
  match n with
  | O => RMod_trivial R
  | S k => RMod_product (Ring_RMod R) (regular_power R k)
  end.

Lemma noetherian_regular_power {R : RingObject} (H : LeftNoetherian R) (n : nat) :
  NoetherianModule (regular_power R n).
Proof.
  induction n as [|k IH]; simpl.
  - apply noetherian_trivial.
  - apply noetherian_product; [exact (noetherian_regular H) | exact IH].
Qed.

Fixpoint mod_coordinates {R : RingObject} (M : RModObject R)
  (xs : list (carrier (cmon_setoid M))) :
  RModHom (regular_power R (List.length xs)) M :=
  match xs with
  | nil => RMod_zero_hom M
  | cons x tail => RMod_copair (rmod_by_element R M x) (mod_coordinates M tail)
  end.

Lemma mod_coordinates_generators {R : RingObject} (M : RModObject R)
  (xs : list (carrier (cmon_setoid M))) :
  forall a, TIn a xs -> smod_mem (ImageSubmod (mod_coordinates M xs)) a.
Proof.
  induction xs as [|x xs IH]; intros a Ha; simpl in Ha; [contradiction | ].
  destruct Ha as [E|H].
  - exists (rig_one R, cmon_zero (regular_power R (List.length xs))).
    change (cmon_plus M (rm_smul M (rig_one R) x)
      (cmon_map (rm_hom (mod_coordinates M xs)) (cmon_zero _)) ≈ a).
    rewrite rm_smul_one, cmon_map_zero, cmon_plus_zero_r; symmetry; exact E.
  - destruct (IH _ H) as [c E]. exists (rig_zero R, c).
    change (cmon_plus M (rm_smul M (rig_zero R) x)
      (cmon_map (rm_hom (mod_coordinates M xs)) c) ≈ a).
    rewrite rm_smul_zero_l, cmon_plus_zero_l; exact E.
Qed.

Theorem fg_noetherian_module {R : RingObject} (H : LeftNoetherian R)
  (M : RModObject R) : FinitelyGenerated M -> NoetherianModule M.
Proof.
  intros [xs spans]. apply (noetherian_surjective (mod_coordinates M xs)).
  - intro a; destruct (spans a) as [D].
    destruct (mgen_least _ (ImageSubmod (mod_coordinates M xs))
                (mod_coordinates_generators M xs) a D) as [c E].
    exists c; apply pequiv_from; exact E.
  - exact (noetherian_regular_power H (List.length xs)).
Qed.

Corollary fg_submodule {R : RingObject} (H : LeftNoetherian R)
  {M : RModObject R} (G : FinitelyGenerated M) (S : Submodule M) :
  FinitelyGenerated (SubmoduleMod S).
Proof. exact (fg_noetherian_module H M G S). Qed.
