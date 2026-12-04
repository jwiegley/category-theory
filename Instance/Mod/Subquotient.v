Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Subobject.
Require Import Category.Theory.Algebra.Rig.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Coequalizer.
Require Import Category.Structure.Kernel.
Require Import Category.Structure.Abelian.Subquotient.
Require Import Category.Instance.Sets.
Require Import Category.Instance.CMon.
Require Import Category.Instance.Ab.
Require Import Category.Instance.Rng.
Require Import Category.Instance.Mod.
Require Import Category.Instance.Mod.Quotient.
Require Import Category.Instance.Mod.Spanning.
Require Import Category.Instance.Mod.Noetherian.Submodules.

(** * Subquotients of modules

    The projection onto the quotient by the image of a linear map is
    its cokernel. For an inclusion U ≤ V this just divides the elements
    of V by differences in U. Neither construction needs a choice of
    representatives. *)

Section ModuleCokernels.
Context {R : RingObject} {X Y : RModObject R} (f : X ~{RMod R}~> Y).

(** It suffices to identify S with the image of f. A map annihilating
    f then annihilates S and descends through the usual module quotient. *)
Definition rmod_cokernel_of_image (S : Submodule Y)
  (lands : forall x, smod_mem S (cmon_map (rm_hom f) x))
  (covers : forall y, smod_mem S y -> smod_mem (ImageSubmod f) y) :
  IsCokernel f (mquot_proj S).
Proof.
  constructor.
  - intro x; apply (mquot_proj_kills S); apply lands.
  - intros Q h E.
    assert (kill : forall y, smod_mem S y -> cmon_map (rm_hom h) y ≈ cmon_zero Q).
    { intros y Hy. destruct (covers y Hy) as [x Hx]; rewrite <- Hx.
      etransitivity; [exact (E x) | apply cmon_map_zero]. }
    pose (p := existT _ h kill : MKills S Q).
    refine {| unique_obj := mquot_med S p |}.
    + exact (mquot_med_commutes S p).
    + exact (mquot_med_unique S p).
Defined.

Definition rmod_image_cokernel : IsCokernel f (mquot_proj (ImageSubmod f)).
Proof.
  apply rmod_cokernel_of_image; [intro x; exists x; reflexivity | intros y Hy; exact Hy].
Defined.
End ModuleCokernels.

Definition RMod_HasCokernels (R : RingObject) : @HasCokernels (RMod R) (RMod_Zero R) :=
  @Build_HasCokernels (RMod R) (RMod_Zero R)
    (fun X Y f => (QuotientMod (ImageSubmod f);
                   (mquot_proj (ImageSubmod f); rmod_image_cokernel f))).

Section Nested.
Context {R : RingObject} {M : RModObject R} (U V : Submodule M).
Context (incl : forall x, smod_mem U x -> smod_mem V x).

Definition submodule_le_subobject : sub_le (smod_subobj U) (smod_subobj V).
Proof using M R U V incl.
  exists (rmod_sub_factor V (smod_incl U) (fun x => incl (`1 x) (`2 x))).
  intro x; reflexivity.
Defined.

Local Abbreviation pre := (rmod_inverse_sub (smod_incl V) U).

Definition rmod_nested_cokernel : IsCokernel (`1 submodule_le_subobject) (mquot_proj pre).
Proof.
  apply rmod_cokernel_of_image.
  - intros [x Hx]; exact Hx.
  - intros [y Hy] H. exists (y; H). change (y ≈ y); reflexivity.
Defined.

(** Independent of how the category has chosen its cokernels. *)
Context (CK : @HasCokernels (RMod R) (RMod_Zero R)).
Definition rmod_subquotient_iso :
  subquotient (CK := CK) submodule_le_subobject ≅[RMod R] QuotientMod pre :=
  `1 (subquotient_compare (CK := CK) submodule_le_subobject _ rmod_nested_cokernel).

Lemma rmod_subquotient_iso_proj :
  to rmod_subquotient_iso ∘ subquotient_proj (CK := CK) submodule_le_subobject ≈ mquot_proj pre.
Proof.
  exact (`2 (subquotient_compare (CK := CK) submodule_le_subobject _ rmod_nested_cokernel)).
Qed.
End Nested.
