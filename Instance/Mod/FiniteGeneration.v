From Stdlib Require Import Lists.List.
Require Import Category.Lib.
Require Import Category.Lib.Setoid.Propositional.
Require Import Category.Theory.Category.
Require Import Category.Theory.Algebra.Rig.
Require Import Category.Instance.Sets.
Require Import Category.Instance.CMon.
Require Import Category.Instance.Ab.
Require Import Category.Instance.Ab.Character.Finite.
Require Import Category.Instance.Rng.
Require Import Category.Instance.Mod.
Require Import Category.Instance.Mod.Coproduct.
Require Import Category.Instance.Mod.Quotient.
Require Import Category.Instance.Mod.Spanning.

(** Finite generation of a left module is a property, not a choice of
    coordinates. Neither the generators nor the derivations witnessing
    membership in their span can be read out of [FinitelyGenerated]. *)
Definition mod_span {R : RingObject} (M : RModObject R)
  (gs : list (carrier (cmon_setoid M))) :=
  @MGen R M (fun x => TIn x gs).

Definition FinitelyGenerated {R : RingObject} (M : RModObject R) : Prop :=
  exists gs, forall x, inhabited (mod_span M gs x).

Lemma fg_cyclic {R : RingObject} (M : RModObject R)
  (m : carrier (cmon_setoid M))
  (coordinates : forall x : carrier (cmon_setoid M),
    { r : carrier (rig_setoid R) & rm_smul M r m ≈ x }) : FinitelyGenerated M.
Proof.
  exists (cons m nil); intro x; destruct (coordinates x) as [r H].
  constructor. eapply mgen_resp; [exact H | ].
  apply mgen_smul, mgen_base. left; reflexivity.
Qed.

Lemma fg_regular (R : RingObject) : FinitelyGenerated (Ring_RMod R).
Proof.
  apply (fg_cyclic (Ring_RMod R) (rig_one R)).
  intro a; exists a; apply rig_mul_one_r.
Qed.

Lemma fg_trivial (R : RingObject) : FinitelyGenerated (RMod_trivial R).
Proof.
  exists nil. intros []; constructor.
  exact (@mgen_zero R (RMod_trivial R) (fun a => TIn a nil)).
Qed.

(** A linear map takes a derivation on the source generators to a
    derivation on the target generators. *)
Lemma mod_span_linear {R : RingObject} {M N : RModObject R}
  (f : RModHom M N) (xs : list (carrier (cmon_setoid M)))
  (ys : list (carrier (cmon_setoid N)))
  (base : forall a, TIn a xs -> mod_span N ys (cmon_map (rm_hom f) a)) :
  forall x, mod_span M xs x -> mod_span N ys (cmon_map (rm_hom f) x).
Proof.
  intros x D; induction D as [a H|a b E D IH| |a b Da IHa Db IHb|r a Da IHa].
  - exact (base a H).
  - eapply mgen_resp; [exact (proper_morphism (cmon_map (rm_hom f)) _ _ E) | exact IH].
  - eapply mgen_resp; [symmetry; exact (cmon_map_zero (rm_hom f)) | apply mgen_zero].
  - eapply mgen_resp; [symmetry; exact (cmon_map_plus (rm_hom f) a b) | ].
    now apply mgen_plus.
  - eapply mgen_resp; [symmetry; exact (rm_map_smul f r a) | now apply mgen_smul].
Qed.

Lemma mod_tin_map {R : RingObject} {M N : RModObject R} (f : RModHom M N)
  (xs : list (carrier (cmon_setoid M))) (a : carrier (cmon_setoid M)) :
  TIn a xs -> TIn (cmon_map (rm_hom f) a) (List.map (cmon_map (rm_hom f)) xs).
Proof.
  induction xs as [|x xs IH]; simpl; intro H; [exact H | ].
  destruct H as [E|H].
  - left; exact (proper_morphism (cmon_map (rm_hom f)) _ _ E).
  - right; exact (IH H).
Qed.

Lemma fg_surjective {R : RingObject} {M N : RModObject R} (f : RModHom M N) :
  RModPropSurjective f -> FinitelyGenerated M -> FinitelyGenerated N.
Proof.
  intros onto [xs spans]. exists (List.map (cmon_map (rm_hom f)) xs).
  intro b; destruct (onto b) as [a E]; destruct (spans a) as [D].
  constructor. eapply mgen_resp; [exact (@pequiv_to _ _ (cmon_prop N) _ _ E) | ].
  eapply (mod_span_linear f xs); [ | exact D].
  intros x H; apply mgen_base; exact (mod_tin_map f xs x H).
Qed.

Lemma fg_quotient {R : RingObject} {M : RModObject R} (S : Submodule M) :
  FinitelyGenerated M -> FinitelyGenerated (QuotientMod S).
Proof. apply (fg_surjective (mquot_proj S)), rmod_surjective_prop, mquot_proj_surjective. Qed.

Section Append.
Context {A : Type} `{SA : Setoid A}.
Lemma mod_tin_app_l (xs ys : list A) (a : A) :
  TIn a xs -> TIn a (xs ++ ys).
Proof.
  induction xs as [|x xs IH]; simpl; [contradiction | ].
  intros [E|H]; [left; exact E | right; exact (IH H)].
Qed.
Lemma mod_tin_app_r (xs ys : list A) (a : A) :
  TIn a ys -> TIn a (xs ++ ys).
Proof. intro H; induction xs as [|x xs IH]; simpl; [exact H | right; exact IH]. Qed.
End Append.

Lemma fg_product {R : RingObject} (M N : RModObject R) :
  FinitelyGenerated M -> FinitelyGenerated N -> FinitelyGenerated (RMod_product M N).
Proof.
  intros [xs spanX] [ys spanY].
  pose (i := RMod_inl M N); pose (j := RMod_inr M N).
  exists ((List.map (cmon_map (rm_hom i)) xs) ++ (List.map (cmon_map (rm_hom j)) ys))%list.
  intros [a b]; destruct (spanX a) as [Da]; destruct (spanY b) as [Db].
  constructor. eapply mgen_resp with (a := cmon_plus (RMod_product M N) (cmon_map (rm_hom i) a) (cmon_map (rm_hom j) b)).
  - split; simpl; [apply cmon_plus_zero_r | apply cmon_plus_zero_l].
  - apply mgen_plus.
    + eapply (mod_span_linear i xs); [ | exact Da].
      intros x H; apply mgen_base, mod_tin_app_l; exact (mod_tin_map i xs x H).
    + eapply (mod_span_linear j ys); [ | exact Db].
      intros y H; apply mgen_base, mod_tin_app_r; exact (mod_tin_map j ys y H).
Qed.
