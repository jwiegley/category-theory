Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Construction.Product.
Require Import Category.Construction.Opposite.
Require Import Category.Construction.Quotient.
Require Import Category.Functor.Bifunctor.
Require Import Category.Functor.Opposite.
Require Import Category.Instance.Fun.
Require Import Category.Instance.Fun.Eval.
Require Import Category.Instance.Fun.Creation.
Require Import Category.Instance.Fun.Discrete.
Require Import Category.Instance.Discrete.
Require Import Category.Structure.Wedge.
Require Import Category.Structure.End.
Require Import Category.Structure.Coend.
Require Import Category.Structure.End.Functorial.
Require Import Category.Structure.End.Preservation.
Require Import Category.Structure.End.Pointwise.

(** * Creation of universal wedges

    Like [CreatesLimit], creation asks for a lift of each universal
    wedge, up to an isomorphism respecting the legs, and reflection of
    universality. [CreatesEnd] instead asks to lift every wedge. *)
Section WedgeIso.
Context {C X : Category} {S : C^op ∏ C ⟶ X}.
Definition WedgeIso (V W : Wedge S) : Type :=
  { i : Wedge_to_obj S V ≅[X] Wedge_to_obj S W &
    ∀ c : C, @wedge_map _ _ _ W c ∘ to i ≈ @wedge_map _ _ _ V c }.

Definition end_wedge_iso (V W : Wedge S) (HV : IsEnd V) (HW : IsEnd W) : WedgeIso V W :=
  (end_comparison HV HW; fun c => unique_property (HW V) c).

Lemma wedge_iso_transport (V W : Wedge S) (i : WedgeIso V W) (HW : IsEnd W) : IsEnd V.
Proof.
  destruct i as [i h]; intro U; pose (m := HW U).
  refine (Build_Unique _ _ _ (from i ∘ unique_obj m) _ _).
  - intro c; rewrite <- h, !comp_assoc.
    rewrite <- (comp_assoc (@wedge_map _ _ _ W c)), iso_to_from, id_right.
    exact (unique_property m c).
  - intros f hf.
    rewrite <- (id_left f), <- (iso_from_to i), <- comp_assoc.
    apply compose_respects; [reflexivity|].
    apply (uniqueness m); intro c; rewrite comp_assoc, h; exact (hf c).
Qed.
End WedgeIso.

Section UniversalCreation.
Context {C X Y : Category} (S : C^op ∏ C ⟶ X) (H : X ⟶ Y).
Record CreatesUniversalEnd := {
  end_lift : ∀ V : Wedge (H ◯ S), IsEnd V → Wedge S;
  end_lift_iso : ∀ V e, WedgeIso (FWedge S H (end_lift V e)) V;
  end_lift_reflect : ∀ W : Wedge S, IsEnd (FWedge S H W) → IsEnd W
}.

Definition created_universal_end (K : CreatesUniversalEnd) (E : End (H ◯ S)) : End S.
Proof.
  pose (V := @end_wedge _ _ _ E).
  pose (e := @ump_ends _ _ _ E).
  refine (@Build_End _ _ _ (end_lift K V e) _).
  apply (end_lift_reflect K).
  exact (wedge_iso_transport _ _ (end_lift_iso K V e) e).
Defined.
Definition end_lift_unique (K : CreatesUniversalEnd) (V : Wedge (H ◯ S)) (e : IsEnd V)
  (W : Wedge S) (i : WedgeIso (FWedge S H W) V) : WedgeIso W (end_lift K V e) :=
  end_wedge_iso _ _ (end_lift_reflect K W (wedge_iso_transport _ _ i e))
    (end_lift_reflect K _ (wedge_iso_transport _ _ (end_lift_iso K V e) e)).

End UniversalCreation.

Definition CreatesUniversalCoend {C X Y : Category} (S : C^op ∏ C ⟶ X) (H : X ⟶ Y) : Type :=
  @CreatesUniversalEnd (C^op) (X^op) (Y^op) (S^op) (H^op).

Definition created_universal_coend {C X Y : Category} (S : C^op ∏ C ⟶ X) (H : X ⟶ Y)
  (K : CreatesUniversalCoend S H) (E : Coend (H ◯ S)) : Coend S.
Proof.
  pose (W := @end_wedge (C^op) (Y^op) ((H ◯ S)^op) E).
  refine (@created_universal_end (C^op) (X^op) (Y^op) (S^op) (H^op) K
    (@Build_End (C^op) (Y^op) ((H^op) ◯ (S^op))
      (@Build_Wedge (C^op) (Y^op) ((H^op) ◯ (S^op)) (Wedge_to_obj _ W)
        (fun c => @wedge_map _ _ _ W c) (fun a b f => @ump_wedges _ _ _ W a b f)) _)).
  intro V; exact (@ump_ends _ _ _ E (@Build_Wedge (C^op) (Y^op) ((H ◯ S)^op)
    (Wedge_to_obj _ V) (fun c => @wedge_map _ _ _ V c) (fun a b f => @ump_wedges _ _ _ V a b f))).
Defined.

(** * Restriction to the objects of a parameter category (Exercise 4)

    This is the same strength of creation as [Res_CreatesLimit]: lift a
    universal wedge to a universal wedge, compare downstairs by an
    isomorphism of wedges, and reflect universality. No equality of
    functor records or of their law fields is required.

    Given chosen fibre ends, restrict the assembled pointwise end.
    Any other universal wedge downstairs is isomorphic to this one;
    evaluating the isomorphism gives the needed comparison at each
    parameter. Dually for coends. *)
Section DiscreteEnd.
Context {C P X : Category} (D : C^op ∏ C ⟶ [P, X]).
Local Abbreviation R := (@Res P X).
Context (E : ∀ p : P, End ((@Eval P X p) ◯ D)).
Local Abbreviation W := (pointwise_end_wedge D E).

Definition Res_preserves_pointwise_end : IsEnd (FWedge D R W).
Proof using Type E.
  apply pointwise_wedge_is_end; intros p V.
  refine (@ump_ends _ _ _ (E p) (@Build_Wedge C X ((@Eval P X p) ◯ D)
    (Wedge_to_obj _ V) (fun c => @wedge_map _ _ _ V c)
    (fun a b f => @ump_wedges _ _ _ V a b f))).
Defined.

Definition Res_reflects_end (V : Wedge D) (HV : IsEnd (FWedge D R V)) : IsEnd V.
Proof using Type E.
  apply pointwise_wedge_is_end; intro p.
  pose (i := end_wedge_iso _ _ HV Res_preserves_pointwise_end).
  refine (wedge_iso_transport (eval_wedge D V p) (eval_wedge D W p) _ _).
  - exists (fobj_iso (@Eval (@ObjCat P) X p) _ _ (`1 i)); intro c; exact (`2 i c p).
  - exact (@ump_ends _ _ _ (E p)).
Defined.

Definition discrete_inclusion_creates_ends : CreatesUniversalEnd D R.
Proof using Type E.
  refine {| end_lift := fun _ _ => W; end_lift_reflect := Res_reflects_end |}.
  intros V HV; exact (end_wedge_iso _ _ Res_preserves_pointwise_end HV).
Defined.
End DiscreteEnd.

Section DiscreteCoend.
Context {C P X : Category} (D : C^op ∏ C ⟶ [P, X]).
Local Abbreviation R := (@Res P X).
Local Abbreviation RD := (@Opposite_Functor [P, X] [@ObjCat P, X] R).
Local Abbreviation DS := (@Opposite_Functor (C^op ∏ C) [P, X] D).
Local Abbreviation restricted W := (@FWedge (C^op) ([P, X]^op) ([ObjCat, X]^op) DS RD W).
Context (E : ∀ p : P, Coend ((@Eval P X p) ◯ D)).
Local Abbreviation W := (pointwise_coend_wedge D E).

Definition Res_preserves_pointwise_coend : IsEnd (restricted W).
Proof using Type E.
  pose (F := (R ◯ D)^op).
  pose (M := @Build_Wedge (C^op) ([ObjCat, X]^op) F (Wedge_to_obj _ (restricted W))
    (fun c => @wedge_map _ _ _ (restricted W) c)
    (fun a b f => @ump_wedges _ _ _ (restricted W) a b f)).
  assert (HM : IsEnd M).
  { apply (@pointwise_cowedge_is_coend (@ObjCat P) C X (R ◯ D)); intros p V.
    exact (@ump_ends _ _ _ (E p) (@Build_Wedge (C^op) (X^op) (((@Eval P X p) ◯ D)^op)
      (Wedge_to_obj _ V) (fun c => @wedge_map _ _ _ V c)
      (fun a b f => @ump_wedges _ _ _ V a b f))). }
  intro V; exact (HM (@Build_Wedge (C^op) ([ObjCat, X]^op) F (Wedge_to_obj _ V)
    (fun c => @wedge_map _ _ _ V c) (fun a b f => @ump_wedges _ _ _ V a b f))).
Defined.

Definition Res_reflects_coend (V : Cowedge D) (HV : IsEnd (restricted V)) : IsEnd V.
Proof using Type E.
  apply pointwise_cowedge_is_coend; intro p.
  pose (i := end_wedge_iso _ _ HV Res_preserves_pointwise_coend).
  refine (wedge_iso_transport (eval_cowedge D V p) (eval_cowedge D W p) _ _).
  - exists (fobj_iso ((@Eval (@ObjCat P) X p)^op) _ _ (`1 i)); intro c; exact (`2 i c p).
  - exact (@ump_ends _ _ _ (E p)).
Defined.

Definition discrete_inclusion_creates_coends : CreatesUniversalCoend D R.
Proof using Type E.
  unshelve refine (@Build_CreatesUniversalEnd (C^op) ([P, X]^op) ([ObjCat, X]^op) DS RD
    (fun _ _ => W) _ Res_reflects_coend).
  intros V HV; exact (end_wedge_iso _ _ Res_preserves_pointwise_coend HV).
Defined.
End DiscreteCoend.

(** When parameter objects have decidable equality, no prior choices
    of fibre ends are needed. A competing wedge in one fibre extends
    to a family by keeping the given end at every other object. The
    same replacement extends a competing mediator for uniqueness.
    Neither an unrestricted extraction of fibre ends from one end
    downstairs nor strict creation of every wedge is asserted. *)
Section Family.
Context {P C X : Category} (dec : ObjDecEq P) (S : P → (C^op ∏ C ⟶ X)).
Local Abbreviation apex W := (fun p => Wedge_to_obj (S p) (W p)).
Local Abbreviation legs W := (fun p c => @wedge_map _ _ (S p) (W p) c).
Context (W : ∀ p, Wedge (S p)).
Definition family_end_property : Type := ∀ (V : ∀ p, Wedge (S p)),
  { u : ∀ p, apex V p ~{X}~> apex W p &
    (∀ p c, legs W p c ∘ u p ≈ legs V p c) *
    (∀ (v : ∀ p, apex V p ~{X}~> apex W p),
      (∀ p c, legs W p c ∘ v p ≈ legs V p c) → ∀ p, u p ≈ v p) }%type.

Definition patch_wedge (p : P) (V : Wedge (S p)) (q : P) : Wedge (S q) :=
  match @obj_eq_dec P dec p q with
  | left e => match e with eq_refl => V end
  | right _ => W q
  end.

Definition patch_arrow (p : P) (V : Wedge (S p))
  (v : Wedge_to_obj (S p) V ~{X}~> apex W p) (q : P) :
  Wedge_to_obj (S q) (patch_wedge p V q) ~{X}~> apex W q.
Proof.
  unfold patch_wedge; destruct (@obj_eq_dec P dec p q) as [e|n].
  - destruct e; exact v.
  - exact id.
Defined.

Lemma patch_arrow_leg (p : P) (V : Wedge (S p))
  (v : Wedge_to_obj (S p) V ~{X}~> apex W p)
  (h : ∀ c, legs W p c ∘ v ≈ @wedge_map _ _ _ V c) (q : P) (c : C) :
  legs W q c ∘ patch_arrow p V v q ≈ @wedge_map _ _ _ (patch_wedge p V q) c.
Proof.
  unfold patch_arrow, patch_wedge; destruct (@obj_eq_dec P dec p q) as [e|n].
  - destruct e; exact (h c).
  - apply id_right.
Qed.

Lemma patch_choice_at (p : P) : @obj_eq_dec P dec p p = left eq_refl.
Proof.
  destruct (@obj_eq_dec P dec p p) as [e|n].
  - now rewrite (@obj_uip P dec p p e eq_refl).
  - contradiction n; reflexivity.
Qed.

Definition family_end_at (H : family_end_property) (p : P) : IsEnd (W p).
Proof using Type dec.
  intro V; destruct (H (patch_wedge p V)) as [u [hu uu]].
  generalize (u p), (hu p), (fun v h => uu (patch_arrow p V v) (patch_arrow_leg p V v h) p).
  unfold patch_arrow, patch_wedge; rewrite patch_choice_at; simpl.
  intros m hm mu; exact (Build_Unique _ _ _ m hm mu).
Defined.
End Family.

Section DiscreteFibre.
Context {P C X : Category} (dec : ObjDecEq P) (D : C^op ∏ C ⟶ [@ObjCat P, X]).
Local Abbreviation F p := ((@Eval (@ObjCat P) X p) ◯ D).

Definition discrete_wedge (V : ∀ p : P, Wedge (F p)) : Wedge D.
Proof.
  pose (A := (DiscreteCat_Functor (fun p => Wedge_to_obj _ (V p)) : @ObjCat P ⟶ X)).
  refine (@Build_Wedge C [ObjCat, X] D
    A
    (fun c => Discrete_Transform (F := A) (G := D (c,c)) (fun p => @wedge_map _ _ _ (V p) c)) _).
  intros a b f p; exact (@ump_wedges _ _ _ (V p) a b f).
Defined.

Definition discrete_end_fibres (W : Wedge D) (H : IsEnd W) (p : P) : IsEnd (eval_wedge D W p).
Proof using Type dec.
  apply (family_end_at dec (fun q => F q) (eval_wedge D W)); intro V.
  pose (m := H (discrete_wedge V)).
  refine ((fun q => transform[unique_obj m] q); (_, _)).
  - intros q c; exact (unique_property m c q).
  - intros v h q; exact (uniqueness m (Discrete_Transform (F := Wedge_to_obj _ (discrete_wedge V)) (G := Wedge_to_obj _ W) v) (fun c r => h r c) q).
Defined.

Definition discrete_cowedge (V : ∀ p : P, Cowedge (F p)) : Cowedge D.
Proof.
  pose (A := (@DiscreteCat_Functor _ X (fun p => (Wedge_to_obj _ (V p) : X)) : @ObjCat P ⟶ X)).
  refine (@Build_Wedge (C^op) ([ObjCat, X]^op) (D^op)
    A
    (fun c => Discrete_Transform (F := D (c,c)) (G := A) (fun p => @wedge_map _ _ _ (V p) c)) _).
  intros a b f p; exact (@ump_wedges _ _ _ (V p) a b f).
Defined.

Definition discrete_coend_fibres (W : Cowedge D) (H : IsEnd W) (p : P) : IsEnd (eval_cowedge D W p).
Proof using Type dec.
  apply (@family_end_at P (C^op) (X^op) dec (fun q => (F q)^op) (eval_cowedge D W)); intro V.
  pose (m := H (discrete_cowedge V)).
  refine ((fun q => transform[unique_obj m] q); (_, _)).
  - intros q c; exact (unique_property m c q).
  - intros v h q; exact (uniqueness m (Discrete_Transform (F := Wedge_to_obj _ W) (G := Wedge_to_obj _ (discrete_cowedge V)) v) (fun c r => h r c) q).
Defined.
End DiscreteFibre.

Section DecidableRestriction.
Context {P C X : Category} (dec : ObjDecEq P) (D : C^op ∏ C ⟶ [P, X]).
Local Abbreviation R := (@Res P X).
Local Abbreviation F p := ((@Eval P X p) ◯ D).

Definition extract_res_end (V : Wedge (R ◯ D)) (H : IsEnd V) (p : P) : End (F p).
Proof using Type dec.
  refine (@Build_End C X (F p)
    (@Build_Wedge C X (F p) (Wedge_to_obj _ V p)
       (fun c => transform[@wedge_map _ _ _ V c] p) (fun a b f => @ump_wedges _ _ _ V a b f p)) _).
  intro W; exact (discrete_end_fibres dec (R ◯ D) V H p
    (@Build_Wedge C X ((@Eval (@ObjCat P) X p) ◯ (R ◯ D)) (Wedge_to_obj _ W)
      (fun c => @wedge_map _ _ _ W c) (fun a b f => @ump_wedges _ _ _ W a b f))).
Defined.

Definition discrete_inclusion_creates_ends_dec : CreatesUniversalEnd D R.
Proof using Type dec.
  refine {| end_lift := fun V H => pointwise_end_wedge D (extract_res_end V H) |}.
  - intros V H; exact (end_wedge_iso _ _ (Res_preserves_pointwise_end D (extract_res_end V H)) H).
  - intros V H; exact (Res_reflects_end D (extract_res_end (FWedge D R V) H) V H).
Defined.

Local Abbreviation DS := (@Opposite_Functor (C^op ∏ C) [P, X] D).
Local Abbreviation RD := (@Opposite_Functor [P, X] [@ObjCat P, X] R).

Definition extract_res_coend (V : @Wedge (C^op) ([ObjCat, X]^op) (RD ◯ DS)) (H : IsEnd V) (p : P) : Coend (F p).
Proof using Type dec.
  pose (V' := @Build_Wedge (C^op) ([ObjCat, X]^op) ((R ◯ D)^op) (Wedge_to_obj _ V)
    (fun c => @wedge_map _ _ _ V c) (fun a b f => @ump_wedges _ _ _ V a b f)).
  assert (H' : IsEnd V').
  { intro W; exact (H (@Build_Wedge (C^op) ([ObjCat, X]^op) (RD ◯ DS) (Wedge_to_obj _ W)
      (fun c => @wedge_map _ _ _ W c) (fun a b f => @ump_wedges _ _ _ W a b f))). }
  refine (@Build_End (C^op) (X^op) ((F p)^op)
    (@Build_Wedge (C^op) (X^op) ((F p)^op) (Wedge_to_obj _ V p)
       (fun c => transform[@wedge_map _ _ _ V c] p) (fun a b f => @ump_wedges _ _ _ V a b f p)) _).
  intro W; exact (discrete_coend_fibres dec (R ◯ D) V' H' p
    (@Build_Wedge (C^op) (X^op) (((@Eval (@ObjCat P) X p) ◯ (R ◯ D))^op) (Wedge_to_obj _ W)
      (fun c => @wedge_map _ _ _ W c) (fun a b f => @ump_wedges _ _ _ W a b f))).
Defined.

Definition discrete_inclusion_creates_coends_dec : CreatesUniversalCoend D R.
Proof using Type dec.
  refine (@Build_CreatesUniversalEnd (C^op) ([P, X]^op) ([ObjCat, X]^op) DS RD
    (fun V H => pointwise_coend_wedge D (extract_res_coend V H)) _ _).
  - intros V H; exact (end_wedge_iso _ _ (Res_preserves_pointwise_coend D (extract_res_coend V H)) H).
  - intros V H; exact (Res_reflects_coend D (extract_res_coend (@FWedge (C^op) _ _ DS RD V) H) V H).
Defined.
End DecidableRestriction.
