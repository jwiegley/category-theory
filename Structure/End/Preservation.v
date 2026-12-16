Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Construction.Product.
Require Import Category.Construction.Opposite.
Require Import Category.Functor.Bifunctor.
Require Import Category.Functor.Opposite.
Require Import Category.Functor.Hom.
Require Import Category.Functor.Hom.Limit.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.End.
Require Import Category.Structure.Limit.Creation.
Require Import Category.Structure.Wedge.
Require Import Category.Structure.End.
Require Import Category.Structure.Coend.

(** * Preservation and creation of ends (Mac Lane §IX.5)

    Like [IsLimitCone], [IsEnd] tests the given legs, not merely the
    existence of a universal family with the same apex. *)
Definition IsEnd {C X : Category} {S : C^op ∏ C ⟶ X} (W : Wedge S) : Type :=
  ∀ V : Wedge S, ∃! u : Wedge_to_obj S V ~> Wedge_to_obj S W,
    ∀ c : C, @wedge_map _ _ S W c ∘ u ≈ @wedge_map _ _ S V c.

Section Image.
Context {C X Y : Category} (S : C^op ∏ C ⟶ X) (H : X ⟶ Y).

Definition FWedge (W : Wedge S) : Wedge (H ◯ S).
Proof.
  refine (@Build_Wedge C Y (H ◯ S) (H (Wedge_to_obj S W))
    (fun c => fmap[H] (@wedge_map _ _ S W c)) _).
  intros x y f; unfold bimap; simpl.
  rewrite <- !fmap_comp; apply fmap_respects; exact (@ump_wedges _ _ S W x y f).
Defined.

Definition PreservesEnd : Type := ∀ W : Wedge S, IsEnd W → IsEnd (FWedge W).

Definition preserved_end (P : PreservesEnd) (E : End S) : End (H ◯ S) :=
  @Build_End _ _ _ (FWedge (@end_wedge _ _ S E))
    (P _ (@ump_ends _ _ S E)).

(** The every-wedge formulation of §IX.5, stronger than lifting only
    universal wedges. As for [StrictLift], compare objects by equality
    and transport the legs before using [≈]. Uniqueness concerns the
    lifted apex and legs, not the proofs carried by the records. *)
Record WedgeLift (V : Wedge (H ◯ S)) := {
  lifted_wedge : Wedge S;
  lifted_apex : H (Wedge_to_obj S lifted_wedge) = Wedge_to_obj (H ◯ S) V;
  lifted_legs : ∀ c : C,
    hom_rew lifted_apex (fmap[H] (@wedge_map _ _ S lifted_wedge c)) ≈
    @wedge_map _ _ _ V c
}.

Record CreatesEnd := {
  create_wedge : ∀ V : Wedge (H ◯ S), WedgeLift V;
  created_is_end : ∀ V, IsEnd (lifted_wedge V (create_wedge V));
  created_unique : ∀ V (L : WedgeLift V),
    let W := lifted_wedge V (create_wedge V) in
    let U := lifted_wedge V L in
    { p : Wedge_to_obj S W = Wedge_to_obj S U
    & ∀ c : C, hom_rew p (@wedge_map _ _ S W c) ≈ @wedge_map _ _ S U c }
}.

End Image.

Section Dual.
Context {C X Y : Category} (S : C^op ∏ C ⟶ X) (H : X ⟶ Y).
Definition PreservesCoend : Type := @PreservesEnd (C^op) (X^op) (Y^op) (S^op) (H^op).
Definition CreatesCoend : Type := @CreatesEnd (C^op) (X^op) (Y^op) (S^op) (H^op).
End Dual.

(** * Comparison with a chosen end, including the leg equation *)
Section Comparison.
Context {C X : Category} {S : C^op ∏ C ⟶ X} (W : Wedge S) (HW : IsEnd W).

Lemma end_leg_ext {Z : X} (u v : Z ~> Wedge_to_obj S W)
  (h : ∀ c : C, @wedge_map _ _ S W c ∘ u ≈ @wedge_map _ _ S W c ∘ v) : u ≈ v.
Proof using Type HW.
  assert (d : ∀ (x y : C) (f : x ~> y),
    bimap[S] id f ∘ (@wedge_map _ _ S W x ∘ v) ≈
    bimap[S] (op f) id ∘ (@wedge_map _ _ S W y ∘ v)).
  { intros x y f; rewrite !comp_assoc, (@ump_wedges _ _ S W x y f); reflexivity. }
  pose (m := HW (@Build_Wedge _ _ S Z (fun c => @wedge_map _ _ S W c ∘ v) d)).
  transitivity (unique_obj m); [symmetry; exact (uniqueness m u h)|].
  exact (uniqueness m v (fun c => reflexivity _)).
Qed.
End Comparison.

Definition end_comparison {C X : Category} {S : C^op ∏ C ⟶ X}
  {W V : Wedge S} (HW : IsEnd W) (HV : IsEnd V) :
  Wedge_to_obj S W ≅[X] Wedge_to_obj S V.
Proof.
  refine {| to := unique_obj (HV W); from := unique_obj (HW V) |}.
  - apply (end_leg_ext V HV); intro c.
    rewrite comp_assoc, (unique_property (HV W) c), (unique_property (HW V) c), id_right.
    reflexivity.
  - apply (end_leg_ext W HW); intro c.
    rewrite comp_assoc, (unique_property (HW V) c), (unique_property (HV W) c), id_right.
    reflexivity.
Defined.

Section PreservedComparison.
Context {C X Y : Category} {S : C^op ∏ C ⟶ X} {H : X ⟶ Y}
  (P : PreservesEnd S H) (E : End S) (L : End (H ◯ S)).
Local Abbreviation W := (@end_wedge _ _ S E).
Local Abbreviation V := (@end_wedge _ _ _ L).

Definition preserved_end_iso : H (Wedge_to_obj S W) ≅[Y] Wedge_to_obj (H ◯ S) V.
Proof using Type P.
  exact (end_comparison (P W (@ump_ends _ _ S E)) (@ump_ends _ _ _ L)).
Defined.

Lemma preserved_end_iso_leg (c : C) :
  @wedge_map _ _ _ V c ∘ to preserved_end_iso ≈ fmap[H] (@wedge_map _ _ S W c).
Proof. exact (unique_property (@ump_ends _ _ _ L (FWedge S H W)) c). Qed.
End PreservedComparison.

(** * Hom-continuity (Mac Lane §IX.5, equations 4 and 5)

    Evaluate a wedge in Sets at one element. This gives a wedge in X
    with apex x. Equivalent elements give equivalent mediators since
    the end legs jointly detect equivalence. The contravariant case is the same
    construction in the opposite category. *)
Section HomEnd.
Context {C X : Category} (S : C^op ∏ C ⟶ X) (x : X).
Local Abbreviation K := (HomFrom x ◯ S).

Definition hom_fibre_wedge (V : Wedge K) (e : Wedge_to_obj K V) : Wedge S :=
  @Build_Wedge C X S x (fun c => @wedge_map _ _ K V c e)
    (fun a b f => @ump_wedges _ _ K V a b f e).

Definition hom_PreservesEnd : PreservesEnd S (HomFrom x).
Proof.
  intros W HW V.
  pose (m := fun e => HW (hom_fibre_wedge V e)).
  unshelve refine (Build_Unique _ _ _
    {| morphism := fun e => (unique_obj (m e) : x ~> Wedge_to_obj S W) |} _ _).
  - intros e d h; apply (end_leg_ext W HW); intro c.
    rewrite (unique_property (m e) c), (unique_property (m d) c).
    exact (proper_morphism (@wedge_map _ _ K V c) e d h).
  - intros c e; exact (unique_property (m e) c).
  - intros v h e; apply (uniqueness (m e)); intro c; exact (h c e).
Defined.

Definition hom_preserves_end (E : End S) :
  HomFrom x (Wedge_to_obj S (@end_wedge _ _ S E)) ≅[Sets] Sets_End_obj K :=
  preserved_end_iso hom_PreservesEnd E (Sets_End K).

Lemma hom_preserves_end_at (E : End S) (f : x ~> Wedge_to_obj S (@end_wedge _ _ S E)) (c : C) :
  end_projection K c (to (hom_preserves_end E) f) ≈ @wedge_map _ _ S (@end_wedge _ _ S E) c ∘ f.
Proof. exact (preserved_end_iso_leg hom_PreservesEnd E (Sets_End K) c f). Qed.
End HomEnd.

Section HomCoend.
Context {C X : Category} (S : C^op ∏ C ⟶ X) (x : X).
(* [S^op] has domain C × C^op. Take this end over C^op, so that
   the two slots have the variance required by [Sets_End_obj]. *)
Local Abbreviation K := (HomTo x ◯ S^op).
Definition hom_coend_to_end (E : Coend S) :
  HomTo x (coend_obj E) ≅[Sets] @Sets_End_obj (C^op) K :=
  @hom_preserves_end (C^op) (X^op) (S^op) x E.

Lemma hom_coend_to_end_at (E : Coend S) (f : coend_obj E ~> x) (c : C) :
  @end_projection (C^op) K c (to (hom_coend_to_end E) f) ≈ f ∘ @coend_inj _ _ S E c.
Proof. exact (@hom_preserves_end_at (C^op) (X^op) (S^op) x E f c). Qed.
End HomCoend.
