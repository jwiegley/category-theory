Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Adjunction.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Theory.Isomorphism.
Require Import Category.Construction.Comma.
Require Import Category.Construction.Comma.Limit.
Require Import Category.Construction.Elements.
Require Import Category.Functor.Diagonal.
Require Import Category.Instance.One.
Require Import Category.Instance.Sets.
Require Import Category.Structure.Initial.
Require Import Category.Structure.Cone.
Require Import Category.Structure.Limit.
Require Import Category.Structure.Limit.Preservation.
Require Import Category.Structure.Limit.Initial.
Require Import Category.Theory.Universal.Arrow.
Require Import Category.Theory.Universal.Element.
Require Import Category.Adjunction.Formal.
Require Import Category.Adjunction.Continuity.
Require Import Category.Functor.Hom.Limit.
Require Import Category.Functor.Representable.
Require Import Category.Instance.Fun.
Require Import Category.Adjunction.Representability.Sets.
Require Import Category.Functor.Hom.Continuous.
Require Import Category.Construction.Comma.Creation.

(** * Mac Lane §X.1 Exercises 2–4: formal representability criteria

    A universal arrow represents [HomAfter G x], which then preserves
    every existing limit by hom-continuity and transport. The composite
    need not be continuous for arbitrary [G]. For the converse, only the
    image of a chosen comma projection limit must be limiting. Evaluating
    its mediator at the singleton gives the arrow out of [x]; the shared
    comma lift and the identity-limit lemma supply its universal property.
    At [SetsOne] the composite is naturally isomorphic to [K], so the
    singleton case is the representability criterion for [K] itself. *)
Section OneObject.
Context {A X : Category} (G : A ⟶ X) (x : X).
Local Abbreviation J := (=(x) ↓ G)%category.
Local Abbreviation Q := (under_projection G x).
Local Abbreviation H := (HomAfter G x).
Context (L : Limit Q).
Context (P : IsLimitCone (FCone H (@limit_cone _ _ _ L))).

Definition arrow_leg (j : J) : SetsOne ~{Sets}~> (H ◯ Q) j := @global_element ((H ◯ Q) j) (`2 j).

Lemma arrow_coherence {i j : J} (f : i ~{J}~> j) :
  fmap[H ◯ Q] f ∘ arrow_leg i ≈ arrow_leg j.
Proof.
  intros []; exact (@base_coherence A X G x J Id[J] i j f).
Qed.

Definition arrow_cone : Cone (H ◯ Q) :=
  @Build_Cone J Sets (H ◯ Q) SetsOne
    (@Build_ACone J Sets SetsOne (H ◯ Q) arrow_leg (@arrow_coherence)).

Definition formal_point_arrow : x ~{X}~> G vertex_obj[L] := unique_obj (P arrow_cone) ttt.
Lemma formal_point_commutes (j : J) : fmap[G] (cone_leg L j) ∘ formal_point_arrow ≈ `2 j.
Proof. exact (unique_property (P arrow_cone) j ttt). Qed.

Local Abbreviation I := Id[J].
Local Abbreviation Lq := (projected_identity_limit G x L).

(* The image limit in Sets supplies only the test at the original object
   [x]. The shared comma lift needs exactly that factorization test. *)
Definition comma_point_test :
  ∃! u : x ~{X}~> G vertex_obj[Lq],
    ∀ j : J, fmap[G] (limit_leg (limit_is_alimit Lq) j) ∘ u ≈ `2 j.
Proof using Type L P.
  refine (Build_Unique _ _ _ formal_point_arrow formal_point_commutes _).
  intros v Hv.
  assert (E : unique_obj (P arrow_cone) ≈ @global_element (H vertex_obj[L]) v).
  { apply (uniqueness (P arrow_cone)); intros j []. exact (Hv j). }
  exact (E ttt).
Defined.

Definition projection_identity_limit : Limit I :=
  comma_limit_at_point I Lq comma_point_test.

Definition universal_from_one_limit : UniversalArrow x G :=
  {| arrow_initial := Initial_from_IsInitialObj
    (initial_of_identity_limit projection_identity_limit) |}.

Example universal_from_one_limit_obj :
  @arrow_obj X A x G universal_from_one_limit = vertex_obj[L] := eq_refl.

Example universal_from_one_limit_arrow :
  @arrow X A x G universal_from_one_limit ≈ formal_point_arrow.
Proof. reflexivity. Qed.

Lemma universal_from_one_limit_med (a : A) (g : x ~{X}~> G a) :
  unique_obj (@ump_universal_arrows _ _ x G universal_from_one_limit a g)
    ≈ cone_leg L ((ttt,a);g).
Proof.
  apply (uniqueness (@ump_universal_arrows _ _ x G universal_from_one_limit a g)).
  symmetry. exact (formal_point_commutes ((ttt,a);g)).
Qed.
End OneObject.

Section ArrowCriteria.
Context {A X : Category} (G : A ⟶ X) (x : X).

Definition homafter_of_universal_arrow (U : UniversalArrow x G) :
  Representable (HomAfter G x) :=
  Representable_of_UniversalElement (UniversalElement_of_AUniversalElement
    (AUniversalElement_of_hom G x (aua_of_ua U))).

Definition homafter_continuous_of_universal_arrow (U : UniversalArrow x G) :
  ContinuousFunctor (HomAfter G x) :=
  continuous_of_representable (homafter_of_universal_arrow U).

Definition universal_arrow_projection_limit (U : UniversalArrow x G) :
  Limit (under_projection G x) := initial_Limit (arrow_initial (UniversalArrow:=U)) (under_projection G x).

Definition universal_arrow_limit_iff : UniversalArrow x G ↔
  ContinuousFunctor (HomAfter G x) ∧ Limit (under_projection G x).
Proof.
  split.
  - intro U; exact (homafter_continuous_of_universal_arrow U, universal_arrow_projection_limit U).
  - intros [H L]. exact (universal_from_one_limit G x L
      (H _ _ L (limit_limitcone L))).
Defined.

Definition universal_arrow_one_limit_iff : UniversalArrow x G ↔
  (∃ L : Limit (under_projection G x), IsLimitCone (FCone (HomAfter G x) L)).
Proof.
  split.
  - intro U; pose (L := universal_arrow_projection_limit U).
    exact (L; homafter_continuous_of_universal_arrow U _ _ L (limit_limitcone L)).
  - intros [L P]; exact (universal_from_one_limit G x L P).
Defined.
End ArrowCriteria.

(** Exercise 4(a): the family of preserved projection limits is enough
    in the formal adjoint criterion as well. *)
Definition formal_left_one_limit_iff {A X : Category} (G : A ⟶ X) :
  (∃ F : X ⟶ A, F ⊣ G) ↔
  (∀ x : X, ∃ L : Limit (under_projection G x), IsLimitCone (FCone G L)).
Proof.
  split.
  - intros [F H] x. pose (L := under_limits_of_adjunction G H x).
    exact (L; right_adjoint_Continuous H _ _ L (limit_limitcone L)).
  - intro M.
    pose (U := fun x : X => universal_from_one_limit G x (`1 (M x))
      (fun N => hom_ContinuousFunctor x _ _ (FCone G (`1 (M x))) (`2 (M x)) (cone_assoc N))).
    exact (LeftAdjointFunctorFromUniversalArrows G U; AdjunctionFromUniversalArrows G U).
Defined.

Section RepresentabilityCriteria.
Context {C : Category} (K : C ⟶ Sets).

Definition singleton_arrow_iff_representable : Representable K ↔ UniversalArrow SetsOne K.
Proof.
  split.
  - intro R. exact (ua_of_aua (@AUniversalArrow_of_AUniversalElement C K _
      (AUniversalElement_of_UniversalElement (UniversalElement_of_Representable R)))).
  - intro U. exact (Representable_of_UniversalElement (UniversalElement_of_AUniversalElement
      (@AUniversalElement_of_AUniversalArrow C K _ (aua_of_ua U)))).
Defined.

Definition representability_limit_iff : Representable K ↔
  ContinuousFunctor K ∧ Limit (under_projection K SetsOne).
Proof.
  split.
  - intro R. destruct (fst (universal_arrow_limit_iff K SetsOne)
      (fst singleton_arrow_iff_representable R)) as [P L].
    exact (ContinuousFunctor_transport (iso_equiv (homafter_one_iso K)) P, L).
  - intros [P L]. apply (snd singleton_arrow_iff_representable).
    apply (snd (universal_arrow_limit_iff K SetsOne)).
    exact (ContinuousFunctor_transport (symmetry (iso_equiv (homafter_one_iso K))) P, L).
Defined.

Definition representability_one_limit_iff : Representable K ↔
  (∃ L : Limit (under_projection K SetsOne), IsLimitCone (FCone K L)).
Proof.
  split.
  - intro R. destruct (fst (universal_arrow_one_limit_iff K SetsOne)
      (fst singleton_arrow_iff_representable R)) as [L P].
    exact (L; transport_islimitcone (iso_equiv (homafter_one_iso K)) L P).
  - intros [L P]. apply (snd singleton_arrow_iff_representable).
    apply (snd (universal_arrow_one_limit_iff K SetsOne)).
    exact (L; transport_islimitcone (symmetry (iso_equiv (homafter_one_iso K))) L P).
Defined.
Example representability_one_limit_obj (L : Limit (under_projection K SetsOne))
  (P : IsLimitCone (FCone K L)) :
  @repr_obj C K (snd representability_one_limit_iff (L; P)) = vertex_obj[L] := eq_refl.
Lemma representability_one_limit_leg (L : Limit (under_projection K SetsOne))
  (P : IsLimitCone (FCone K L)) (c : C) (h : K c) :
  transform (from (@represented _ _ (snd representability_one_limit_iff (L; P)))) c h
    ≈ cone_leg L ((ttt,c); @global_element (K c) h).
Proof.
  exact (universal_from_one_limit_med K SetsOne L
    (transport_islimitcone (symmetry (iso_equiv (homafter_one_iso K))) L P)
    c (@global_element (K c) h)).
Qed.
End RepresentabilityCriteria.
