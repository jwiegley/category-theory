Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Theory.Adjunction.
Require Import Category.Theory.Kan.Extension.
Require Import Category.Construction.Fractions.Adjunction.
Require Import Category.Construction.Opposite.
Require Import Category.Functor.Opposite.
Require Import Category.Functor.Hom.
Require Import Category.Instance.Fun.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Complete.
Require Import Category.Instance.Sets.Cocomplete.
Require Import Category.Instance.One.
Require Import Category.Instance.Two.
Require Import Category.Structure.Complete.
Require Import Category.Theory.Kan.Assembly.
Require Import Category.Structure.Limit.Kan.Existence.
Require Import Category.Instance.Sets.Kan.

(* The objects of B need not be small. In particular the universes of
   the functor categories must not force b back down to s. *)
Section LargeTarget.
Universes a h s b c.
Constraint a < h.
Constraint h < s.
Constraint s < b.
Constraint s < c.
Context {A : Category@{a h h}} {B : Category@{b h h}}
        {C : Category@{c h h}} (F : A ⟶ B).
Definition large_ran (K : @Complete@{s s h c} C) :
  PointwiseRightKan F (complete_right_kan F K) := complete_right_kan_pointwise F K.
Definition large_lan (K : @Cocomplete@{s s h c} C) :
  PointwiseLeftKan F (cocomplete_left_kan F K) := cocomplete_left_kan_pointwise F K.
End LargeTarget.

(* Restrict along the walking arrow's unique map to the terminal category.
   The two adjoints compute colimits and limits, respectively. *)
Local Abbreviation E := (Erase _2).
Local Abbreviation I := (@Induced _ _ E Sets).
Local Abbreviation L := (@Lan _ _ _ _ (sets_left_kan E)).
Local Abbreviation R := (@Ran _ _ _ _ (sets_right_kan E)).
Definition walking_left : L ⊣ I := @triple_left _ _ _ _ _ (sets_adjoint_triple E).
Definition walking_right : I ⊣ R := @triple_right _ _ _ _ _ (sets_adjoint_triple E).
Definition walking_colimit := cocomplete_left_kan_pointwise E Sets_Cocomplete _2_as_Set ttt.
Definition walking_limit := complete_right_kan_pointwise E Sets_Complete _2_as_Set ttt.

(* Test both the variance of the isomorphism and its naturality on
   the nonidentity arrow, not just its components at objects. *)
Definition walking_yoneda :
  @Lan _ _ _ _ (sets_left_kan (E^op)) ◯ Curried_CoHom _2
    ≅[[_2, [_1^op, Sets]]] Curried_CoHom _1 ◯ E := sets_lan_yoneda E.
Definition walking_square := @naturality _ _ _ _ (to walking_yoneda) TwoX TwoY TwoXY.
