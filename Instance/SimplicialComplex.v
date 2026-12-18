Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Powerset.
Require Import Category.Instance.Powerset.
Require Import Category.Instance.SimplicialComplex.FiniteSubsets.

(** * Abstract simplicial complexes

    The faces of a pre-complex are nonempty finite subsets, downward
    closed among nonempty subsets. A complex also contains every singleton.
    This is the presentation in Mathlib's
    [AlgebraicTopology/SimplicialComplex/Basic.lean], using setoids instead
    of finite sets with decidable equality. [FacesOn] carries the
    respectful predicate on a fixed vertex setoid; the pre-complex bundles
    it with that setoid. [FiniteSubsets] explains the finite bound and
    proves agreement with exact, duplicate-free enumeration when membership
    and setoid equality are decidable. The [Powerset_Prop_obj] carrier
    requires its vertex universe strictly above Set.

    Simplicial maps may collapse vertices. Compare their underlying maps
    up to setoid equality, not proof fields. The fixed-vertex inclusion
    orders are separate from the category of all complexes and maps.
    No choice, decidability or ordering of vertices is needed for [SCpx]. *)
Record FacesOn (V : SetoidObject) := {
  fixed_face : carrier (Powerset_Prop_obj V) -> Prop;
  fixed_face_respects : Proper (equiv ==> iff) fixed_face;
  fixed_face_inhabited : ∀ S, fixed_face S -> subset_inhabited S;
  fixed_face_finite : ∀ S, fixed_face S -> subset_finitely_bounded S;
  fixed_face_down : ∀ S T, fixed_face S -> subset_le T S -> subset_inhabited T -> fixed_face T
}.
#[export] Existing Instance fixed_face_respects.

Record PreSimplicialComplex := {
  sc_vertices :> SetoidObject;
  sc_data : FacesOn sc_vertices
}.
Definition sc_face (K : PreSimplicialComplex) := fixed_face (sc_vertices K) (sc_data K).
Definition sc_face_respects (K : PreSimplicialComplex) := fixed_face_respects (sc_vertices K) (sc_data K).
#[export] Existing Instance sc_face_respects.
Definition sc_face_inhabited (K : PreSimplicialComplex) := fixed_face_inhabited (sc_vertices K) (sc_data K).
Definition sc_face_finite (K : PreSimplicialComplex) := fixed_face_finite (sc_vertices K) (sc_data K).
Definition sc_face_down (K : PreSimplicialComplex) := fixed_face_down (sc_vertices K) (sc_data K).

Record SimplicialComplex := {
  sc_pre :> PreSimplicialComplex;
  sc_singleton : ∀ v : sc_vertices sc_pre, sc_face sc_pre (Powerset_Prop_singleton_map v)
}.

Record SimplicialMap (K L : SimplicialComplex) := {
  sc_map :> SetoidMorphism (sc_vertices K) (sc_vertices L);
  sc_map_faces : ∀ S, sc_face K S -> sc_face L (Powerset_Prop_image sc_map S)
}.
Arguments sc_map {K L} _.
Arguments sc_map_faces {K L} _ _ _.

#[local] Obligation Tactic := idtac.
#[export] Program Instance SimplicialMap_Setoid {K L : SimplicialComplex} : Setoid (SimplicialMap K L) := {|
  equiv := fun f g => ∀ x, sc_map f x ≈ sc_map g x
|}.
Next Obligation.
  intros K L; constructor.
  - intros f x; reflexivity.
  - intros f g e x; symmetry; apply e.
  - intros f g h e e' x; transitivity (sc_map g x); [apply e|apply e'].
Qed.

Program Definition simplicial_id {K : SimplicialComplex} : SimplicialMap K K := {|
  sc_map := setoid_morphism_id
|}.
Next Obligation.
  intros K S h; apply (proj2 (sc_face_respects K _ _ (Powerset_Prop_map_id S))); exact h.
Qed.

Program Definition simplicial_compose {K L M : SimplicialComplex}
  (g : SimplicialMap L M) (f : SimplicialMap K L) : SimplicialMap K M := {|
  sc_map := setoid_morphism_compose (sc_map g) (sc_map f)
|}.
Next Obligation.
  intros K L M g f S h.
  apply (proj2 (sc_face_respects M _ _ (Powerset_Prop_map_comp (sc_map g) (sc_map f) S))).
  exact (sc_map_faces g _ (sc_map_faces f _ h)).
Qed.

Program Instance simplicial_compose_respects {K L M : SimplicialComplex} :
  Proper (equiv ==> equiv ==> equiv) (@simplicial_compose K L M).
Next Obligation.
  intros K L M g g' Hg f f' Hf x; simpl.
  transitivity (sc_map g (sc_map f' x)); [apply proper_morphism, Hf|apply Hg].
Qed.

Program Definition SCpx : Category := {|
  obj := SimplicialComplex;
  hom := SimplicialMap;
  homset := @SimplicialMap_Setoid;
  id := @simplicial_id;
  compose := @simplicial_compose;
  compose_respects := @simplicial_compose_respects
|}.
Next Obligation. intros x y f a; simpl; reflexivity. Qed.
Next Obligation. intros x y f a; simpl; reflexivity. Qed.
Next Obligation. intros x y z w f g h a; simpl; reflexivity. Qed.
Next Obligation. intros x y z w f g h a; simpl; reflexivity. Qed.

Program Definition SCpx_Forget : SCpx ⟶ Sets := {|
  fobj := fun K => sc_vertices K;
  fmap := fun _ _ f => sc_map f
|}.
Next Obligation. intros K L f g e x; exact (e x). Qed.
Next Obligation. intros K x; reflexivity. Qed.
Next Obligation. intros K L M f g x; reflexivity. Qed.

Definition SCpx_Forget_Faithful : Faithful SCpx_Forget.
Proof. constructor; intros K L f g e x; exact (e x). Defined.
