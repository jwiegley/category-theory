Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Theory.Adjunction.
Require Import Category.Theory.Isomorphism.
Require Import Category.Construction.Comma.
Require Import Category.Construction.Comma.Limit.
Require Import Category.Construction.Elements.
Require Import Category.Functor.Diagonal.
Require Import Category.Instance.One.
Require Import Category.Functor.Hom.Limit.
Require Import Category.Functor.Representable.
Require Import Category.Instance.Sets.
Require Import Category.Structure.Cone.
Require Import Category.Structure.Limit.
Require Import Category.Structure.Limit.Initial.
Require Import Category.Structure.Limit.Preservation.
Require Import Category.Theory.Universal.Arrow.
Require Import Category.Theory.Universal.Element.
Require Import Category.Adjunction.Compose.
Require Import Category.Adjunction.Continuity.
Require Import Category.Adjunction.Formal.
Require Import Category.Construction.Comma.Creation.
Require Import Category.Adjunction.Representability.Formal.

(* The shared lift preserves the ordinary call with inferred endpoints. *)
Section CommaCompatibility.
Context {A X J : Category} {G : A ⟶ X} {x : X}.
Context (K : J ⟶ (=(x) ↓ G)) (P : PreservesLimitCone (Gdiag K) G)
  (L : Limit (Gdiag K)).
Example comma_coherence_implicit_endpoints {i j : J} (f : i ~{J}~> j) :
  fmap[K] f ∘ comma_at_apex_leg K P L i ≈ comma_at_apex_leg K P L j :=
  comma_at_apex_coherence K P L f.
End CommaCompatibility.

Section Sizes.
Universes h a x.
Constraint h < a, a < x.
Context {A : Category@{a h h}} {X : Category@{x h h}} (G : A ⟶ X) (d : X).
Definition arrow_sizes := universal_arrow_limit_iff G d.
Definition one_limit_sizes := universal_arrow_one_limit_iff G d.
End Sizes.

(* Supply the required limits and preservation independently of both new
   tests for existence. For the arrow criterion G is identity on Sets but
   x is the two-element setoid, not the singleton. *)
Definition arrow_L := under_limits_of_adjunction Id[Sets] Adjunction_Id bool_set.
Definition arrow_P : IsLimitCone (FCone (HomAfter Id[Sets] bool_set) arrow_L) :=
  PreservesLimitCone_compose
    (right_adjoint_Continuous Adjunction_Id _ _)
    (hom_ContinuousFunctor bool_set _ _)
    arrow_L (limit_limitcone arrow_L).
Definition bool_arrow := snd (universal_arrow_one_limit_iff Id[Sets] bool_set) (arrow_L; arrow_P).

Example bool_arrow_apex : @arrow_obj _ _ bool_set Id[Sets] bool_arrow = bool_set := eq_refl.

Definition bool_const (b : bool) : bool_set ~{Sets}~> bool_set.
Proof. exists (fun _ => b); intros z w _; reflexivity. Defined.

Example bool_arrow_med (b : bool) :
  unique_obj (@ump_universal_arrows _ _ bool_set Id[Sets] bool_arrow bool_set (bool_const b))
    ≈ bool_const b.
Proof.
  transitivity (cone_leg arrow_L ((ttt,bool_set); bool_const b)).
  - exact (universal_from_one_limit_med Id[Sets] bool_set arrow_L arrow_P bool_set (bool_const b)).
  - intro z; reflexivity.
Qed.

Example bool_arrow_separates :
  unique_obj (@ump_universal_arrows _ _ bool_set Id[Sets] bool_arrow bool_set (bool_const true))
    ≈ unique_obj (@ump_universal_arrows _ _ bool_set Id[Sets] bool_arrow bool_set (bool_const false))
  → False.
Proof.
  intro H; pose proof (transitivity (symmetry (bool_arrow_med true))
    (transitivity H (bool_arrow_med false))) as E.
  discriminate (E true).
Qed.

Definition singleton_L := under_limits_of_adjunction Id[Sets] Adjunction_Id SetsOne.
Definition singleton_P : IsLimitCone (FCone Id[Sets] singleton_L) :=
  right_adjoint_Continuous Adjunction_Id _ _ singleton_L (limit_limitcone singleton_L).
Definition singleton_repr := snd (representability_one_limit_iff Id[Sets]) (singleton_L; singleton_P).
Example singleton_repr_apex : @repr_obj _ Id[Sets] singleton_repr = SetsOne := eq_refl.

Definition singleton_global_roundtrip := fst (representability_limit_iff Id[Sets]) singleton_repr.
Definition bool_arrow_global_roundtrip := fst (universal_arrow_limit_iff Id[Sets] bool_set) bool_arrow.

Example singleton_repr_leg (b : bool) :
  transform (from (@represented _ _ singleton_repr)) bool_set b
    ≈ @global_element bool_set b.
Proof.
  transitivity (cone_leg singleton_L ((ttt,bool_set); @global_element bool_set b)).
  - exact (representability_one_limit_leg Id[Sets] singleton_L singleton_P bool_set b).
  - intros []; reflexivity.
Qed.

Definition id_formal_one_limit_data :=
  fst (formal_left_one_limit_iff Id[Sets]) (Id[Sets]; Adjunction_Id).
Definition id_formal_one_limit_adj :=
  snd (formal_left_one_limit_iff Id[Sets]) id_formal_one_limit_data.
Example id_formal_one_limit_apex (x : Sets) : (`1 id_formal_one_limit_adj) x = x := eq_refl.
