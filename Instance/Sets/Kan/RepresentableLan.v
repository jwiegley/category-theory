Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Theory.Kan.Extension.
Require Import Category.Theory.Kan.Assembly.
Require Import Category.Construction.Opposite.
Require Import Category.Functor.Opposite.
Require Import Category.Functor.Hom.
Require Import Category.Functor.Hom.Yoneda.
Require Import Category.Functor.Diagonal.
Require Import Category.Instance.Fun.
Require Import Category.Instance.One.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Kan.

(** * The left Kan extension of a covariant representable

    Mac Lane X.3 Ex 2: apply the presheaf comparison to opposite
    categories. The local universal arrow and the natural global
    comparison both use [Yoneda_Lemma] through [Instance/Sets/Kan.v].
    As there, object levels equal the shared hom level. *)
Section Representable.
Universes u v.
Constraint u < v.
Context {A B : Category@{u u u}} (F : A ⟶ B).
Local Abbreviation S := Sets@{u v}.
Local Abbreviation HA := (Curried_Hom A : A^op ⟶ [A,S]).
Local Abbreviation HB := (Curried_Hom B : B^op ⟶ [B,S]).

Definition covariant_representable_lan (a : A) : @LocalLeftKan A B F S (HA a) :=
  local_lan_of_arrow F (yoneda_restriction_universal (F^op) a).

Lemma covariant_representable_lan_unit_id (a : A) :
  transform[@lan_transform _ _ F S (HA a) (covariant_representable_lan a)] a
    (id : a ~{A}~> a) ≈ (id : F a ~{B}~> F a).
Proof. exact (@fmap_id A B F a). Qed.

Definition lan_covariant_representables (L : @LeftKan A B F S) :
  @Lan _ _ _ _ L ◯ HA ≅[[ A^op, [B,S] ]] HB ◯ F^op :=
  lan_yoneda (F^op) L.
End Representable.

(** * The terminal-domain example (Riehl Example 6.1.4)

    The representable at the only object of 1 is the singleton diagram.
    Its image under the local left Kan extension is Hom(c,-). Evaluation
    at id_c and the Yoneda inverse exhibit the triangle fillers. *)
Section Point.
Universes u v.
Constraint u < v.
Context {B : Category@{u u u}} (c : B).
Local Abbreviation S := Sets@{u v}.
Local Abbreviation K := (@Diagonal B _1 c).
Local Abbreviation OneHom := (@Curried_Hom _1 ttt : _1 ⟶ S).
Local Abbreviation H := (@Curried_Hom B c : B ⟶ S).

Definition point_representable_lan : @LocalLeftKan _1 B K S OneHom :=
  covariant_representable_lan K ttt.

Definition point_kan_triangles (P : B ⟶ S) :
  {| carrier := OneHom ⟹ P ◯ K; is_setoid := @Transform_Setoid _1 S OneHom (P ◯ K) |}
    ≅[S] P c := Covariant_Yoneda_Lemma _1 (P ◯ K) ttt.

Definition point_kan_fillers (P : B ⟶ S) :
  {| carrier := H ⟹ P; is_setoid := @Transform_Setoid B S H P |} ≅[S] P c :=
  Covariant_Yoneda_Lemma B P c.

Lemma point_kan_filler_pasting (P : B ⟶ S) (p : P c) :
  transform[from (point_kan_fillers P) p] c (id : c ~{B}~> c) ≈ p.
Proof. exact (iso_to_from (point_kan_fillers P) p). Qed.

Lemma point_lan_mediator_is_yoneda (P : B ⟶ S) (α : OneHom ⟹ P ◯ K) :
  unique_obj (@ump_lan _ _ K S OneHom point_representable_lan P α)
    ≈ from (point_kan_fillers P) (transform[α] ttt id).
Proof.
  pose (e := point_kan_fillers P).
  pose (f := unique_obj (@ump_lan _ _ K S OneHom point_representable_lan P α)).
  transitivity (from e (to e f)); [ symmetry; exact (iso_from_to e f) |].
  apply proper_morphism.
  symmetry.
  etransitivity; [ exact (unique_property (@ump_lan _ _ K S OneHom point_representable_lan P α) ttt id) |].
  exact (proper_morphism (transform[f] c) _ _ (covariant_representable_lan_unit_id K ttt)).
Qed.

Lemma point_lan_mediator_at_element (P : B ⟶ S) (p : P c) :
  unique_obj (@ump_lan _ _ K S OneHom point_representable_lan P
    (from (point_kan_triangles P) p)) ≈ from (point_kan_fillers P) p.
Proof.
  etransitivity; [ apply point_lan_mediator_is_yoneda |].
  apply proper_morphism; exact (iso_to_from (point_kan_triangles P) p).
Qed.
End Point.
