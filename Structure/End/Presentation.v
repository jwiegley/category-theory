Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Construction.Product.
Require Import Category.Construction.Opposite.
Require Import Category.Functor.Bifunctor.
Require Import Category.Structure.Cone.
Require Import Category.Structure.Limit.
Require Import Category.Structure.Limit.Preservation.
Require Import Category.Structure.Limit.Unique.
Require Import Category.Structure.Wedge.
Require Import Category.Structure.End.

(** * Passing between ends and limits

    Each diagram below has distinguished legs giving a wedge. Extending
    a wedge recovers those legs, and testing a factorization on them is
    sufficient. This last property gives the other round trip and both
    universal properties, without equating cones or their proof fields. *)
Section PresentationData.
Context {C J B : Category} (S : C^op ∏ C ⟶ B) (D : J ⟶ B).

Record EndDiagram := {
  diagonal_leg : ∀ N : Cone D, ∀ x : C, vertex_obj[N] ~> S (x,x);
  diagonal_wedge : ∀ (N : Cone D) (x y : C) (f : x ~> y),
    bimap[S] id f ∘ diagonal_leg N x ≈ bimap[S] (op f) id ∘ diagonal_leg N y;
  extend_wedge : ∀ W : Wedge S, ACone (Wedge_to_obj S W) D;
  extend_diagonal : ∀ (W : Wedge S) (x : C),
    diagonal_leg (@Build_Cone _ _ D _ (extend_wedge W)) x ≈ @wedge_map _ _ _ W x;
  diagonal_detects : ∀ (N M : Cone D) (u : vertex_obj[N] ~> vertex_obj[M]),
    (∀ x, diagonal_leg M x ∘ u ≈ diagonal_leg N x) ↔
    (∀ j, cone_leg M j ∘ u ≈ cone_leg N j)
}.
End PresentationData.
Arguments diagonal_leg {_ _ _ _ _} _ _ _.
Arguments diagonal_wedge {_ _ _ _ _} _ _ _ _ _.
Arguments extend_wedge {_ _ _ _ _} _ _.
Arguments extend_diagonal {_ _ _ _ _} _ _ _.
Arguments diagonal_detects {_ _ _ _ _} _ _ _ _.

Section Correspondence.
Context {C J B : Category} {S : C^op ∏ C ⟶ B} {D : J ⟶ B} (P : EndDiagram S D).

Definition cone_to_wedge (N : Cone D) : Wedge S :=
  @Build_Wedge _ _ S vertex_obj[N] (diagonal_leg P N) (diagonal_wedge P N).

Definition wedge_to_cone (W : Wedge S) : Cone D :=
  @Build_Cone _ _ D _ (extend_wedge P W).

Lemma wedge_roundtrip (W : Wedge S) (x : C) :
  @wedge_map _ _ _ (cone_to_wedge (wedge_to_cone W)) x ≈ @wedge_map _ _ _ W x.
Proof. exact (extend_diagonal P W x). Qed.

Lemma cone_roundtrip (N : Cone D) (j : J) :
  cone_leg (wedge_to_cone (cone_to_wedge N)) j ≈ cone_leg N j.
Proof.
  set (M := wedge_to_cone (cone_to_wedge N)).
  transitivity (cone_leg M j ∘ id); [symmetry; apply id_right|].
  apply (fst (diagonal_detects P N M id)); intro x.
  etransitivity; [apply id_right|]; exact (extend_diagonal P (cone_to_wedge N) x).
Qed.

Definition end_diagram_limit (E : End S) : Limit D.
Proof using Type P.
  set (W := @end_wedge _ _ _ E).
  refine (limitcone_limit (wedge_to_cone W) _).
  intro N; pose (m := @ump_ends _ _ _ E (cone_to_wedge N)).
  refine (Build_Unique _ _ _ (unique_obj m) _ _).
  - apply (fst (diagonal_detects P N (wedge_to_cone W) _)); intro x.
    unfold wedge_to_cone; rewrite extend_diagonal; exact (unique_property m x).
  - intros v h; apply (uniqueness m); intro x.
    pose proof (snd (diagonal_detects P N (wedge_to_cone W) v) h x) as e.
    unfold wedge_to_cone in e; rewrite extend_diagonal in e; exact e.
Defined.

Definition limit_diagram_end (L : Limit D) : End S.
Proof using Type P.
  set (M := @limit_cone _ _ _ L).
  refine (@Build_End _ _ S (cone_to_wedge M) _).
  intro W; pose (m := @ump_limits _ _ _ L (wedge_to_cone W)).
  refine (Build_Unique _ _ _ (unique_obj m) _ _).
  - intro x; transitivity (diagonal_leg P (wedge_to_cone W) x).
    + exact (snd (diagonal_detects P (wedge_to_cone W) M _) (unique_property m) x).
    + exact (extend_diagonal P W x).
  - intros v h; apply (uniqueness m).
    apply (fst (diagonal_detects P (wedge_to_cone W) M v)); intro x.
    transitivity (@wedge_map _ _ _ W x); [exact (h x)|symmetry; apply extend_diagonal].
Defined.

Definition end_limit_iso (E : End S) (L : Limit D) :
  Wedge_to_obj S (@end_wedge _ _ _ E) ≅[B] vertex_obj[@limit_cone _ _ _ L] :=
  limit_unique_iso (limit_is_alimit (end_diagram_limit E)) (limit_is_alimit L).

Lemma end_limit_iso_legs (E : End S) (L : Limit D) (j : J) :
  cone_leg (@limit_cone _ _ _ L) j ∘ to (end_limit_iso E L) ≈
  cone_leg (wedge_to_cone (@end_wedge _ _ _ E)) j.
Proof.
  exact (limit_unique_to_legs (limit_is_alimit (end_diagram_limit E)) (limit_is_alimit L) j).
Qed.
End Correspondence.
