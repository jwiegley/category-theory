Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Diagram.
Require Import Category.Construction.Product.
Require Import Category.Construction.Opposite.
Require Import Category.Construction.Free.Quiver.Limit.
Require Import Category.Functor.Bifunctor.
Require Import Category.Structure.Cone.
Require Import Category.Structure.Limit.
Require Import Category.Structure.Limit.Preservation.
Require Import Category.Structure.Wedge.
Require Import Category.Structure.End.
Require Export Category.Construction.Subdivision.
Require Export Category.Construction.TwistedArrow.
Require Export Category.Structure.End.Presentation.

(** * Ends and limits (Mac Lane §IX.5, Propositions 1 and 3)

    Extend a wedge by sending an arrow to either path in its square.
    Restrict a cone to the object nodes. A factorization at these nodes
    determines one at every arrow node by coherence along the source
    incidence. *)
Section SubdivisionLimit.
Context {C B : Category} (S : C^op ∏ C ⟶ B).
Local Abbreviation D := (SubdivisionFunctor S).

Definition section_leg (W : Wedge S) (j : SubdivisionNode C) :
  Wedge_to_obj S W ~> section_object S j :=
  match j with
  | sub_point x => @wedge_map _ _ _ W x
  | @sub_arrow _ x y f => bimap[S] id f ∘ @wedge_map _ _ _ W x
  end.

Definition section_cone (W : Wedge S) : ACone (Wedge_to_obj S W) D.
Proof.
  apply (@ACone_of_AGraphCone _ _ (section_diagram S)).
  refine (@Build_AGraphCone _ _ (section_diagram S) _ (section_leg W) _).
  intros i j e; change (Incidence C i j) in e; destruct e.
  - reflexivity.
  - symmetry; exact (@ump_wedges _ _ _ W _ _ f).
Defined.

Lemma section_coherence (N : Cone D) {i j} (e : Incidence C i j) :
  section_edge S e ∘ cone_leg N i ≈ cone_leg N j.
Proof.
  exact (@gcone_coherence _ _ (section_diagram S) _
    (AGraphCone_of_ACone (@coneFrom _ _ _ N)) i j e).
Qed.

Definition subdivision_end_diagram : EndDiagram S D.
Proof.
  refine (@Build_EndDiagram C _ B S D (fun N x => cone_leg N (sub_point x)) _
    section_cone _ _).
  - intros N x y f; transitivity (cone_leg N (sub_arrow f)).
    + exact (section_coherence N (sub_source f)).
    + symmetry; exact (section_coherence N (sub_target f)).
  - intros W x; reflexivity.
  - intros N M u; split.
    + intros h j; change (SubdivisionNode C) in j; destruct j as [x|x y f].
      * exact (h x).
      * rewrite <- (section_coherence M (sub_source f)),
                <- (section_coherence N (sub_source f)), <- comp_assoc.
        apply compose_respects; [reflexivity|exact (h x)].
    + intros h x; exact (h (sub_point x)).
Defined.

Definition end_is_limit (E : End S) (L : Limit D) :
  Wedge_to_obj S (@end_wedge _ _ _ E) ≅[B] vertex_obj[@limit_cone _ _ _ L] :=
  end_limit_iso subdivision_end_diagram E L.
End SubdivisionLimit.

(** Forgetting the negative slot turns the wedge condition into cone
    coherence, up to the action of [T] on identity arrows. *)
Section Projection.
Context {C B : Category} (T : C ⟶ B).
Local Abbreviation S := (T ◯ @Snd (C^op) C).

Definition projection_cone (W : Wedge S) : ACone (Wedge_to_obj S W) T.
Proof.
  refine (@Build_ACone _ _ _ T (@wedge_map _ _ _ W) _).
  intros x y f; etransitivity; [exact (@ump_wedges _ _ _ W x y f)|].
  unfold bimap; simpl; rewrite fmap_id; apply id_left.
Defined.

Definition projection_end_diagram : EndDiagram S T.
Proof.
  refine (@Build_EndDiagram C C B S T (fun N x => cone_leg N x) _
    projection_cone _ _).
  - intros N x y f; etransitivity; [exact (cone_leg_coh N f)|].
    unfold bimap; simpl; rewrite fmap_id; symmetry; apply id_left.
  - intros W x; reflexivity.
  - intros N M u; split; exact (fun h => h).
Defined.

Definition limit_is_end (L : Limit T) (E : End S) :
  vertex_obj[@limit_cone _ _ _ L] ≅[B] Wedge_to_obj S (@end_wedge _ _ _ E) :=
  symmetry (end_limit_iso projection_end_diagram E L).
End Projection.

(** * The twisted-arrow diagram (Mac Lane §IX.6 Exercise 3)

    The object legs now sit at identity arrows. The other legs have
    the same formula as before, but coherence must be checked along
    every twisted square, not just the two incidence maps. *)
Section TwistedLimit.
Context {C B : Category} (S : C^op ∏ C ⟶ B).
Local Abbreviation K := (twisted_projection C).
Local Abbreviation D := (S ◯ K).

Definition twisted_leg (W : Wedge S) (a : TwistedArrow C) : Wedge_to_obj S W ~> D a.
Proof.
  destruct a as [[x y] f]; exact (bimap[S] id f ∘ @wedge_map _ _ _ W x).
Defined.

Definition twisted_cone (W : Wedge S) : ACone (Wedge_to_obj S W) D.
Proof.
  refine (@Build_ACone _ _ _ D (twisted_leg W) _).
  intros [[x y] f] [[z w] g] [[u v] e].
  change (v ∘ f ∘ u ≈ g) in e.
  change (bimap[S] (op u) v ∘ (bimap[S] id f ∘ @wedge_map _ _ _ W x) ≈
          bimap[S] id g ∘ @wedge_map _ _ _ W z).
  (* Combine the positive actions, then slide the negative action
     across the wedge before using the square equation. *)
  rewrite <- (bimap_id_right_left (F:=S) (op u) v), <- !comp_assoc.
  rewrite (comp_assoc (bimap[S] id v) _ _), <- bimap_comp_id_left.
  rewrite comp_assoc, bimap_id_right_left, <- bimap_id_left_right.
  rewrite <- comp_assoc, <- (@ump_wedges _ _ _ W z x u).
  rewrite comp_assoc, <- bimap_comp_id_left, e; reflexivity.
Defined.

Lemma twisted_cone_source (N : Cone D) {x y : C} (f : x ~> y) :
  bimap[S] id f ∘ cone_leg N (twisted_object id[x]) ≈ cone_leg N (twisted_object f).
Proof. exact (cone_leg_coh N (twisted_source f)). Qed.

Definition twisted_end_diagram : EndDiagram S D.
Proof.
  refine (@Build_EndDiagram C _ B S D (fun N x => cone_leg N (twisted_object id[x])) _
    twisted_cone _ _).
  - intros N x y f; transitivity (cone_leg N (twisted_object f)).
    + exact (twisted_cone_source N f).
    + symmetry; exact (cone_leg_coh N (twisted_target f)).
  - intros W x; change (bimap[S] id id ∘ @wedge_map _ _ _ W x ≈ @wedge_map _ _ _ W x).
    rewrite bimap_id_id; apply id_left.
  - intros N M u; split.
    + intros h [[x y] f].
      change (cone_leg M (twisted_object f) ∘ u ≈ cone_leg N (twisted_object f)).
      rewrite <- (twisted_cone_source M f), <- (twisted_cone_source N f), <- comp_assoc.
      apply compose_respects; [reflexivity|exact (h x)].
    + intros h x; exact (h (twisted_object id[x])).
Defined.

Definition end_is_twisted_limit (E : End S) (L : Limit D) :
  Wedge_to_obj S (@end_wedge _ _ _ E) ≅[B] vertex_obj[@limit_cone _ _ _ L] :=
  end_limit_iso twisted_end_diagram E L.
End TwistedLimit.
