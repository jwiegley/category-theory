Require Import Category.Lib.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Powerset.
Require Import Category.Instance.Sets.Powerset.Universal.
Require Import Category.Instance.Powerset.
Require Import Category.Instance.Powerset.BooleanAlgebra.
Require Import Category.Instance.SimplicialComplex.FiniteSubsets.
Require Import Category.Instance.SimplicialComplex.

Section ImageConstruction.
Context (K : PreSimplicialComplex) (W : SetoidObject).
Local Abbreviation V := (sc_vertices K).
Context (f : SetoidMorphism V W).
Local Abbreviation SubV := (carrier (Powerset_Prop_obj V)).
Local Abbreviation SubW := (carrier (Powerset_Prop_obj W)).

Definition sc_image_faces (T : SubW) : Prop :=
  ex (fun S : SubV => sc_face K S /\ forall y : W, Powerset_Prop_image f S y <-> T y).

Lemma sc_image_faces_respects : Proper (equiv ==> iff) sc_image_faces.
Proof.
  intros T T' e; split; intros [S [h eqS]]; exists S; split; [exact h| |exact h|].
  - intro y; split; intro hy; [apply (proj1 (e y)), (proj1 (eqS y)) | apply (proj2 (eqS y)), (proj2 (e y))]; exact hy.
  - intro y; split; intro hy; [apply (proj2 (e y)), (proj1 (eqS y)) | apply (proj2 (eqS y)), (proj1 (e y))]; exact hy.
Qed.

Lemma sc_image_faces_inhabited T : sc_image_faces T -> subset_inhabited T.
Proof.
  intros [S [h e]]. apply (proj1 (subset_inhabited_respects _ _ e)).
  apply subset_inhabited_image, (sc_face_inhabited K S h).
Qed.

Lemma sc_image_faces_finite T : sc_image_faces T -> subset_finitely_bounded T.
Proof.
  intros [S [h e]]. apply (proj1 (subset_finitely_bounded_respects _ _ e)).
  apply subset_finitely_bounded_image, (sc_face_finite K S h).
Qed.

Lemma sc_image_faces_down S T : sc_image_faces S -> subset_le T S ->
  subset_inhabited T -> sc_image_faces T.
Proof.
  intros [U [hU e]] sub [y hy].
  pose (U' := Powerset.subset_meet U (Powerset_Prop_preimage f T)).
  assert (inh : subset_inhabited U').
  { pose proof (proj2 (e y) (sub y hy)) as im.
    apply im; intros [x [hx exy]]. exists x.
    apply (proj2 (subset_meet_at U (Powerset_Prop_preimage f T) x)); split; [exact hx|].
    exact (proj2 (proper_morphism T (f x) y exy) hy). }
  exists U'; split.
  - apply (sc_face_down K U U' hU); [apply subset_meet_l|exact inh].
  - intro z; split.
    + intro im; apply im; intros [x [hx exz]].
      apply subset_meet_at in hx; destruct hx as [_ hx].
      exact (proj1 (proper_morphism T (f x) z exz) hx).
    + intro hz; assert (iz : Powerset_Prop_image f U z) by (apply (proj2 (e z)), sub; exact hz).
      apply iz; intros [x [hx exz]]; apply Powerset_squash_intro; exists x; split; [|exact exz].
      apply (proj2 (subset_meet_at U (Powerset_Prop_preimage f T) x)); split; [exact hx|].
      exact (proj2 (proper_morphism T (f x) z exz) hz).
Qed.
Definition sc_image : PreSimplicialComplex.
Proof using K W f.
  exact {| sc_vertices := W; sc_data :=
           {| fixed_face := sc_image_faces;
              fixed_face_respects := sc_image_faces_respects;
              fixed_face_inhabited := sc_image_faces_inhabited;
              fixed_face_finite := sc_image_faces_finite;
              fixed_face_down := sc_image_faces_down |} |}.
Defined.

Lemma sc_image_preserves_face (S : SubV) :
  sc_face K S -> sc_face sc_image (Powerset_Prop_image f S).
Proof using K W f. intro h; exists S; split; [exact h|intro y; reflexivity]. Qed.

Lemma sc_image_least (F : SubW -> Prop) (proper_F : Proper (equiv ==> iff) F)
  (preserves : ∀ S, sc_face K S -> F (Powerset_Prop_image f S)) :
  ∀ T, sc_face sc_image T -> F T.
Proof using K W f.
  intros T [S [h e]]; apply (proj1 (proper_F _ _ e)), preserves, h.
Qed.
End ImageConstruction.
