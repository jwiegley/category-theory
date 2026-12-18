Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Powerset.
Require Import Category.Instance.Powerset.
Require Import Category.Instance.Powerset.BooleanAlgebra.
Require Import Category.Instance.Pos.
Require Import Category.Instance.Pos.Monadicity.
Require Import Category.Instance.SimplicialComplex.FiniteSubsets.
Require Import Category.Instance.SimplicialComplex.
Require Import Category.Instance.SimplicialComplex.Closure.
Require Import Category.Instance.SimplicialComplex.Image.
Require Import Category.Instance.SimplicialComplex.Order.
Require Import Category.Instance.SimplicialComplex.Examples.

Section FixedFibre.
Local Abbreviation V := (Powerset_Prop_fin_object 2).
Local Abbreviation Full := (@subset_top V).
Local Abbreviation Single := (@Powerset_Prop_singleton_map V Fin.F1).

Example empty_meet_has_full_face : fixed_face V (complex_top V) Full.
Proof.
  apply (proj2 (sc_simplex_faces 2 Full)); exists Fin.F1; apply subset_top_at; exact I.
Qed.

Example empty_join_has_vertex : fixed_face V (complex_bottom V) Single.
Proof. exact (complex_singleton V (complex_bottom V) Fin.F1). Qed.

Example empty_join_lacks_edge : fixed_face V (complex_bottom V) Full -> False.
Proof.
  intros [ [i _] | [v eqS] ]; [destruct i|].
  assert (h0 : Full Fin.F1) by (apply subset_top_at; exact I).
  assert (h1 : Full (Fin.FS Fin.F1)) by (apply subset_top_at; exact I).
  pose proof (proj1 (eqS _) h0) as e0.
  pose proof (proj1 (eqS _) h1) as e1.
  change (Powerset_squash (@eq (Fin.t 2) v Fin.F1)) in e0.
  change (Powerset_squash (@eq (Fin.t 2) v (Fin.FS Fin.F1))) in e1.
  apply e0; intro p; apply e1; intro q; congruence.
Qed.

Example top_bottom_join_has_edge :
  fixed_face V (complex_join V (complex_top V) (complex_bottom V)) Full.
Proof. left; exists true; exact empty_meet_has_full_face. Qed.

Example top_bottom_meet_lacks_edge :
  fixed_face V (complex_meet V (complex_top V) (complex_bottom V)) Full -> False.
Proof. intros [_ [_ h]]; exact (empty_join_lacks_edge (h false)). Qed.

Local Abbreviation Edge := (sc_simplex 2).
Local Abbreviation Point := (sc_simplex 1).

(* Give the same vertex map a separately proved face-preservation field. *)
Local Lemma alternate_collapse_faces S :
  sc_face Edge S -> sc_face Point (Powerset_Prop_image (sc_map sc_simplex_collapse) S).
Proof.
  intro h; apply (proj2 (sc_simplex_faces 1 _)), subset_inhabited_image.
  exact (sc_face_inhabited Edge S h).
Qed.
Local Definition alternate_collapse : Edge ~{SCpx}~> Point :=
  @Build_SimplicialMap Edge Point (sc_map sc_simplex_collapse) alternate_collapse_faces.

Example scpx_maps_ignore_face_proofs :
  (sc_simplex_collapse : Edge ~{SCpx}~> Point) ≈[SCpx] alternate_collapse.
Proof. intro x; reflexivity. Qed.

Local Definition edge_constant : Edge ~{SCpx}~> Edge.
Proof.
  unshelve refine (@Build_SimplicialMap Edge Edge
    (@Build_SetoidMorphism V (is_setoid V) V (is_setoid V) (fun _ => Fin.F1) _) _).
  - intros x y e; reflexivity.
  - intro S; intro h; apply (proj2 (sc_simplex_faces 2 _)), subset_inhabited_image.
    exact (sc_face_inhabited Edge S h).
Defined.

Example scpx_maps_distinguish_vertex_actions : (@id SCpx Edge ≈[SCpx] edge_constant) -> False.
Proof. intro e; specialize (e (Fin.FS Fin.F1)); discriminate e. Qed.

Example scpx_composition_preserves_collapse :
  (@id SCpx Point ∘[SCpx] sc_simplex_collapse) ≈[SCpx] alternate_collapse.
Proof. intro x; reflexivity. Qed.
End FixedFibre.

(** The very same pair of vertices is a face in the Boolean chain,
    but not in the discrete Boolean poset. *)
Example chain_has_edge : sc_face (fobj[SCpx_OrderComplex] BoolChainPos) (@subset_top (pos_setoid BoolChainPos)).
Proof.
  repeat split.
  - exists false; apply subset_top_at; exact I.
  - exists (false :: true :: nil)%list; intros [] _;
      [exists true | exists false]; split; [now right; left|constructor; reflexivity|now left|constructor; reflexivity].
  - intros [] [] _ _; try (left; apply pos_refl).
    + right; intro e; exact eq_refl.
    + left; intro e; exact eq_refl.
Qed.

Example discrete_lacks_edge : sc_face (fobj[SCpx_OrderComplex] BoolDiscPos) (@subset_top (pos_setoid BoolDiscPos)) -> False.
Proof.
  intros [_ [_ c]].
  assert (h : ∀ b : pos_setoid BoolDiscPos, @subset_top (pos_setoid BoolDiscPos) b)
    by (intro b; apply subset_top_at; exact I).
  destruct (c false true (h false) (h true)); discriminate.
Qed.

Example order_complex_map_on_vertices {P Q : Pos} (f : P ~{Pos}~> Q) :
  fmap[SCpx_Forget] (fmap[SCpx_OrderComplex] f) ≈ fmap[Pos_Forget] f.
Proof. intro x; reflexivity. Qed.
