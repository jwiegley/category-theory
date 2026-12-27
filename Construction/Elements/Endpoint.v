Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Shapes.
Require Import Category.Construction.Quotient.
Require Import Category.Construction.Comma.Diagram.
Require Import Category.Construction.Opposite.
Require Import Category.Functor.Opposite.
Require Import Category.Construction.Elements.DiscreteFibration.
Require Import Category.Instance.One.
Require Import Category.Instance.Two.
Require Import Category.Instance.StrictCat.

Generalizable All Variables.

(** * The endpoint lifting diagrams (Riehl, Definition 2.4.13; #809)

    The square and both triangles commute strictly. We keep the base
    triangle's object paths: on the fixed endpoint they must agree, after
    transport, with the square's path. Uniqueness is relative to that
    endpoint. Diagonals are compared by a vertical commuting square in E,
    identity at the fixed endpoint after transport, unique componentwise
    even among vertical arrows. This is the setoid version, not literal
    equality of the free endpoint as in the ordinary set-based definition.
    Neither Orthogonal in Cat (which forgets the specified paths) nor in
    StrictCat (which would require equal representatives) expresses it. *)

Definition endpoint (i : _2) : _1 ⟶ _2 := Point i.

(* Evaluate functors from the point on ttt, functors from the interval on
   their two objects and generating arrow (Theory/Shapes.v). This avoids
   imposing the Set-sized homs of _2 on E and D via Compose. Use the same
   Set-sized homs for _1 as in Point, not E's hom level. The shared t
   ensures u and the endpoint have the very same source universe. *)
Section Diagrams.
Context {E D : Category} (P : E ⟶ D) (i : _2).
Context {u : _1@{_ Set Set} ⟶ E} {v : _2 ⟶ D}
        (s : let t := ttt in P (u t) = v (endpoint i t)).

Record EndpointDiagonal := {
  diagonal : _2 ⟶ E;
  diagonal_base : ∀ j, P (diagonal j) = v j;
  diagonal_over : hom_cast (diagonal_base TwoX) (diagonal_base TwoY)
                    (fmap[P] (arrow_of diagonal)) ≈ arrow_of v;
  diagonal_fixed : ((diagonal i; diagonal_base i) : ObjectFibre P (v i)) =
                   (u ttt; s)
}.

Definition diagonal_fibre (d : EndpointDiagonal) (j : _2) : ObjectFibre P (v j) :=
  (diagonal d j; diagonal_base d j).

Definition diagonal_top (d : EndpointDiagonal) :
    (let t := ttt in diagonal d (endpoint i t) = u t) :=
  f_equal (@projT1 _ _) (diagonal_fixed d).

Definition diagonal_arrow (d : EndpointDiagonal) :
    FibreArrow P (diagonal_fibre d TwoX) (diagonal_fibre d TwoY) (arrow_of v) :=
  (arrow_of (diagonal d); diagonal_over d).

Record DiagonalComparison (d e : EndpointDiagonal) := {
  diagonal_vertical : ∀ j, FibreArrow P (diagonal_fibre d j) (diagonal_fibre e j) id;
  diagonal_commutes : `1 (diagonal_vertical TwoY) ∘ arrow_of (diagonal d) ≈
                     arrow_of (diagonal e) ∘ `1 (diagonal_vertical TwoX);
  diagonal_identity : `1 (diagonal_vertical i) ≈
    id_cast (f_equal (@projT1 _ _) (eq_trans (diagonal_fixed d) (eq_sym (diagonal_fixed e))));
  diagonal_unique : ∀ j (k : FibreArrow P (diagonal_fibre d j) (diagonal_fibre e j) id),
    `1 (diagonal_vertical j) ≈ `1 k
}.

End Diagrams.

Arguments diagonal {E D P i u v s} _.
Arguments diagonal_fibre {E D P i u v s} _ j.
Arguments diagonal_fixed {E D P i u v s} _.
Arguments diagonal_arrow {E D P i u v s} _.
Arguments DiagonalComparison {E D P i u v s} d e.
Arguments diagonal_vertical {E D P i u v s d e} _ j.
Arguments diagonal_commutes {E D P i u v s d e} _.
Arguments diagonal_unique {E D P i u v s d e} _ j k.

Definition EndpointFillers {E D : Category} (P : E ⟶ D) (i : _2) :=
  ∀ (u : _1@{_ Set Set} ⟶ E) (v : _2 ⟶ D) (s : let t := ttt in P (u t) = v (endpoint i t)),
    EndpointDiagonal P i s ∧ (∀ d e : EndpointDiagonal P i s, DiagonalComparison d e).

Section Walking.
Context {E D : Category} {P : E ⟶ D} {u : _1@{_ Set Set} ⟶ E} {v : _2 ⟶ D}.

Definition source_diagonal {s : P (u ttt) = v TwoX} {y : ObjectFibre P (v TwoY)}
    (g : FibreArrow P (u ttt; s) y (arrow_of v)) :
    EndpointDiagonal P TwoX (u:=u) (v:=v) s.
Proof.
  unshelve refine {| diagonal := Walk (`1 g) |}.
  - intros []; [exact s | exact (`2 y)].
  - exact (`2 g).
  - reflexivity.
Defined.

Definition target_diagonal {s : P (u ttt) = v TwoY} {x : ObjectFibre P (v TwoX)}
    (g : FibreArrow P x (u ttt; s) (arrow_of v)) :
    EndpointDiagonal P TwoY (u:=u) (v:=v) s.
Proof.
  unshelve refine {| diagonal := Walk (`1 g) |}.
  - intros []; [exact (`2 x) | exact s].
  - exact (`2 g).
  - reflexivity.
Defined.

Definition vertical_path {a : D} {x y : ObjectFibre P a} (p : x = y) :
    FibreArrow P x y id.
Proof. exists (id_cast (f_equal (@projT1 _ _) p)); destruct p; apply fibre_image_id. Defined.

Definition fixed_vertical {i : _2} {s : P (u ttt) = v i}
    (d e : EndpointDiagonal P i (u:=u) (v:=v) s) :
    FibreArrow P (diagonal_fibre d i) (diagonal_fibre e i) id :=
  vertical_path (eq_trans (diagonal_fixed d) (eq_sym (diagonal_fixed e))).

Definition compare_diagonals (H : Faithful P) {i : _2} {s : P (u ttt) = v i}
    (d e : EndpointDiagonal P i (u:=u) (v:=v) s)
    (w : ∀ j, FibreArrow P (diagonal_fibre d j) (diagonal_fibre e j) id) :
    DiagonalComparison d e.
Proof.
  refine {| diagonal_vertical := w |}.
  - exact (faithful_lifts P H
      (fibre_comp P (w TwoY) (diagonal_arrow d) (id_left _))
      (fibre_comp P (diagonal_arrow e) (w TwoX) (id_right _))).
  - exact (faithful_lifts P H (w i) (fixed_vertical d e)).
  - intros; apply faithful_lifts; exact H.
Defined.

End Walking.

Definition source_fillers {E D : Category} {P : E ⟶ D}
    (H : IsDiscreteOpfibration P) : EndpointFillers P TwoX.
Proof.
  intros u v s; split.
  - destruct (discrete_lift H (u ttt; s) (arrow_of v)) as [y g].
    exact (source_diagonal g).
  - intros d e. apply (compare_diagonals (discrete_opfibration_faithful P H)).
    intros [].
    + exact (fixed_vertical d e).
    + exact (lift_vertical (discrete_unique H (diagonal_arrow d)
        (fibre_comp P (diagonal_arrow e) (fixed_vertical d e) (id_right _)))).
Defined.

Theorem discrete_opfibration_iff_source_fillers {E D : Category} (P : E ⟶ D) :
    IsDiscreteOpfibration P ↔ EndpointFillers P TwoX.
Proof.
  split; [apply source_fillers | intro L]. constructor.
  - intros a b [x p] f. destruct (L (Point x) (Walk f) p) as [d _].
    exists (diagonal_fibre d TwoY).
    pose proof (diagonal_arrow d) as g. unfold diagonal_fibre in g at 1.
    rewrite (diagonal_fixed d) in g. exact g.
  - intros a b [x p] [y q] [z r] f g h.
    pose (c := snd (L (Point x) (Walk f) p)
      (source_diagonal (v:=Walk f) (u:=Point x) (y:=(y; q)) g)
      (source_diagonal (v:=Walk f) (u:=Point x) (y:=(z; r)) h)).
    refine {| lift_vertical := diagonal_vertical c TwoY |}.
    + etransitivity; [exact (diagonal_commutes c) |].
      rewrite (diagonal_unique c TwoX (fibre_identity P (x; p))).
      apply id_right.
    + exact (diagonal_unique c TwoY).
Defined.

(* Reversing an arrow also reverses the two transports. *)
Definition opposite_fibre_arrow {E D : Category} (P : E ⟶ D)
    {a b : D} {x : ObjectFibre P a} {y : ObjectFibre P b} {f : a ~> b}
    (g : FibreArrow P x y f) : FibreArrow (P^op) y x (op f).
Proof.
  exists (`1 g). destruct x as [x p], y as [y q]. destruct p, q. exact (`2 g).
Defined.

Definition target_fillers {E D : Category} {P : E ⟶ D}
    (H : IsDiscreteFibration P) : EndpointFillers P TwoY.
Proof.
  intros u v s; split.
  - destruct (discrete_lift H (u ttt; s) (op (arrow_of v))) as [x g].
    exact (target_diagonal (opposite_fibre_arrow (P^op) g)).
  - intros d e. apply (compare_diagonals
      (Faithful_of_op (F:=P) (discrete_opfibration_faithful _ H))).
    intros [].
    + pose (g := fibre_comp P (fixed_vertical d e) (diagonal_arrow d) (id_left _)).
      exact (opposite_fibre_arrow (P^op) (lift_vertical (discrete_unique H
        (opposite_fibre_arrow P (diagonal_arrow e)) (opposite_fibre_arrow P g)))).
    + exact (fixed_vertical d e).
Defined.

Theorem discrete_fibration_iff_target_fillers {E D : Category} (P : E ⟶ D) :
    IsDiscreteFibration P ↔ EndpointFillers P TwoY.
Proof.
  split; [apply target_fillers | intro L]. constructor.
  - intros a b [x p] f. destruct (L (@Point E x) (Walk (unop f)) p) as [d _].
    exists (diagonal_fibre d TwoX).
    pose proof (opposite_fibre_arrow P (diagonal_arrow d)) as g.
    unfold diagonal_fibre in g at 1. rewrite (diagonal_fixed d) in g. exact g.
  - intros a b [x p] [y q] [z r] f g h.
    pose (c := snd (L (@Point E x) (Walk (unop f)) p)
      (target_diagonal (v:=Walk (unop f)) (u:=@Point E x) (x:=(z; r))
        (opposite_fibre_arrow (P^op) h))
      (target_diagonal (v:=Walk (unop f)) (u:=@Point E x) (x:=(y; q))
        (opposite_fibre_arrow (P^op) g))).
    refine {| lift_vertical := opposite_fibre_arrow P (diagonal_vertical c TwoX) |}.
    + etransitivity; [symmetry; exact (diagonal_commutes c) |].
      rewrite (diagonal_unique c TwoY (fibre_identity P (x; p))).
      exact (@id_left E z x (`1 h)).
    + intro k. exact (diagonal_unique c TwoX (opposite_fibre_arrow (P^op) k)).
Defined.

(* Where the shapes and targets inhabit one StrictCat, these evaluated
   triangles really are strict functor equations. *)
Section StrictTriangles.
Context {E D : Category@{_ Set Set}} {P : E ⟶ D} {i : _2}
        {u : _1@{_ Set Set} ⟶ E} {v : _2 ⟶ D}
        {s : P ◯ u ≈[StrictCat] v ◯ endpoint i}
        (d : EndpointDiagonal P i (u:=u) (v:=v) (`1 s ttt)).

Definition endpoint_top_strict : diagonal d ◯ endpoint i ≈[StrictCat] u.
Proof.
  unshelve refine (@Build_strict_eq _ _ (diagonal d ◯ endpoint i) u _ _).
  - intros []; exact (diagonal_top P i _ d).
  - intros [] [] [].
    change (hom_cast (diagonal_top P i _ d) (diagonal_top P i _ d)
             (fmap[diagonal d ◯ endpoint i] (@id _1 ttt)) ≈ fmap[u] (@id _1 ttt)).
    rewrite !fmap_id; apply hom_cast_id.
Defined.

Definition endpoint_base_strict : P ◯ diagonal d ≈[StrictCat] v.
Proof.
  refine (@Build_strict_eq _ _ (P ◯ diagonal d) v (diagonal_base P i _ d) _).
  intros a b f; destruct f.
  - rewrite !fmap_TwoIdX; apply hom_cast_id.
  - rewrite !fmap_TwoIdY; apply hom_cast_id.
  - exact (diagonal_over P i _ d).
Defined.

End StrictTriangles.
