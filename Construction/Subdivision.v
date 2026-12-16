Require Import Category.Lib.
Require Import Category.Lib.TList.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Diagram.
Require Import Category.Construction.Free.Quiver.
Require Import Category.Construction.Product.
Require Import Category.Construction.Opposite.
Require Import Category.Functor.Bifunctor.

(** * Mac Lane §IX.5: subdivision

    The incidence quiver has no composable pair of edges, so its free
    category adds only identities. Even for an identity arrow the two
    incidences are distinct, and the arrow node is not the object node. *)
Section Incidence.
Universes o h k.
Context (C : Category@{o h h}).

Inductive SubdivisionNode :=
| sub_point (x : C)
| sub_arrow {x y : C} (f : x ~> y).

Inductive Incidence : SubdivisionNode → SubdivisionNode → Type :=
| sub_source {x y : C} (f : x ~> y) : Incidence (sub_point x) (sub_arrow f)
| sub_target {x y : C} (f : x ~> y) : Incidence (sub_point y) (sub_arrow f).

Lemma no_incidence_pair {i j k} (e : Incidence i j) (d : Incidence j k) : False.
Proof. destruct e; inversion d. Qed.

(* [FunctorOfDiagram] uses a common level for edge types, edge
   equivalences and target homs. Lift the quiver to that level; the
   objects of the target category may still be larger. *)
Definition subdivision_quiver : Quiver@{k k k} :=
  Build_Quiver_Standard_Eq@{k k k} SubdivisionNode Incidence.
Definition Subdivision : Category := FreeOnQuiver subdivision_quiver.
End Incidence.
Arguments sub_point {C} _.
Arguments sub_arrow {C x y} _.
Arguments sub_source {C x y} _.
Arguments sub_target {C x y} _.

Section SectionFunctor.
Universes o h d k.
Context {C : Category@{o h h}} {B : Category@{d k k}} (S : C^op ∏ C ⟶ B).

Definition section_object (j : SubdivisionNode C) : B :=
  match j with
  | sub_point x => S (x,x)
  | @sub_arrow _ x y _ => S (x,y)
  end.

Definition section_edge {i j} (e : Incidence C i j) : section_object i ~> section_object j :=
  match e in Incidence _ a b return section_object a ~> section_object b with
  | sub_source f => bimap[S] id f
  | sub_target f => bimap[S] (op f) id
  end.

Definition section_diagram : Diagram (subdivision_quiver@{o h k} C) B.
Proof using Type S.
  unshelve notypeclasses refine (@Build_QuiverHomomorphism
    (subdivision_quiver C) (QuiverOfCat B) section_object (@section_edge) _).
  intros i j e d0 h0; change (e = d0) in h0; destruct h0; reflexivity.
Defined.

Definition SubdivisionFunctor : Subdivision C ⟶ B := FunctorOfDiagram section_diagram.

Lemma section_incidence {i j} (e : Incidence C i j) :
  fmap[SubdivisionFunctor] (tlist_singleton e) ≈ section_edge e.
Proof. rewrite <- (dpath_fmap section_diagram (tlist_singleton e)); apply id_left. Qed.
End SectionFunctor.
