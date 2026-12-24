Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.OGraph.
Require Import Category.Construction.Free.Quiver.Concrete.
Require Import Category.Instance.Sets.
Require Import Category.Construction.Graph.Labelled.
From Stdlib Require Import Lists.List BinNums BinPos.

Import ListNotations.

(** * C-circuits

    Fong and Spivak, Seven Sketches in Compositionality, §6.4.3, pp. 207–208.
    The book's positive real resistances are replaced by [positive] (strictly
    positive integers): no fractional or irrational labels, and no real-number
    dependency. Capacitors and inductors, suggested in the text and needed
    for (6.71), use the same convention. These are component labels, not a
    model of voltages, currents or electrical behaviour. *)

Inductive Component :=
| Light | Switch | Battery
| Resistor (ohms : positive)
| Capacitor (farads : positive)
| Inductor (henrys : positive).

Definition Circuit (V : Type) := LabelledGraph Component V.

(** ** Different orientations of one physical circuit

    Keep the vertices fixed and require a bijection of the edge setoids:
    even parallel components with identical labels retain their multiplicity.
    Each matched edge must have the same label and terminals. We allow a
    swap only for resistors, as in the book's example; in particular this
    does not assert that reversing a battery preserves its polarity. This
    comparison is separate from the directed data, not a quotient. *)

Inductive SameConnection {V : Type} : V * V * Component → V * V * Component → Prop :=
| connection_same (a : V * V * Component) : SameConnection a a
| resistor_swapped (x y : V) (r : positive) :
    SameConnection (x, y, Resistor r) (y, x, Resistor r).

Lemma same_connection_equivalence {V} : Equivalence (@SameConnection V).
Proof.
  constructor.
  - intro a; constructor.
  - intros a b H; destruct H; constructor.
  - intros a b c H K; destruct H; [exact K |].
    inversion K; constructor.
Qed.

Definition connection {V} (G : Circuit V) (e : labelled_edges G) : V * V * Component :=
  (qsrc e, qtgt e, arrow_label G e).

#[export] Instance connection_respects {V} (G : Circuit V) :
  Proper (equiv ==> eq) (connection G).
Proof.
  intros a b H; unfold connection.
  rewrite (arrow_label_respects G a b H).
  destruct H as [p [q _]]; now rewrite p, q.
Qed.

Definition SamePhysicalCircuit {V} (G H : Circuit V) :=
  { f : labelled_edges G ≅[Sets] labelled_edges H &
    ∀ e, SameConnection (connection G e) (connection H (to f e)) }.

Lemma same_physical_circuit_equivalence {V} : Equivalence (@SamePhysicalCircuit V).
Proof.
  destruct (@same_connection_equivalence V) as [refl sym trans].
  constructor.
  - intro G; exists iso_id; intro e; apply refl.
  - intros G H [f Hf]; exists (iso_sym f); intro e.
    apply sym; specialize (Hf (from f e)).
    rewrite (connection_respects H (to f (from f e)) e (iso_to_from f e)) in Hf.
    exact Hf.
  - intros G H K [f Hf] [g Hg]; exists (iso_compose g f); intro e.
    exact (trans _ _ _ (Hf e) (Hg (to f e))).
Qed.

(** The single 3Ω resistor of pp. 207–208. The reversed graph still
    represents 3Ω, not the inconsistent 3F in the reversed tuple's text. *)
Definition single_resistor (x y : bool) : Circuit bool :=
  graph_of_edges (fun _ : unit => x) (fun _ => y) (fun _ => Resistor 3%positive).

Theorem resistor_reversal :
  let G := single_resistor false true in
  let H := single_resistor true false in
  (G ≠ H) ∧ SamePhysicalCircuit G H.
Proof.
  cbv zeta; split.
  - intro H.
    assert (e : oedges (underlying_graph (single_resistor false true)) false true)
      by exact (exist _ tt (conj eq_refl eq_refl)).
    rewrite H in e; destruct e as [a [p _]]; discriminate.
  - exists (iso_compose (iso_sym (edge_names_iso _ _ _)) (edge_names_iso _ _ _)).
    intros [x y [a [p q]]]; simpl in *; destruct p, q; constructor.
Qed.

(** ** Exercise 6.79: the bridge in (6.71), p. 205

    Orient horizontal components from left to right and the two side
    resistors downwards. A row gives source, target and label. Positions,
    not rows, are the edge names, so no deduplication is involved. *)
Inductive BridgeVertex := TopLeft | TopRight | BottomLeft | BottomRight.

Definition bridge_table : list (BridgeVertex * BridgeVertex * Component) :=
  [(TopLeft,    TopRight,    Resistor 2%positive);
   (TopLeft,    TopRight,    Capacitor 3%positive);
   (TopLeft,    BottomLeft,  Resistor 1%positive);
   (TopRight,   BottomRight, Resistor 1%positive);
   (BottomLeft, BottomRight, Inductor 1%positive)].

Local Fixpoint row_at {A} (rows : list A) : Fin.t (length rows) → A :=
  match rows with
  | [] => Fin.case0 (fun _ => A)
  | a :: rest => fun i => Fin.caseS' i (fun _ => A) a (row_at rest)
  end.

Definition bridge_row := row_at bridge_table.

Definition bridge : Circuit BridgeVertex :=
  graph_of_edges (fun i => fst (fst (bridge_row i)))
                 (fun i => snd (fst (bridge_row i)))
                 (fun i => snd (bridge_row i)).

(** The count comes with a bijection from the actual arrows of [bridge]. *)
Definition bridge_edge_enumeration :
  { n : nat & labelled_edges bridge ≅[Sets] {| carrier := Fin.t n;
                                              is_setoid := eq_Setoid _ |} } :=
  (length bridge_table; edge_names_iso _ _ _).

Definition bridge_edge_count := projT1 bridge_edge_enumeration.

Example bridge_has_five_edges : bridge_edge_count = 5%nat := eq_refl.

Example bridge_connections (i : Fin.t bridge_edge_count) :
  connection bridge (from (projT2 bridge_edge_enumeration) i) = bridge_row i.
Proof.
  change ((fst (fst (bridge_row i)), snd (fst (bridge_row i)), snd (bridge_row i))
          = bridge_row i).
  now destruct (bridge_row i) as [[x y] c].
Qed.
