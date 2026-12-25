Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.OGraph.
Require Import Category.Construction.Free.Quiver.
Require Import Category.Construction.Free.Quiver.Concrete.
Require Import Category.Instance.Sets.

(** * Edge-labelled quivers on a fixed vertex type

    Fong and Spivak, Seven Sketches in Compositionality, §6.4.3, pp. 207–208.
    For a fixed vertex set V (as in Circ(V)), [OGraph V] is the library's
    quiver with those vertices. The only new datum is a label per edge,
    constant on each edge setoid's equivalence classes. Labels are discrete.
    [labelled_quiver] forgets labels for use with [FreeOnQuiver]. The book's
    single edge set A is [QArrow] with projections [qsrc] and [qtgt]. *)

Record LabelledGraph (L V : Type) := {
  underlying_graph : OGraph V;
  edge_label : ∀ x y, oedges underlying_graph x y → L;
  edge_label_respects : ∀ x y, Proper (equiv ==> eq) (edge_label x y)
}.

Arguments underlying_graph {_ _} _.
Arguments edge_label {_ _} _ _ _ _.
Arguments edge_label_respects {_ _} _ _ _.
#[export] Existing Instance edge_label_respects.

Definition labelled_quiver {L V} (G : LabelledGraph L V) : Quiver :=
  QuiverOfOGraph (underlying_graph G).

Definition labelled_edges {L V} (G : LabelledGraph L V) : SetoidObject :=
  {| carrier := QArrow (labelled_quiver G);
     is_setoid := QArrow_Setoid _ |}.

Definition arrow_label {L V} (G : LabelledGraph L V) (a : labelled_edges G) : L :=
  edge_label G (qsrc a) (qtgt a) (qedge a).

#[export] Instance arrow_label_respects {L V} (G : LabelledGraph L V) :
  Proper (equiv ==> eq) (arrow_label G).
Proof.
  intros [x y e] [x' y' e'] [p [q H]]; simpl in *.
  destruct p, q; apply edge_label_respects; exact H.
Qed.

(** ** Building a labelled quiver from the book's five-tuple

    The edge names A are discrete. In a fibre, compare names, not proofs
    of incidence. Thus parallel edges keep their identities and the inverse
    laws need neither proof irrelevance nor decidable equality on V. *)
Section FromEdges.
  Context {L V A : Type} (s t : A → V) (l : A → L).

  Definition edge_fibre (x y : V) := { a : A | s a = x /\ t a = y }.

  Definition edge_fibre_setoid (x y : V) : Setoid (edge_fibre x y).
  Proof.
    refine {| equiv := fun a b => proj1_sig a = proj1_sig b |}.
    constructor.
    - intro a; reflexivity.
    - intros a b H; symmetry; exact H.
    - intros a b c H K; transitivity (proj1_sig b); assumption.
  Defined.

  Definition graph_of_edges : LabelledGraph L V.
  Proof using A L V l s t.
    refine {| underlying_graph := {| oedges := edge_fibre;
                                    oedgeset := edge_fibre_setoid |};
              edge_label := fun _ _ a => l (proj1_sig a) |}.
    intros x y a b H; exact (f_equal l H).
  Defined.

  Definition named_edge (a : A) : labelled_edges graph_of_edges :=
    @Build_QArrow (labelled_quiver graph_of_edges) (s a) (t a)
      (exist _ a (conj eq_refl eq_refl)).

  Definition edge_name (e : labelled_edges graph_of_edges) : A :=
    proj1_sig (qedge e).

  (* Name the carrier level: otherwise inference can pin V and A to Set. *)
  Definition edge_names_iso@{h so +} :
    labelled_edges graph_of_edges ≅[Sets@{h so}] {| carrier := A; is_setoid := eq_Setoid A |}.
  Proof.
    unshelve refine {| to := _; from := _ |}.
    - unshelve refine {| morphism := edge_name |}.
      intros [x y a] [x' y' b] [p [q H]]; simpl in *.
      destruct p, q; exact H.
    - unshelve refine {| morphism := named_edge |}.
      intros a b H; change (a = b) in H; now destruct H.
    - intro a; reflexivity.
    - intros [x y [a [p q]]]; simpl in *.
      destruct p, q; apply QArrow_equiv_refl.
  Defined.
End FromEdges.
