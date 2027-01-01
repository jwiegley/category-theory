Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Theory.OGraph.
Require Import Category.Construction.Free.Quiver.Concrete.
Require Import Category.Construction.Graph.Labelled.
Require Import Category.Construction.Product.
Require Import Category.Functor.Construction.Product.
Require Import Category.Functor.Structure.Monoidal.
Require Import Category.Functor.Structure.Monoidal.Braided.
Require Import Category.Structure.Initial.
Require Import Category.Structure.Cocartesian.
Require Import Category.Structure.Monoidal.
Require Import Category.Structure.Monoidal.Braided.
Require Import Category.Structure.Monoidal.Internal.Product.
Require Import Category.Instance.FinSet.
Require Import Category.Instance.FinSet.Monoidal.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Cartesian.
Require Import Category.Instance.Sets.Cocartesian.
Require Import Category.Instance.Circuit.
From Stdlib Require Import BinPos.

(** * The circuit decoration functor

    Fong and Spivak, Seven Sketches in Compositionality, §6.4.3, p. 208.
    [Circ n] contains [Circuit]s on [Fin.t n], with the component labels
    and positive integer magnitudes of Instance/Circuit.v. Only vertices
    must be finite. Two circuits agree up to a bijection of their edge
    setoids preserving source, target and label. Thus edge names and
    bracketing of disjoint unions are immaterial, but parallel edges
    retain their multiplicity. Unlike [SamePhysicalCircuit], this is a
    comparison of directed graphs: it does not reverse even a resistor.

    Edge setoids are small relative to the setoid of circuits. We state
    [CircuitIso] at the larger universe so its proofs and the carrier of
    [Circuits] share a level, as required by [Sets].

    Definition 6.75 needs only lax symmetric monoidality. In fact (6.81)
    is not strong: an edge between summands cannot occur in its image. *)

Definition CircuitIso@{u +} {V} (G H : Circuit V) : Type@{u} :=
  { i : labelled_edges G ≅[Sets] labelled_edges H &
    ∀ e, connection G e = connection H (to i e) }.

Lemma circuit_iso_equivalence@{u +} {V} : Equivalence@{u u} (@CircuitIso V).
Proof.
  constructor.
  - intro G; exists iso_id; reflexivity.
  - intros G H [i Hi]; exists (iso_sym i); intro e.
    symmetry; rewrite Hi; apply connection_respects; exact (iso_to_from i e).
  - intros G H K [i Hi] [j Hj]; exists (iso_compose j i); intro e.
    rewrite Hi; apply Hj.
Qed.

Definition Circuits (n : nat) : Sets :=
  {| carrier := Circuit (Fin.t n);
     is_setoid := {| equiv := CircuitIso;
                     setoid_equiv := circuit_iso_equivalence |} |}.

(** Compare two presentations indexed by the same edge names. *)
Lemma compare_edges {V} {G H : Circuit V} {A : SetoidObject}
    (i : A ≅[Sets] labelled_edges G) (j : A ≅[Sets] labelled_edges H)
    (h : ∀ a, connection G (to i a) = connection H (to j a)) :
    CircuitIso G H.
Proof.
  exists (iso_compose j (iso_sym i)); intro e.
  transitivity (connection G (to i (from i e))).
  - symmetry; apply connection_respects; exact (iso_to_from i e).
  - apply h.
Qed.

(** [graph_of_edges] uses discrete edge names. For relabelling and
    disjoint union we need its setoid version: compare names in A,
    never the proofs of incidence in [edge_fibre]. *)
Section FromRows.
  Context {V : Type} (A : SetoidObject) (row : A → V * V * Component)
          (Hrow : Proper (equiv ==> eq) row).
  Local Definition src (a : A) := fst (fst (row a)).
  Local Definition tgt (a : A) := snd (fst (row a)).

  Local Definition fibre_setoid (x y : V) : Setoid (edge_fibre src tgt x y).
  Proof.
    refine {| equiv := fun a b => @equiv _ A (proj1_sig a) (proj1_sig b) |}.
    constructor.
    - intro a; reflexivity.
    - intros a b H; symmetry; exact H.
    - intros a b c H K; transitivity (proj1_sig b); assumption.
  Defined.

  Definition circuit_of_rows : Circuit V.
  Proof using A V row Hrow.
    refine {| underlying_graph := {| oedges := edge_fibre src tgt;
                                    oedgeset := fibre_setoid |};
              edge_label := fun _ _ e => snd (row (proj1_sig e)) |}.
    intros x y a b H; apply f_equal, Hrow; exact H.
  Defined.

  Local Lemma move_name {x y u v : V} (p : x = u) (q : y = v)
      (a : edge_fibre src tgt x y) (b : edge_fibre src tgt u v) :
    @equiv _ A (proj1_sig a) (proj1_sig b) →
    @equiv _ (fibre_setoid u v)
      (@qmove (labelled_quiver circuit_of_rows) x u y v p q a) b.
  Proof. destruct p, q; trivial. Qed.

  Definition row_edges : A ≅[Sets] labelled_edges circuit_of_rows.
  Proof.
    unshelve refine {| to := _; from := _ |}.
    - unshelve refine {| morphism := fun a =>
        @Build_QArrow (labelled_quiver circuit_of_rows) (src a) (tgt a)
          (exist _ a (conj eq_refl eq_refl)) |}.
      intros a b H.
      exists (f_equal (fun r => fst (fst r)) (Hrow a b H)),
             (f_equal (fun r => snd (fst r)) (Hrow a b H)).
      apply move_name; exact H.
    - unshelve refine {| morphism := fun e : labelled_edges circuit_of_rows =>
                                      proj1_sig (qedge e) |}.
      intros [x y a] [u v b] [p [q H]]; simpl in *.
      destruct p, q; exact H.
    - intros [x y [a [p q]]]; simpl in *.
      destruct p, q; apply QArrow_equiv_refl.
    - intro a; reflexivity.
  Defined.
End FromRows.

(** ** Relabelling along arbitrary vertex maps, including mergers *)
Definition map_terminals {V W : Type} (f : V → W) (r : V * V * Component) :=
  (f (fst (fst r)), f (snd (fst r)), snd r).

Section Relabel.
  Context {V W : Type} (f : V → W) (G : Circuit V).

  Local Definition relabel_row (e : labelled_edges G) :=
    map_terminals f (connection G e).

  Local Lemma relabel_row_respects : Proper (equiv ==> eq) relabel_row.
  Proof. intros a b H; unfold relabel_row; now rewrite (connection_respects G a b H). Qed.

  Definition relabel := circuit_of_rows _ relabel_row relabel_row_respects.
  Definition relabel_edges : labelled_edges G ≅[Sets] labelled_edges relabel :=
    row_edges _ relabel_row relabel_row_respects.

  Lemma relabel_connection (e : labelled_edges G) :
    connection relabel (to relabel_edges e) =
    (f (qsrc e), f (qtgt e), arrow_label G e).
  Proof. reflexivity. Qed.
End Relabel.

Definition Circ_map {m n : nat} (f : Fin.t m → Fin.t n) :
    Circuits m ~{Sets}~> Circuits n.
Proof.
  unshelve refine {| morphism := relabel f |}.
  intros G H [i Hi].
  apply (compare_edges (relabel_edges f G) (iso_compose (relabel_edges f H) i)).
  intro e; exact (f_equal (map_terminals f) (Hi e)).
Defined.

Definition Circ : FinSet ⟶ Sets.
Proof.
  unshelve refine (@Build_Functor FinSet Sets Circuits (@Circ_map) _ _ _).
  - intros m n f g H G.
    apply (compare_edges (relabel_edges f G) (relabel_edges g G)).
    intro e; rewrite !relabel_connection, !H; reflexivity.
  - intros m G; apply (compare_edges (relabel_edges (fun i => i) G) iso_id).
    reflexivity.
  - intros m n p f g G.
    apply (compare_edges (relabel_edges (fun i => f (g i)) G)
             (iso_compose (relabel_edges f (relabel g G)) (relabel_edges g G))).
    reflexivity.
Defined.

(** ** Disjoint union, display (6.81) *)
Local Abbreviation edge_sum := (@Coprod Sets Sets_Cocartesian).
Local Abbreviation sets_tensor := (@CC_Monoidal Sets Sets_Cartesian Sets_Terminal).
Local Abbreviation sets_sym := (@CC_SymmetricMonoidal Sets Sets_Cartesian Sets_Terminal).

Section SideBySide.
  Context {m n : nat} (G : Circuit (Fin.t m)) (H : Circuit (Fin.t n)).

  Local Definition sum_row (e : edge_sum (labelled_edges G) (labelled_edges H)) :=
    match e with
    | Datatypes.inl a => map_terminals (Fin.L n) (connection G a)
    | Datatypes.inr b => map_terminals (Fin.R m) (connection H b)
    end.

  Local Lemma sum_row_respects : Proper (equiv ==> eq) sum_row.
  Proof.
    intros [a|a] [b|b] h; try contradiction.
    - exact (f_equal (map_terminals (Fin.L n)) (connection_respects G a b h)).
    - exact (f_equal (map_terminals (Fin.R m)) (connection_respects H a b h)).
  Qed.

  Definition side_by_side := circuit_of_rows _ sum_row sum_row_respects.
  Definition side_by_side_edges :
    edge_sum (labelled_edges G) (labelled_edges H) ≅[Sets] labelled_edges side_by_side :=
    row_edges _ sum_row sum_row_respects.
End SideBySide.

Local Definition sum_iso {A B C D : Sets} (i : A ≅[Sets] B) (j : C ≅[Sets] D) :
  edge_sum A C ≅[Sets] edge_sum B D :=
  @coprod_respects_iso Sets Sets_Cocartesian A B i C D j.

Definition Circ_psi (m n : nat) :
  @tensor Sets sets_tensor (Circ m, Circ n) ~{Sets}~> Circ (m + n)%nat.
Proof.
  unshelve refine {| morphism := fun p => side_by_side (fst p) (snd p) |}.
  intros [G H] [G' H'] [[i Hi] [j Hj]].
  apply (compare_edges (side_by_side_edges G H)
           (iso_compose (side_by_side_edges G' H') (sum_iso i j))).
  intros [a|b].
  - exact (f_equal (map_terminals (Fin.L n)) (Hi a)).
  - exact (f_equal (map_terminals (Fin.R m)) (Hj b)).
Defined.

Definition Circ_psi_nat : ((@tensor Sets sets_tensor) ◯ Circ ∏⟶ Circ) ⟹
                           (Circ ◯ (@tensor FinSet FinSet_Monoidal)).
Proof.
  unshelve refine (@Build_Transform' _ _ _ _ _ _).
  { intro p; exact (Circ_psi (fst p) (snd p)). }
  intros [m n] [p q] [f g] [G H].
  apply (compare_edges
    (iso_compose (relabel_edges (@cover FinSet FinSet_Cocartesian m p n q f g)
                                (side_by_side G H))
                 (side_by_side_edges G H))
    (iso_compose (side_by_side_edges (relabel f G) (relabel g H))
                 (sum_iso (relabel_edges f G) (relabel_edges g H)))).
  intros [a|b]; unfold connection; cbn; rewrite ?fin_split_L, ?fin_split_R; reflexivity.
Defined.

Local Definition empty_row (a : @initial_obj Sets Sets_Initial) :
  Fin.t 0 * Fin.t 0 * Component := match a with end.

Local Lemma empty_row_respects : Proper (equiv ==> eq) empty_row.
Proof. intros []. Qed.

Definition empty_circuit := circuit_of_rows _ empty_row empty_row_respects.
Local Definition empty_edges := row_edges _ empty_row empty_row_respects.

Definition Circ_pure : @I Sets sets_tensor ~{Sets}~> Circ 0%nat.
Proof.
  unshelve refine {| morphism := fun _ => empty_circuit |}.
  intros _ _ _; reflexivity.
Defined.

(** ** Coherence, pointwise in the product setoid

    Match the edge names by the same coproduct unitors, associator and
    symmetry as on vertices, now in [Sets] instead of [FinSet]. *)
Lemma Circ_unit_left (n : nat) (G : Circuits n) :
  CircuitIso G (relabel (to (@unit_left FinSet FinSet_Monoidal n))
                        (side_by_side empty_circuit G)).
Proof.
  apply (compare_edges (@coprod_zero_l Sets Sets_Cocartesian Sets_Initial (labelled_edges G))
    (iso_compose (relabel_edges (to (@unit_left FinSet FinSet_Monoidal n))
                                (side_by_side empty_circuit G))
      (iso_compose (side_by_side_edges empty_circuit G)
                   (sum_iso empty_edges iso_id)))).
  intros [[]|e]; reflexivity.
Qed.

Lemma Circ_unit_right (n : nat) (G : Circuits n) :
  CircuitIso G (relabel (to (@unit_right FinSet FinSet_Monoidal n))
                        (side_by_side G empty_circuit)).
Proof.
  apply (compare_edges (@coprod_zero_r Sets Sets_Cocartesian Sets_Initial (labelled_edges G))
    (iso_compose (relabel_edges (to (@unit_right FinSet FinSet_Monoidal n))
                                (side_by_side G empty_circuit))
      (iso_compose (side_by_side_edges G empty_circuit)
                   (sum_iso iso_id empty_edges)))).
  intros [e|[]]; unfold connection; cbn; rewrite !fin_split_L; reflexivity.
Qed.

Lemma Circ_assoc (m n p : nat) (G : Circuits m) (H : Circuits n) (K : Circuits p) :
  CircuitIso (relabel (to (@tensor_assoc FinSet FinSet_Monoidal m n p))
                      (side_by_side (side_by_side G H) K))
             (side_by_side G (side_by_side H K)).
Proof.
  apply (compare_edges
    (iso_compose (relabel_edges (to (@tensor_assoc FinSet FinSet_Monoidal m n p))
                                (side_by_side (side_by_side G H) K))
      (iso_compose (side_by_side_edges (side_by_side G H) K)
                   (sum_iso (side_by_side_edges G H) iso_id)))
    (iso_compose (side_by_side_edges G (side_by_side H K))
      (iso_compose (sum_iso iso_id (side_by_side_edges H K))
        (@coprod_assoc Sets Sets_Cocartesian _ _ _)))).
  intros [[a|b]|c]; unfold connection; cbn;
    repeat (rewrite fin_split_L || rewrite fin_split_R); reflexivity.
Qed.

Lemma Circ_braid (m n : nat) (G : Circuits m) (H : Circuits n) :
  CircuitIso (relabel (@braid FinSet FinSet_BraidedMonoidal m n) (side_by_side G H))
             (side_by_side H G).
Proof.
  apply (compare_edges
    (iso_compose (relabel_edges (@braid FinSet FinSet_BraidedMonoidal m n)
                                (side_by_side G H))
                 (side_by_side_edges G H))
    (iso_compose (side_by_side_edges H G) (@coprod_comm Sets Sets_Cocartesian _ _))).
  intros [a|b]; unfold connection; cbn; rewrite ?fin_split_L, ?fin_split_R; reflexivity.
Qed.

#[export] Instance Circ_LaxMonoidalFunctor :
    @LaxMonoidalFunctor FinSet Sets FinSet_Monoidal sets_tensor Circ.
Proof.
  refine (@Build_LaxMonoidalFunctor FinSet Sets FinSet_Monoidal sets_tensor
            Circ Circ_pure Circ_psi_nat _ _ _).
  - intros n [u G]; exact (Circ_unit_left n G).
  - intros n [G u]; exact (Circ_unit_right n G).
  - intros m n p [[G H] K]; exact (Circ_assoc m n p G H K).
Defined.

#[export] Instance Circ_BraidedLaxMonoidalFunctor :
    @BraidedLaxMonoidalFunctor FinSet Sets FinSet_BraidedMonoidal
      CC_BraidedMonoidal Circ.
Proof.
  constructor 1 with (braided_is_lax := Circ_LaxMonoidalFunctor).
  intros m n [G H]; exact (Circ_braid m n G H).
Defined.

Definition Circ_SymmetricLaxMonoidalFunctor :
  @SymmetricLaxMonoidalFunctor FinSet Sets FinSet_SymmetricMonoidal sets_sym Circ :=
  Circ_BraidedLaxMonoidalFunctor.

(** ** Closed computations, p. 208

    Orient the components from left to right as in the drawings. The
    edge enumerations are isomorphisms, so the rows computed below
    exhaust each result, rather than just exhibiting two of its edges. *)
Local Open Scope nat_scope.
Local Abbreviation first := Fin.F1.
Local Abbreviation second := (Fin.FS first).
Local Abbreviation third := (Fin.FS second).
Local Abbreviation fourth := (Fin.FS third).

(** Exercise 6.80: 1,2,3,4 go to 1,2,2,3 respectively. *)
Definition light_resistor : Circuit (Fin.t 4) :=
  graph_of_edges (fun b : bool => if b then first else third)
                 (fun b => if b then second else fourth)
                 (fun b => if b then Light else Resistor 3%positive).

Definition merge_middle : 4 ~{FinSet}~> 3 :=
  @merge FinSet FinSet_Cocartesian 3 2 2 (Fin.L 1) (Fin.R 1).

Definition merged_circuit := fmap[Circ] merge_middle light_resistor.

Definition merged_edges :
  {| carrier := bool; is_setoid := eq_Setoid bool |} ≅[Sets] labelled_edges merged_circuit :=
  iso_compose (relabel_edges merge_middle light_resistor)
              (iso_sym (edge_names_iso _ _ _)).

Example exercise_6_80 :
  (connection merged_circuit (to merged_edges true),
   connection merged_circuit (to merged_edges false)) =
  ((first, second, Light), (second, third, Resistor 3%positive)) := eq_refl.

(** Exercise 6.82: the battery and the switch lie in separate summands. *)
Definition one_component (c : Component) : Circuit (Fin.t 2) :=
  graph_of_edges (fun _ : unit => first) (fun _ => second) (fun _ => c).

Definition battery_switch := Circ_psi 2 2 (one_component Battery, one_component Switch).

Local Abbreviation one_name := ({| carrier := unit; is_setoid := eq_Setoid unit |}).
Definition battery_switch_edges :
  edge_sum one_name one_name ≅[Sets] labelled_edges battery_switch :=
  iso_compose (side_by_side_edges (one_component Battery) (one_component Switch))
              (sum_iso (iso_sym (edge_names_iso _ _ _)) (iso_sym (edge_names_iso _ _ _))).

Example exercise_6_82 :
  (connection battery_switch (to battery_switch_edges (Datatypes.inl tt)),
   connection battery_switch (to battery_switch_edges (Datatypes.inr tt))) =
  ((first, second, Battery), (third, fourth, Switch)) := eq_refl.

(** Even on 1+1 the comparison misses the battery joining the vertices:
    every edge of a disjoint union of one-vertex circuits is a loop. *)
Theorem Circ_psi_misses_battery (G H : Circuits 1) :
  CircuitIso (one_component Battery) (Circ_psi 1 1 (G, H)) → False.
Proof.
  intros [i Hi].
  pose (e := named_edge (fun _ : unit => first : Fin.t 2)
                        (fun _ => second) (fun _ => Battery) tt).
  specialize (Hi e).
  pose (j := side_by_side_edges G H).
  assert (h : connection (one_component Battery) e =
              connection (side_by_side G H) (to j (from j (to i e)))).
  { rewrite Hi; symmetry; apply connection_respects; exact (iso_to_from j (to i e)). }
  destruct (from j (to i e)) as [a|a]; unfold j, e, connection in h; cbn in h;
    rewrite (fin1_unique (qsrc a)), (fin1_unique (qtgt a)) in h; discriminate.
Qed.

Corollary Circ_psi_not_iso : IsIsomorphism (Circ_psi 1 1) → False.
Proof.
  intros [r Hr _].
  specialize (Hr (one_component Battery)).
  apply (Circ_psi_misses_battery (fst (r (one_component Battery)))
                                 (snd (r (one_component Battery)))).
  destruct (@circuit_iso_equivalence (Fin.t 2)) as [_ sym _]; apply sym; exact Hr.
Qed.
