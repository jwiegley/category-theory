Require Import Stdlib.Lists.List.
Require Import Stdlib.PArith.BinPos.
Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Multicategory.
Require Import Category.Theory.Multicategory.Functor.
Require Import Category.Structure.Cocartesian.
Require Import Category.Structure.Initial.
Require Import Category.Structure.Monoidal.Internal.Product.
Require Import Category.Construction.Cospan.Category.
Require Import Category.Construction.DecoratedCospan.
Require Import Category.Construction.DecoratedCospan.Symmetric.
Require Import Category.Construction.Graph.Labelled.
Require Import Category.Instance.FinSet.
Require Import Category.Instance.FinSet.Monoidal.
Require Import Category.Instance.FinSet.Cospan.Operad.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Cartesian.
Require Import Category.Instance.Sets.Cocartesian.
Require Import Category.Instance.Sets.Operad.
Require Import Category.Instance.Circuit.
Require Import Category.Instance.Circuit.Decoration.
Require Import Category.Instance.Circuit.Marked.
Require Import Category.Instance.Circuit.Algebra.

Import ListNotations.
Local Open Scope nat_scope.
Local Abbreviation first := Fin.F1.
Local Abbreviation second := (Fin.FS first).
Local Abbreviation third := (Fin.FS second).
Local Abbreviation fourth := (Fin.FS third).

(** * Example 6.100, Seven Sketches, printed pp. 217–218

    Reuse Exercise 6.96's triangular wiring [g], with port labels
    [1,0; 0,2; 2,1]. The upper boxes are read left to right, the lower
    box right to left around the triangle. Each component itself points
    left to right on the page. The lower box contains the internal vertex
    of [merged_circuit] (Exercise 6.80); the unnumbered resistor takes
    that example's value of three ohms. *)
Definition ex6100_phi : @mhom CospanOperad [2;2;2] 0 := ex696_g.
Definition ex6100_battery := mark_circuit (@id FinSet 2) (one_component Battery).
Definition ex6100_switch := mark_circuit (@id FinSet 2) (one_component Switch).
Definition ex6100_lower := mark_circuit
  (fun i : Fin.t 2 => match finset_position i with 0 => third | _ => first end) merged_circuit.
Definition ex6100_inputs : SetsTuple (map MarkedCirc [2;2;2]) :=
  (ex6100_battery,(ex6100_switch,(ex6100_lower,ttt))).
Definition ex6100_result := assemble ex6100_phi ex6100_inputs.

(** The independent target has one name for each of the four components.
    In the pushout numbering the left junction is 2, the top centre 1,
    the right junction 3 and the bottom centre 0. *)
Local Abbreviation edge_sum := (@Coprod Sets Sets_Cocartesian).
Local Abbreviation singleton := ({| carrier := unit; is_setoid := eq_Setoid unit |}).
Local Abbreviation two := ({| carrier := bool; is_setoid := eq_Setoid bool |}).
Definition opening_names := edge_sum (edge_sum singleton singleton) two.
Definition opening_row (e : opening_names) : Fin.t 4 * Fin.t 4 * Component :=
  match e with
  | Datatypes.inl (Datatypes.inl _) => (third, second, Battery)
  | Datatypes.inl (Datatypes.inr _) => (second, fourth, Switch)
  | Datatypes.inr true => (third, first, Light)
  | Datatypes.inr false => (first, fourth, Resistor 3%positive)
  end.
Local Lemma opening_row_respects : Proper (equiv ==> eq) opening_row.
Proof.
  intros [[[]|[]]|b] [[[]|[]]|c] H; try contradiction; try reflexivity.
  change (b = c) in H; now destruct H.
Qed.
Definition opening_graph := circuit_of_rows opening_names opening_row opening_row_respects.
Definition opening_edges := row_edges opening_names opening_row opening_row_respects.
Definition opening_circuit := @mark_circuit 0 4 (fun z => Fin.case0 _ z) opening_graph.

Local Definition plus_edges {A B C D : Sets} (i : A ≅[Sets] B) (j : C ≅[Sets] D) :=
  @coprod_respects_iso Sets Sets_Cocartesian _ _ i _ _ j.

Local Definition component_edges (c : Component) :
    singleton ≅[Sets] labelled_edges (one_component c) :=
  iso_sym (edge_names_iso (fun _ : unit => first : Fin.t 2)
                          (fun _ => second) (fun _ => c)).

Local Definition no_edges : @initial_obj Sets Sets_Initial ≅[Sets] labelled_edges empty_circuit.
Proof. apply row_edges. Defined.

Local Definition parallel_edges {m n} {G : Circuits m} {H : Circuits n}
    {A B : Sets} (i : A ≅[Sets] labelled_edges G) (j : B ≅[Sets] labelled_edges H) :
    edge_sum A B ≅[Sets] labelled_edges (side_by_side G H) :=
  iso_compose (side_by_side_edges G H) (plus_edges i j).

Definition ex6100_edges : opening_names ≅[Sets] labelled_edges (circuitry ex6100_result).
Proof.
  refine (iso_compose (relabel_edges _ _) _).
  refine (iso_compose (parallel_edges (component_edges Battery)
    (parallel_edges (component_edges Switch) (parallel_edges merged_edges no_edges))) _).
  exact (iso_compose (plus_edges iso_id (plus_edges iso_id
           (iso_sym (@coprod_zero_r Sets Sets_Cocartesian Sets_Initial two))))
         (@coprod_assoc Sets Sets_Cocartesian singleton singleton two)).
Defined.

Example ex6100_vertex_count : vertices ex6100_result = 4.
Proof. vm_compute; reflexivity. Qed.

Lemma ex6100_rows (e : opening_names) :
    connection (circuitry ex6100_result) (to ex6100_edges e) = opening_row e.
Proof. destruct e as [[[]|[]]|[]]; vm_compute; reflexivity. Qed.

Theorem closed_circuit_assembly : ex6100_result ≈ opening_circuit.
Proof.
  apply (marked_equiv ex6100_result opening_circuit (@iso_id FinSet 4));
    [exact (@zero_unique FinSet FinSet_Initial 4 _ _)|].
  transitivity (circuitry ex6100_result); [exact (@fmap_id FinSet Sets Circ _ _)|].
  apply (compare_edges ex6100_edges opening_edges).
  intro e; rewrite ex6100_rows; destruct e as [[[]|[]]|[]]; reflexivity.
Qed.

Theorem closed_circuit_example :
    mf_map CircAlgebra ex6100_phi ex6100_inputs ≈ opening_circuit.
Proof. exact closed_circuit_assembly. Qed.

(** ** Agreement with §6.4.3

    Compute the other presentation independently. Compose the 1-to-1
    battery and switch (6.83–6.85), stack that composite with the lower
    branch (6.87), then close the left and right junctions with η and ε
    (Exercise 6.88). Both the tensor and the three compositions below are
    the library's decorated-cospan operations. *)
Local Abbreviation cart := (@CC_Monoidal Sets Sets_Cartesian Sets_Terminal).
Local Definition segment {n} (l r : Fin.t n) (G : Circuits n) : CircuitCospan 1 1 :=
  @Build_DecoratedCospanArrow FinSet Sets cart Circ 1 1
    (@Build_CospanArrow FinSet 1 1 n (fun _ => l) (fun _ => r))
    (dc_decoration (mark_circuit (@id FinSet n) G)).

Definition ex688_upper := circuit_compose
  (segment first second (one_component Switch))
  (segment first second (one_component Battery)).
Definition ex688_lower := segment first third merged_circuit.
Definition ex688_stack : CircuitCospan 2 2 :=
  @dec_cospan_tensor FinSet FinSet_Cocartesian FinSet_Monoidal Sets cart Circ
    Circ_LaxMonoidalFunctor (fun m n => @id FinSet (m+n)) 1 1 1 1 ex688_upper ex688_lower.
Definition ex688_eta := empty_wiring
  (@Build_CospanArrow FinSet 0 2 1 (fun z => Fin.case0 _ z) (fun _ => first)).
Definition ex688_epsilon := empty_wiring
  (@Build_CospanArrow FinSet 2 0 1 (fun _ => first) (fun z => Fin.case0 _ z)).
Definition ex688_result : MarkedCirc 0 :=
  circuit_compose ex688_epsilon (circuit_compose ex688_stack ex688_eta).

Local Definition stack_edges :
    opening_names ≅[Sets] labelled_edges (dc_decoration ex688_stack ttt).
Proof.
  refine (iso_compose (relabel_edges _ _) _).
  refine (parallel_edges _ merged_edges).
  exact (iso_compose (relabel_edges _ _) (iso_compose (relabel_edges _ _) battery_switch_edges)).
Defined.

Definition ex688_edges : opening_names ≅[Sets] labelled_edges (circuitry ex688_result).
Proof.
  refine (iso_compose (relabel_edges _ _) (iso_compose (relabel_edges _ _) _)).
  refine (iso_compose (parallel_edges _ (iso_compose (relabel_edges _ _) no_edges))
            (iso_sym (@coprod_zero_r Sets Sets_Cocartesian Sets_Initial opening_names))).
  refine (iso_compose (relabel_edges _ _) (iso_compose (relabel_edges _ _) _)).
  exact (iso_compose (parallel_edges (iso_compose (relabel_edges _ _) no_edges) stack_edges)
            (iso_sym (@coprod_zero_l Sets Sets_Cocartesian Sets_Initial opening_names))).
Defined.

(** Pushout representatives differ: the decorated construction orders
    the junctions top, left, bottom, right. Map these to [1,2,0,3]. *)
Definition ex688_rename : vertices ex688_result ≅[FinSet] 4 :=
  @coprod_respects_iso FinSet FinSet_Cocartesian _ _
    (@coprod_comm FinSet FinSet_Cocartesian 2 1) 1 1 iso_id.

Theorem exercise_6_88 : ex688_result ≈ opening_circuit.
Proof.
  apply (marked_equiv ex688_result opening_circuit ex688_rename);
    [exact (@zero_unique FinSet FinSet_Initial 4 _ _)|].
  apply (compare_edges
    (iso_compose (relabel_edges (to ex688_rename) (circuitry ex688_result)) ex688_edges)
    opening_edges).
  intros [[[]|[]]|[]]; vm_compute; reflexivity.
Qed.

Theorem ex6100_agrees_with_ex688 :
    mf_map CircAlgebra ex6100_phi ex6100_inputs ≈ ex688_result.
Proof.
  transitivity opening_circuit; [apply closed_circuit_example|symmetry; apply exercise_6_88].
Qed.
