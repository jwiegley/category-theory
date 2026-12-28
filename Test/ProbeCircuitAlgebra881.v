Require Import Stdlib.Lists.List.
Require Import Stdlib.PArith.BinPos.
Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Multicategory.
Require Import Category.Theory.Multicategory.Functor.
Require Import Category.Construction.Cospan.Category.
Require Import Category.Construction.Graph.Labelled.
Require Import Category.Instance.FinSet.
Require Import Category.Instance.FinSet.Monoidal.
Require Import Category.Instance.FinSet.Cospan.Operad.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Operad.
Require Import Category.Instance.Circuit.
Require Import Category.Instance.Circuit.Decoration.
Require Import Category.Instance.Circuit.Marked.
Require Import Category.Instance.Circuit.Algebra.
Require Import Category.Instance.Circuit.Example6100.

Import ListNotations.
Local Open Scope nat_scope.

(** The arity and carrier are those of the actual multifunctor. *)
Definition circuit_881_map :
    SetsTuple [MarkedCirc 2; MarkedCirc 2; MarkedCirc 2] ~{Sets}~> MarkedCirc 0 :=
  mf_map CircAlgebra ex6100_phi.

(** Zero ports does not mean zero vertices. With no input boxes, a
    single isolated junction is still present after assembly. *)
Local Definition isolated_junction : @mhom CospanOperad [] 0 :=
  @Build_CospanArrow FinSet 0 0 1 (fun z => Fin.case0 _ z) (fun z => Fin.case0 _ z).
Example circuit_881_isolated : vertices (assemble isolated_junction ttt) = 1.
Proof. reflexivity. Qed.

Example circuit_881_lower_ports :
    (finset_position (terminals ex6100_lower Fin.F1),
     finset_position (terminals ex6100_lower (Fin.FS Fin.F1))) = (2,0).
Proof. reflexivity. Qed.

(** Literal [Circ 0] cannot have even one edge. The operadic answer has
    four, with this exact incidence table under the exhaustive enumeration
    [ex6100_edges]. *)
Example circuit_881_no_edge (G : Circuits 0) (e : labelled_edges G) : False.
Proof. exact (Fin.case0 (fun _ => False) (fst (fst (connection G e)))). Qed.

Local Definition circuit_881_row (e : opening_names) :=
  let '(x,y,c) := connection (circuitry (circuit_881_map ex6100_inputs))
                     (to ex6100_edges e) in
  (finset_position x, finset_position y, c).

Example circuit_881_incidence :
    map circuit_881_row [Datatypes.inl (Datatypes.inl tt); Datatypes.inl (Datatypes.inr tt);
                         Datatypes.inr true; Datatypes.inr false] =
    [(2,1,Battery); (1,3,Switch); (2,0,Light); (0,3,Resistor 3%positive)].
Proof. vm_compute; reflexivity. Qed.

Example circuit_881_decorated : circuit_881_map ex6100_inputs ≈ ex688_result :=
  ex6100_agrees_with_ex688.

Print Assumptions CircAction.
Print Assumptions CircAlgebra_with_UIP.
Print Assumptions CircAlgebra.
Print Assumptions closed_circuit_assembly.
Print Assumptions closed_circuit_example.
Print Assumptions exercise_6_88.
