Require Import Stdlib.Lists.List.
Require Import Stdlib.Vectors.Fin.
Require Import Category.Lib.
Require Import Category.Theory.Multicategory.
Require Import Category.Construction.Cospan.Category.
Require Import Category.Instance.FinSet.
Require Import Category.Instance.FinSet.Pushout.
Require Import Category.Instance.FinSet.Cospan.Operad.

Import ListNotations.
Local Open Scope nat_scope.

(** Enumerate every port, including repeated connections, not merely types. *)
Definition port_values {n m} (f : Fin.t n -> Fin.t m) : list nat :=
  map (fun i => ex696_pos (f i)) (all_fin n).

Example f_input_ports : port_values ex696_f_in = [0;1;1;2].
Proof. reflexivity. Qed.
Example f_output_ports : port_values ex696_f_out = [0;2].
Proof. reflexivity. Qed.
Example g_input_ports : port_values ex696_g_in = [1;0;0;2;2;1].
Proof. reflexivity. Qed.
Example g_output_ports : port_values ex696_g_out = [].
Proof. reflexivity. Qed.

Example f_apex : @cospan_apex FinSet _ _ ex696_f = 3.
Proof. reflexivity. Qed.
Example g_apex : @cospan_apex FinSet _ _ ex696_g = 3.
Proof. reflexivity. Qed.
Example substitution_input_arity : ex696_result_inputs = [2;2;2;2].
Proof. reflexivity. Qed.
Definition substitution_type : @mhom CospanOperad [2;2;2;2] 0 :=
  ex696_substitution.

(** The chosen direct pushout has four wires.  These are the library's
    representative numbers; the partition is {{0,7},{1,2},{3,4},{5,6}}. *)
Example substitution_apex : @cospan_apex FinSet _ _ ex696_direct = 4.
Proof. vm_compute; reflexivity. Qed.
Example substitution_ports : port_values ex696_direct_in = [2;0;0;1;1;3;3;2].
Proof. vm_compute; reflexivity. Qed.
Example actual_substitution_is_computed :
  @cospan_equiv FinSet 8 0 ex696_substitution ex696_direct :=
  ex696_substitution_direct.

Print Assumptions CospanOperad.
Print Assumptions ex696_substitution_direct.
