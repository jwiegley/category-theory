Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Algebra.Rig.
Require Import Category.Theory.Algebra.Rig.Polynomial.
Require Import Category.Instance.Matr.
Require Import Category.Instance.Matr.PROP.
Require Import Category.Instance.SignalFlow.
Require Import Category.Construction.PROP.Term.
Require Import Category.Instance.SignalFlow.Behavior.
Require Import Stdlib.ZArith.ZArith.
Require Import Stdlib.Lists.List.
Import ListNotations.
Local Open Scope nat_scope.

(** * Seven Sketches, Example 5.44 (printed p. 162)

    Integer coefficients accommodate the negative gain. These are
    formal operators, not analytic derivatives or a solution theorem.
    The two outputs are Dx + 3D²y − 2z and D²y + 5Dz; setting them
    to zero gives the displayed system. We use [row_matrix] because
    polynomial equivalence is not Leibniz equality of sparse lists. *)
Local Abbreviation R := (Polynomial_Rig Int_Rig).
Local Abbreviation T := (Term (SFSig R)).
Local Abbreviation wire := (@T_id (SFSig R) 1).
Local Abbreviation dup := (T_gen (SF_copy R)).
Local Abbreviation plus := (T_gen (SF_add R)).
Definition gain (a : Z) (n : nat) : T 1 1 := T_gen (SF_amp R [(n,a)]).

(** Copy y and z, cross the two middle wires, then amplify and sum. *)
Definition ode_diagram : T 3 2 :=
  T_comp (T_tens (T_comp plus (T_tens plus wire)) plus)
  (T_comp (T_tens (T_tens (T_tens (gain 1 1) (gain 3 2)) (gain (-2) 0))
                  (T_tens (gain 1 2) (gain 5 1)))
  (T_comp (T_tens (T_id 2) (T_tens (T_braid 1 1) wire))
          (T_tens wire (T_tens dup dup)))).

Definition ode_coefficients : Matrix R 3 2 := fun i j =>
  match i, j with
  | Fin.F1, Fin.F1 => [(1,1%Z)]
  | Fin.F1, _ => []
  | Fin.FS Fin.F1, Fin.F1 => [(2,3%Z)]
  | Fin.FS Fin.F1, _ => [(2,1%Z)]
  | _, Fin.F1 => [(0,(-2)%Z)]
  | _, _ => [(1,5%Z)]
  end.

Theorem example_5_44 : row_matrix R ode_diagram ≈[Mat R] ode_coefficients.
Proof.
  intros i j. revert j. apply (Fin.caseS' i); [|intro k; apply (Fin.caseS' k);
    [|intro l; apply (Fin.caseS' l); [|intro e; inversion e]]];
    (intro j; apply (Fin.caseS' j); [|intro t; apply (Fin.caseS' t); [|intro e; inversion e]]);
    vm_compute; reflexivity.
Qed.
