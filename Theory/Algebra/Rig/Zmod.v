Require Import Category.Lib.
Require Import Category.Lib.Setoid.Propositional.
Require Import Category.Instance.Sets.
Require Import Category.Theory.Algebra.Rig.
Require Import Stdlib.Arith.PeanoNat.
Local Open Scope nat_scope.

(** * Residues modulo a positive integer

    Canonical representatives let the literal amplifier signature use
    these residues as labels without any quotient of the label type. *)
Section Residues.
Context (n : nat) (nz : n <> 0).
Definition residue (x : nat) : Fin.t n := Fin.of_nat_lt (Nat.mod_upper_bound x n nz).
Definition representative (x : Fin.t n) := proj1_sig (Fin.to_nat x).
Lemma residue_value x : representative (residue x) = x mod n.
Proof. unfold representative, residue. rewrite Fin.to_nat_of_nat. reflexivity. Qed.
Lemma repr_inj (x y : Fin.t n) : representative x = representative y -> x = y.
Proof. apply Fin.to_nat_inj. Qed.
Lemma residue_repr x : residue (representative x) = x.
Proof.
  apply repr_inj. rewrite residue_value. apply Nat.mod_small. exact (proj2_sig (Fin.to_nat x)).
Qed.

Definition residue_set : SetoidObject := {|
  carrier := Fin.t n;
  is_setoid := {| equiv := @eq (Fin.t n); setoid_equiv := eq_equivalence |}
|}.
Definition zadd (x y : Fin.t n) := residue (representative x + representative y).
Definition zmul (x y : Fin.t n) := residue (representative x * representative y).

Local Ltac reduce_residues :=
  apply repr_inj;
  unfold zmul, zadd; rewrite !residue_value;
  repeat first [rewrite Nat.Div0.add_mod_idemp_l | rewrite Nat.Div0.add_mod_idemp_r |
                rewrite Nat.Div0.mul_mod_idemp_l | rewrite Nat.Div0.mul_mod_idemp_r].

Program Definition Zmod_Rig : RigObject := {|
  rig_setoid := residue_set;
  rig_zero := residue 0;
  rig_add := zadd;
  rig_one := residue 1;
  rig_mul := zmul;
  rig_prop := @PropEquiv_of_relation _ (is_setoid residue_set) (@eq (Fin.t n))
    (fun _ _ h => h) (fun _ _ h => h)
|}.
Next Obligation. reduce_residues. now rewrite Nat.add_assoc. Qed.
Next Obligation. unfold zadd. now rewrite Nat.add_comm. Qed.
Next Obligation. reduce_residues. rewrite Nat.add_0_l. apply Nat.mod_small. exact (proj2_sig (Fin.to_nat a)). Qed.
Next Obligation. reduce_residues. now rewrite Nat.mul_assoc. Qed.
Next Obligation. reduce_residues. rewrite Nat.mul_1_l. apply Nat.mod_small. exact (proj2_sig (Fin.to_nat a)). Qed.
Next Obligation. reduce_residues. rewrite Nat.mul_1_r. apply Nat.mod_small. exact (proj2_sig (Fin.to_nat a)). Qed.
Next Obligation. reduce_residues. now rewrite Nat.mul_add_distr_l. Qed.
Next Obligation. reduce_residues. now rewrite Nat.mul_add_distr_r. Qed.
Next Obligation. reduce_residues. now rewrite Nat.mul_0_l. Qed.
Next Obligation. reduce_residues. now rewrite Nat.mul_0_r. Qed.
End Residues.
