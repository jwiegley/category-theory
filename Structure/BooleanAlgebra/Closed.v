Require Import Category.Lib.
Require Import Category.Instance.Sets.
Require Import Category.Structure.Lattice.
Require Import Category.Structure.BooleanAlgebra.
Require Import Category.Structure.HeytingAlgebra.
Require Import Category.Structure.HeytingAlgebra.Category.
Require Import Category.Structure.Cartesian.Closed.

(** * Boolean exponentials (Mac Lane IV.6, Exercise 1b; Awodey §6.3)

    The exponential of [b] by [a] is the join of [¬a] and [b].
    Evaluation discards the disjoint summand; currying splits the source
    into its parts inside and outside the antecedent. Both arguments use
    the complement laws of the given algebra, not excluded middle in Coq. *)
Section BooleanClosure.
Universes o p q.
Context (B : BooleanAlgebra@{o p q}).
Local Infix "≤" := (lattice_le B) (at level 70).
Local Infix "⊓" := (sl_meet B) (at level 40).
Local Infix "⊔" := (sl_join B) (at level 50).

Definition boolean_impl (a b : carrier B) : carrier B := ba_compl B a ⊔ b.

Lemma boolean_eval (a b : carrier B) : boolean_impl a b ⊓ a ≤ b.
Proof.
  unfold boolean_impl, lattice_le; rewrite (sl_meet_comm B (_ ⊔ _) a),
    ba_distrib, ba_meet_compl, sl_join_bot_l. apply lattice_meet_r.
Qed.

Lemma boolean_curry (x a b : carrier B) : x ⊓ a ≤ b → x ≤ boolean_impl a b.
Proof.
  intro h. eapply lattice_le_trans with (y := (x ⊓ a) ⊔ (x ⊓ ba_compl B a)).
  - apply lattice_le_of_equiv. now rewrite <- ba_distrib, ba_join_compl, sl_meet_top_r.
  - apply lattice_merge.
    + eapply lattice_le_trans; [exact h|apply lattice_join_r].
    + eapply lattice_le_trans; [apply lattice_meet_r|apply lattice_join_l].
Qed.

Lemma boolean_uncurry (x a b : carrier B) : x ≤ boolean_impl a b → x ⊓ a ≤ b.
Proof.
  intro h. eapply lattice_le_trans; [|apply boolean_eval].
  apply lattice_pair; [eapply lattice_le_trans; [apply lattice_meet_l|exact h]|apply lattice_meet_r].
Qed.

Definition Boolean_Heyting : HeytingAlgebra@{o p q} :=
  {| hey_lattice := B; hey_impl := boolean_impl;
     hey_transposition := fun x a b => (boolean_curry x a b, boolean_uncurry x a b) |}.

#[export] Instance Boolean_Closed : @Closed (LatticeCategory B) (Lattice_Cartesian B) :=
  HeytingAlgebra_BiCCC Boolean_Heyting.
End BooleanClosure.
