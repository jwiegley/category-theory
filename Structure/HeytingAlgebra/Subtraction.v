Require Import Category.Lib.
Require Import Category.Instance.Sets.
Require Import Category.Structure.Lattice.
Require Import Category.Structure.BooleanAlgebra.
Require Import Category.Structure.HeytingAlgebra.

(** * Left adjoints to meet and to join

    Awodey's Chapter 9 Exercise 7 asks when meet with [p] itself has a
    LEFT adjoint.  Such a meet, as a right adjoint, must preserve top, so
    [p] is top.  Subtraction answers a different question: its right
    adjoint is JOIN with [p].  Both statements use the thin hom-adjunction
    (two directions between order witnesses). *)
Section Adjoints.
Universes o p q.
Context (L : SetoidLattice@{o p q}).
Local Infix "≤" := (lattice_le L) (at level 70).
Local Infix "⊓" := (sl_meet L) (at level 40).
Local Infix "⊔" := (sl_join L) (at level 50).
Local Notation "⊤" := (sl_top L).

Definition LeftAdjointToMeet (p : carrier L) :=
  { left : carrier L → carrier L & ∀ a b, left a ≤ b ↔ a ≤ b ⊓ p }.

Lemma left_adjoint_to_meet_iff_top (p : carrier L) :
  LeftAdjointToMeet p ↔ p ≈ ⊤.
Proof.
  split.
  - intros [left tr]; apply lattice_le_antisym; [apply lattice_le_top|].
    destruct (tr ⊤ (left ⊤)) as [unit _].
    eapply lattice_le_trans; [exact (unit (lattice_le_refl L _))|apply lattice_meet_r].
  - intro e. exists (fun a => a). intros a b.
    split; intro h.
    + apply lattice_pair; [exact h|]. unfold lattice_le; rewrite e; apply lattice_le_top.
    + eapply lattice_le_trans; [exact h|apply lattice_meet_l].
Defined.

Class CoHeytingSubtraction := {
  cohey_sub : carrier L → carrier L → carrier L;
  cohey_transposition : ∀ a p b, cohey_sub a p ≤ b ↔ a ≤ b ⊔ p
}.

Context (S : CoHeytingSubtraction).

Lemma cohey_unit (a p : carrier L) : a ≤ cohey_sub a p ⊔ p.
Proof.
  destruct (cohey_transposition a p (cohey_sub a p)) as [unit _].
  apply unit, lattice_le_refl.
Qed.

#[export] Instance cohey_sub_respects :
  Proper (equiv ==> equiv ==> equiv) cohey_sub.
Proof.
  intros a a' e p p' d; apply lattice_le_antisym.
  - destruct (cohey_transposition a p (cohey_sub a' p')) as [_ f].
    apply f. unfold lattice_le; rewrite e, d. apply cohey_unit.
  - destruct (cohey_transposition a' p' (cohey_sub a p)) as [_ f].
    apply f. unfold lattice_le; rewrite <- e, <- d. apply cohey_unit.
Qed.
End Adjoints.

Section Boolean.
Universes o p q.
Context (B : BooleanAlgebra@{o p q}).
Local Infix "≤" := (lattice_le B) (at level 70).
Local Infix "⊓" := (sl_meet B) (at level 40).
Local Infix "⊔" := (sl_join B) (at level 50).

(** In a Boolean algebra remove [p] by intersecting with its complement. *)
Definition Boolean_subtraction : CoHeytingSubtraction B.
Proof.
  unshelve refine {| cohey_sub := fun a p => a ⊓ ba_compl B p |}.
  intros a p b; split; intro h.
  - eapply lattice_le_trans with (y := (a ⊓ p) ⊔ (a ⊓ ba_compl B p)).
    + apply lattice_le_of_equiv. now rewrite <- ba_distrib, ba_join_compl, sl_meet_top_r.
    + apply lattice_merge.
      * eapply lattice_le_trans; [apply lattice_meet_r|apply lattice_join_r].
      * eapply lattice_le_trans; [exact h|apply lattice_join_l].
  - eapply lattice_le_trans with (y := (b ⊔ p) ⊓ ba_compl B p).
    + apply lattice_pair; [eapply lattice_le_trans; [apply lattice_meet_l|exact h]|
                          apply lattice_meet_r].
    + unfold lattice_le; rewrite (sl_meet_comm B (b ⊔ p) _), ba_distrib.
      apply lattice_merge; [apply lattice_meet_r|].
      unfold lattice_le; rewrite (sl_meet_comm B (ba_compl B p) p), ba_meet_compl.
      apply lattice_bot_le.
Defined.
End Boolean.
