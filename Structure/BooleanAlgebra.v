Require Import Category.Lib.
Require Import Category.Instance.Sets.
Require Import Category.Structure.Lattice.
Require Export Category.Structure.Lattice.Order.

(** * Boolean algebras

    In Awodey's order presentation (Category Theory, §2.2, Example 2.9(4)),
    the complement of [y] is the greatest element disjoint from [y], and
    complement is involutive.  We use the equivalent equational presentation:
    extend the existing bounded [SetoidLattice] by distributivity and a chosen
    complement.  The two order statements of the book follow below; in
    particular disjointness alone characterizes an inequality, not equality
    with the complement. *)
Record BooleanAlgebra@{o p q} := {
  ba_lattice :> SetoidLattice@{o p q};
  ba_compl : SetoidMorphism@{o p} (sl_setoid ba_lattice) (sl_setoid ba_lattice);
  ba_distrib : ∀ x y z,
    sl_meet ba_lattice x (sl_join ba_lattice y z) ≈
    sl_join ba_lattice (sl_meet ba_lattice x y) (sl_meet ba_lattice x z);
  ba_meet_compl : ∀ x, sl_meet ba_lattice x (ba_compl x) ≈ sl_bot ba_lattice;
  ba_join_compl : ∀ x, sl_join ba_lattice x (ba_compl x) ≈ sl_top ba_lattice
}.

Section Complement.
Universes o p q.
Context (B : BooleanAlgebra@{o p q}).
Local Infix "⊓" := (sl_meet B) (at level 40).
Local Infix "⊔" := (sl_join B) (at level 50).

(** If [y ⊔ z] is top, any element disjoint from [y] lies below [z]. *)
Lemma ba_le_other_summand (x y z : carrier B) :
  x ⊓ y ≈ sl_bot B → y ⊔ z ≈ sl_top B → lattice_le B x z.
Proof.
  intros h k; unfold lattice_le. transitivity ((x ⊓ y) ⊔ (x ⊓ z)).
  - rewrite h, sl_join_bot_l; reflexivity.
  - rewrite <- ba_distrib, k; apply sl_meet_top_r.
Qed.

Lemma ba_disjoint_iff (x y : carrier B) :
  lattice_le B x (ba_compl B y) ↔ x ⊓ y ≈ sl_bot B.
Proof.
  split.
  - intro h. transitivity ((x ⊓ ba_compl B y) ⊓ y).
    + unfold lattice_le in h; rewrite h; reflexivity.
    + rewrite sl_meet_assoc, (sl_meet_comm B (ba_compl B y) y), ba_meet_compl,
        sl_meet_comm; apply lattice_bot_le.
  - intro h; exact (ba_le_other_summand x y _ h (ba_join_compl B y)).
Qed.

Lemma ba_compl_unique (x c : carrier B) :
  x ⊓ c ≈ sl_bot B → x ⊔ c ≈ sl_top B → c ≈ ba_compl B x.
Proof.
  intros h k; apply (lattice_le_antisym B).
  - destruct (ba_disjoint_iff c x) as [_ le_of_disjoint].
    apply le_of_disjoint. now rewrite sl_meet_comm.
  - apply (ba_le_other_summand _ x _); [|exact k].
    rewrite sl_meet_comm; apply ba_meet_compl.
Qed.

Lemma ba_compl_involutive (x : carrier B) : ba_compl B (ba_compl B x) ≈ x.
Proof.
  symmetry; apply ba_compl_unique.
  - rewrite sl_meet_comm; apply ba_meet_compl.
  - rewrite sl_join_comm; apply ba_join_compl.
Qed.
End Complement.
