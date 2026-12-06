Require Import Category.Lib.
Require Import Category.Instance.Sets.
Require Import Category.Structure.Lattice.
Require Export Category.Structure.Lattice.Order.

(** * Heyting algebras

    Awodey, Category Theory, §6.3, Definition 6.7.  The order on the
    bounded lattice is [lattice_le]: [x ≤ y] means [x ∧ y ≈ x].
    It is reflexive and transitive; [lattice_le_antisym] gives
    antisymmetry up to the carrier's equivalence.  The extra operation is the
    relative pseudocomplement, characterized by the two directions below.
    Neither distributivity nor excluded middle is a field. *)
Class HeytingAlgebra@{o p q} := {
  hey_lattice :> SetoidLattice@{o p q};
  hey_impl : carrier hey_lattice → carrier hey_lattice → carrier hey_lattice;
  hey_transposition : ∀ x y z,
    lattice_le hey_lattice (sl_meet hey_lattice x y) z ↔
    lattice_le hey_lattice x (hey_impl y z)
}.
Arguments hey_impl _ _ _ : clear implicits.
Arguments hey_transposition _ _ _ _ : clear implicits.

Section Logic.
Universes o p q.
Context (H : HeytingAlgebra@{o p q}).
Local Infix "≤" := (lattice_le H) (at level 70).
Local Infix "⊓" := (sl_meet H) (at level 40).
Local Infix "⊔" := (sl_join H) (at level 50).
Local Infix "⇒" := (hey_impl H) (at level 75, right associativity).
Local Notation "⊥" := (sl_bot H).

Lemma hey_curry (x y z : carrier H) : x ⊓ y ≤ z → x ≤ (y ⇒ z).
Proof. destruct (hey_transposition H x y z) as [f _]; exact f. Qed.

Lemma hey_uncurry (x y z : carrier H) : x ≤ (y ⇒ z) → x ⊓ y ≤ z.
Proof. destruct (hey_transposition H x y z) as [_ g]; exact g. Qed.

Lemma hey_eval (y z : carrier H) : (y ⇒ z) ⊓ y ≤ z.
Proof. apply hey_uncurry, lattice_le_refl. Qed.

#[export] Instance hey_impl_respects :
  Proper (equiv ==> equiv ==> equiv) (hey_impl H).
Proof.
  intros a a' e b b' d; apply lattice_le_antisym; apply hey_curry.
  - unfold lattice_le; rewrite <- e, <- d. apply hey_eval.
  - unfold lattice_le; rewrite e, d. apply hey_eval.
Qed.

(** A left adjoint preserves joins.  Compare both sides against an
    arbitrary upper bound, as in Awodey's proof following Definition 6.7. *)
Lemma hey_distrib (x y z : carrier H) : (x ⊔ y) ⊓ z ≈ (x ⊓ z) ⊔ (y ⊓ z).
Proof.
  assert (bounds : ∀ w, (x ⊔ y) ⊓ z ≤ w ↔ (x ⊓ z) ⊔ (y ⊓ z) ≤ w).
  { intro w. destruct (lattice_join_le H x y (z ⇒ w)) as [out into].
    destruct (lattice_join_le H (x ⊓ z) (y ⊓ z) w) as [out' into'].
    split; intro h.
    - destruct (out (hey_curry _ _ _ h)) as [a b].
      apply into'; split; now apply hey_uncurry.
    - destruct (out' h) as [a b].
      apply hey_uncurry, into; split; now apply hey_curry. }
  apply lattice_le_antisym.
  - destruct (bounds ((x ⊓ z) ⊔ (y ⊓ z))) as [_ f]; apply f, lattice_le_refl.
  - destruct (bounds ((x ⊔ y) ⊓ z)) as [f _]; apply f, lattice_le_refl.
Qed.

Definition hey_not (a : carrier H) : carrier H := a ⇒ ⊥.

(** Awodey §9.4, Example 9.13: exchanging the premises of an entailment
    into a negation is constructive. *)
Lemma hey_contrapose (a b : carrier H) : a ≤ hey_not b → b ≤ hey_not a.
Proof.
  intro h; apply hey_curry. unfold lattice_le; rewrite (sl_meet_comm H b a).
  exact (hey_uncurry _ _ _ h).
Qed.

Lemma hey_not_not (a : carrier H) : a ≤ hey_not (hey_not a).
Proof. apply hey_contrapose, lattice_le_refl. Qed.

Lemma hey_meet_not (a : carrier H) : a ⊓ hey_not a ≈ ⊥.
Proof.
  apply lattice_le_antisym; [|apply lattice_bot_le].
  unfold lattice_le; rewrite (sl_meet_comm H a (hey_not a)); apply hey_eval.
Qed.

Lemma hey_not_antitone (a b : carrier H) : a ≤ b → hey_not b ≤ hey_not a.
Proof.
  intro h; apply hey_contrapose. eapply lattice_le_trans; [exact h|apply hey_not_not].
Qed.

(** The classical extension is a hypothesis, never an instance. *)
Definition HeytingDNE := ∀ a : carrier H, hey_not (hey_not a) ≤ a.

Lemma hey_not_involutive (classical : HeytingDNE) (a : carrier H) :
  hey_not (hey_not a) ≈ a.
Proof. apply lattice_le_antisym; [apply classical|apply hey_not_not]. Qed.
End Logic.
