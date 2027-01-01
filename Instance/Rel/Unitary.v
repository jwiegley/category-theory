Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Structure.Dagger.
Require Import Category.Structure.Dagger.Unitary.
Require Import Category.Instance.Coq.
Require Import Category.Instance.Rel.
Require Import Category.Instance.Rel.Dagger.
Require Import Stdlib.Sets.Ensembles.

Generalizable All Variables.

(** * Isomorphisms of Rel are exactly the unitary relations

    nLab: https://ncatlab.org/nlab/show/unitary+morphism
    nLab: https://ncatlab.org/nlab/show/Rel

    The inverse of an invertible relation is its converse, so every
    isomorphism of [Rel] is unitary for [Rel_Dagger].  Suppose S inverts
    R and S b a.  From R ∘ S ≈ id at (b, b) there is a' with S b a' and
    R a' b; then S ∘ R ≈ id at (a', a) gives a' = a, so R a b.  The other
    inclusion is the same argument with R and S exchanged.

    [Rel_iso_unitary] and [unitary_hom_iso] are mutually inverse up to
    the setoids on both sides.  Relations are compared by pointwise ↔,
    so no extensionality principle is involved. *)

Lemma Rel_iso_converse_incl {X Y : Rel} (i : X ≅[Rel] Y) (b : Y) (a : X) :
  from i b a → to i a b.
Proof.
  intro H.
  destruct (iso_to_from i b b) as [_ E].
  destruct (E (In_singleton _ _)) as [a' [H1 H2]].
  destruct (iso_from_to i a' a) as [F _].
  assert (G : (from i ∘ to i) a' a) by (exists b; split; assumption).
  destruct (F G).
  exact H2.
Qed.

Theorem Rel_iso_from {X Y : Rel} (i : X ≅[Rel] Y) : from i ≈ (to i)†.
Proof.
  intros b a; split.
  - exact (Rel_iso_converse_incl i b a).
  - exact (Rel_iso_converse_incl (iso_sym i) a b).
Qed.

Definition Rel_iso_is_unitary {X Y : Rel} (i : X ≅[Rel] Y) :
  Unitary (to i) := iso_dagger_unitary i (Rel_iso_from i).

Definition Rel_iso_unitary {X Y : Rel} (i : X ≅[Rel] Y) : UnitaryHom X Y := {|
  unitary_hom := to i;
  unitary_hom_unitary := Rel_iso_is_unitary i
|}.

#[export] Instance Rel_iso_unitary_respects {X Y : Rel} :
  Proper (equiv ==> equiv) (@Rel_iso_unitary X Y).
Proof. intros i j E; exact (fst E). Qed.

Theorem Rel_iso_unitary_iso {X Y : Rel} (i : X ≅[Rel] Y) :
  unitary_hom_iso (Rel_iso_unitary i) ≈ i.
Proof. apply to_equiv_implies_iso_equiv; reflexivity. Qed.

Theorem Rel_unitary_iso_unitary {X Y : Rel} (u : UnitaryHom X Y) :
  Rel_iso_unitary (unitary_hom_iso u) ≈ u.
Proof. simpl; reflexivity. Qed.

(** ** A unitary relation and a relation that is not unitary *)

Program Definition negb_iso : bool ≅[Coq] bool := {|
  to   := negb;
  from := negb
|}.
Next Obligation. destruct x; reflexivity. Qed.
Next Obligation. destruct x; reflexivity. Qed.

Example negb_graph_unitary : Unitary (fmap[Relation_Functor] negb) :=
  Rel_iso_is_unitary (fobj_iso Relation_Functor bool bool negb_iso).

(* Nothing is related to 0 by <, so [some_number ∘ some_number†] misses
   the pair (0, 0). *)
Theorem some_number_not_unitary : Unitary some_number → False.
Proof.
  intros [_ R].
  destruct (R 0%nat 0%nat) as [_ E].
  destruct (E (In_singleton _ _)) as [n [H _]].
  inversion H.
Qed.
