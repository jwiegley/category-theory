Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Structure.Monoidal.
Require Import Category.Structure.Monoidal.Braided.
Require Import Category.Structure.Monoidal.StarAutonomous.

(** * Internal composition over a symmetric monoidal closed base

    For [u], [v], and [w], evaluate first [u ⇒ v] on [u], then
    [v ⇒ w] on the result, and transpose.  The tensor is not assumed
    cartesian.  We use [dcur], the unique transpose supplied by the UMP;
    [SymMonClosed]'s separate [exp_iso] is not wired to the UMP beta law.
    The [dcur_beta] law therefore applies to this construction without
    adding a naturality hypothesis.  This morphism alone does not assert
    the naturality and coherence needed to enrich an arbitrary base in
    itself.  The cartesian case, with its coherence and self-enrichment,
    is [Structure/Cartesian/Closed/Composition.v]. *)
Section Composition.
  Context {C : Category} (S : @SymMonClosed C).
  Existing Instance S.

  Definition monoidal_internal_compose (u v w : C) :
    ((v ⇒ w) ⨂ (u ⇒ v))%object ~> (u ⇒ w) :=
    dcur (eval' ∘ (id ⨂ eval') ∘ to tensor_assoc).

  (** The book writes the factors in the reverse order. *)
  Definition monoidal_internal_compose_book (u v w : C) :
    ((u ⇒ v) ⨂ (v ⇒ w))%object ~> (u ⇒ w) :=
    monoidal_internal_compose u v w ∘ braid.

  Lemma monoidal_internal_compose_beta (u v w : C) :
    eval' ∘ (id ⨂ eval') ∘ to tensor_assoc ≈
    eval' ∘ (monoidal_internal_compose u v w ⨂ id).
  Proof. apply dcur_beta. Qed.
End Composition.
