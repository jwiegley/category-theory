Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Bool.Bool.
Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Instance.Sets.
Require Import Category.Theory.Algebra.Rig.
Require Import Category.Construction.PROP.
Require Import Category.Construction.PROP.Signature.
Require Import Category.Construction.PROP.Term.
Require Import Category.Construction.PROP.Instance.

Local Open Scope nat_scope.

(** * Simplified signal-flow graphs over separated rigs

    Fong and Spivak, Seven Sketches, Definition 5.45 and Example 5.46
    (printed p. 163, arXiv:1803.05316v3): addition, zero, copy, discard
    and one amplifier for every element of a rig generate a free PROP.
    "Simplified" means feedback-free; feedback is introduced by the
    mirrored generators of §5.4.3.  In the drawing convention of Example
    5.46 the generator icons themselves replace their enclosing boxes.

    The book's rig has a set of elements.  The library's [RigObject]
    instead has a setoid carrier, while [Signature] and [FreePROP] treat
    generator labels as raw elements, with no relation between distinct
    labels.  Following the explicit scope decision for #842, [SFG] and
    its exported morphisms therefore require [RigCarrierLeibniz]: the
    carrier's [≈] must imply Leibniz equality.  The raw [SFSig] is still
    formable for any rig, but its free PROP need not respect the rig's
    setoid equality.  No quotient or extra equations are imposed. *)

Class RigCarrierLeibniz (R : RigObject) : Prop := {
  rig_equiv_eq : forall a b : carrier (rig_setoid R), a ≈ b -> a = b
}.

#[export] Instance Nat_RigCarrierLeibniz : RigCarrierLeibniz Nat_Rig.
Proof. constructor; intros a b H; exact H. Qed.
#[export] Instance Bool_RigCarrierLeibniz : RigCarrierLeibniz Bool_Rig.
Proof. constructor; intros a b H; exact H. Qed.

Inductive SFSig (R : RigObject) : Signature :=
| SF_add : SFSig 2 1
| SF_zero : SFSig 0 1
| SF_copy : SFSig 1 2
| SF_discard : SFSig 1 0
| SF_amp : carrier (rig_setoid R) -> SFSig 1 1.

Definition SFG (R : RigObject) `{RigCarrierLeibniz R} : PROP :=
  FreePROP (SFSig R).

Definition sf_add (R : RigObject) `{RigCarrierLeibniz R} : 2 ~{SFG R}~> 1 :=
  T_gen (SF_add R).
Definition sf_zero (R : RigObject) `{RigCarrierLeibniz R} : 0 ~{SFG R}~> 1 :=
  T_gen (SF_zero R).
Definition sf_copy (R : RigObject) `{RigCarrierLeibniz R} : 1 ~{SFG R}~> 2 :=
  T_gen (SF_copy R).
Definition sf_discard (R : RigObject) `{RigCarrierLeibniz R} : 1 ~{SFG R}~> 0 :=
  T_gen (SF_discard R).
Definition sf_amp (R : RigObject) `{RigCarrierLeibniz R}
  (a : carrier (rig_setoid R)) : 1 ~{SFG R}~> 1 := T_gen (SF_amp R a).

#[export] Instance sf_amp_Proper (R : RigObject) `{RigCarrierLeibniz R} :
  Proper (equiv ==> equiv) (sf_amp R).
Proof.
  intros a b Hab; destruct (rig_equiv_eq a b Hab); reflexivity.
Qed.

(** The only possible arities are the five in Definition 5.45.  This
    decides arity availability, not equality of arbitrary amplifier labels. *)
Definition sf_arity (m n : nat) : bool :=
  (Nat.eqb m 2 && Nat.eqb n 1) || (Nat.eqb m 0 && Nat.eqb n 1) ||
  (Nat.eqb m 1 && Nat.eqb n 2) || (Nat.eqb m 1 && Nat.eqb n 0) ||
  (Nat.eqb m 1 && Nat.eqb n 1).
Lemma sf_arity_sound (R : RigObject) {m n} (g : SFSig R m n) : sf_arity m n = true.
Proof. destruct g; reflexivity. Qed.
Lemma sf_arity_empty (R : RigObject) {m n} : sf_arity m n = false -> SFSig R m n -> False.
Proof. intros H g; pose proof (sf_arity_sound R g); congruence. Qed.

(** Every listed arity is inhabited: the rig's zero labels an amplifier. *)
Lemma sf_arity_complete (R : RigObject) (m n : nat) :
  sf_arity m n = true -> SFSig R m n.
Proof.
  destruct m as [|[|[|m]]]; destruct n as [|[|[|n]]];
    cbn [sf_arity Nat.eqb] in *; intro H; try discriminate;
    try solve [constructor].
  exact (SF_amp R (rig_zero R)).
Defined.
Definition sf_arity_dec (R : RigObject) (m n : nat) :
  (SFSig R m n + (SFSig R m n -> False))%type.
Proof.
  destruct (sf_arity m n) eqn:H.
  - left; exact (sf_arity_complete R m n H).
  - right; exact (sf_arity_empty R H).
Defined.

(** Any functor out of the free PROP preserves this equivalence. *)
Lemma sf_amp_fmap_Proper (R : RigObject) `{RigCarrierLeibniz R}
  {D : Category} (F : SFG R ⟶ D) :
  Proper (equiv ==> equiv) (fun a => fmap[F] (sf_amp R a)).
Proof.
  intros a b Hab; apply fmap_respects; apply sf_amp_Proper; exact Hab.
Qed.

(** Pack both arities with a term so generators of different arities can
    be compared without ill-typed homogeneous equalities. *)
Definition sf_pack (R : RigObject) {m n : nat} (t : Term (SFSig R) m n) :
  {a : nat & {b : nat & Term (SFSig R) a b}} := existT _ m (existT _ n t).

Lemma sf_generators_pairwise (R : RigObject) `{RigCarrierLeibniz R}
  (a : carrier (rig_setoid R)) :
  sf_pack R (sf_add R) <> sf_pack R (sf_zero R) /\
  sf_pack R (sf_add R) <> sf_pack R (sf_copy R) /\
  sf_pack R (sf_add R) <> sf_pack R (sf_discard R) /\
  sf_pack R (sf_add R) <> sf_pack R (sf_amp R a) /\
  sf_pack R (sf_zero R) <> sf_pack R (sf_copy R) /\
  sf_pack R (sf_zero R) <> sf_pack R (sf_discard R) /\
  sf_pack R (sf_zero R) <> sf_pack R (sf_amp R a) /\
  sf_pack R (sf_copy R) <> sf_pack R (sf_discard R) /\
  sf_pack R (sf_copy R) <> sf_pack R (sf_amp R a) /\
  sf_pack R (sf_discard R) <> sf_pack R (sf_amp R a).
Proof. repeat split; discriminate. Qed.
