Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Structure.Initial.
Require Import Category.Structure.Terminal.
Require Import Category.Structure.Pushout.
Require Import Category.Instance.Discrete.
Require Import Category.Construction.Opposite.
Require Import Category.Structure.Pushout.Iso.
Require Import Stdlib.Logic.Eqdep_dec.

(** Seven Sketches, Exercise 6.24. Path induction turns any span into
    two identities. It does not require uniqueness of equality proofs. *)
#[export] Instance DiscreteCat_HasPushouts (S : Type) : HasPushouts (DiscreteCat S).
Proof.
  constructor. intros x y z f g.
  destruct f, g. exact (@pushout_along_id (DiscreteCat S) x x id).
Defined.

Definition discrete_initial_center {S : Type} (I : @Initial (DiscreteCat S)) :
  ∃ c : S, ∀ x : S, c = x :=
  (@initial_obj (DiscreteCat S) I; fun x => @zero (DiscreteCat S) I x).

(** A center supplies decidable equality, so uniqueness here is local
    to the singleton, not an assumption about all discrete categories. *)
Definition discrete_initial_of_center {S : Type} (c : S) (p : ∀ x : S, c = x) :
  @Initial (DiscreteCat S).
Proof.
  refine (@Build_Terminal ((DiscreteCat S)^op)%category c p _).
  intros x f g. apply UIP_dec. intros u v. left.
  exact (eq_trans (eq_sym (p u)) (p v)).
Defined.

Definition discrete_initial_iff_singleton (S : Type) :
  @Initial (DiscreteCat S) ↔ (∃ c : S, ∀ x : S, c = x).
Proof.
  split.
  - apply discrete_initial_center.
  - intros [c p]. exact (discrete_initial_of_center c p).
Defined.

Lemma discrete_no_Initial {S : Type} (H : (∃ c : S, ∀ x : S, c = x) → False) :
  @Initial (DiscreteCat S) → False.
Proof.
  apply no_Initial_of_forall. intros c I.
  exact (H (c; fun x => @is_initial_zero (DiscreteCat S) c I x)).
Qed.

Example empty_discrete_no_Initial : @Initial (DiscreteCat Empty_set) → False.
Proof. apply discrete_no_Initial. intros [[] _]. Qed.

Lemma separated_discrete_no_Initial {S : Type} {x y : S} (H : x = y → False) :
  @Initial (DiscreteCat S) → False.
Proof.
  apply discrete_no_Initial. intros [c p].
  exact (H (eq_trans (eq_sym (p x)) (p y))).
Qed.
