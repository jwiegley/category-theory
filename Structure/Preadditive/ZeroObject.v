Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Structure.Terminal.
Require Import Category.Structure.Initial.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Preadditive.

(** * Recognizing zero objects by their identities

    Mac Lane, Categories for the Working Mathematician, VIII.2,
    Proposition 1. An initial or terminal object has only one
    endomorphism, so its identity is the additive zero. Conversely, if
    the identity on [z] is zero, composition with it makes every arrow
    into or out of [z] zero. This uses the absorbing zero of [Preadditive],
    not additive inverses or a previously chosen [ZeroObject]. *)

Section Criterion.
Context {C : Category} `{P : @Preadditive C}.

Definition preadditive_initial_iff_id_pzero (z : C) :
  IsInitialObj z ↔ (id[z] ≈ pzero).
Proof.
  split.
  - intro H. exact (is_initial_unique H id pzero).
  - intros H x.
    refine {| unique_obj := @pzero C P z x; unique_property := I |}.
    intros f _. symmetry. rewrite <- (id_right f), H.
    exact (@compose_pzero_right C P z z x f).
Defined.

Definition preadditive_terminal_iff_id_pzero (z : C) :
  IsTerminalObj z ↔ (id[z] ≈ pzero).
Proof.
  split.
  - intro H. exact (is_terminal_unique H id pzero).
  - intros H x.
    refine {| unique_obj := @pzero C P x z; unique_property := I |}.
    intros f _. symmetry. rewrite <- (id_left f), H.
    apply compose_pzero_left.
Defined.

(** Each of the other three conditions is equivalent to vanishing of
    the identity. Triviality of the endomorphism monoid is stated in
    its own hom-setoid, without comparing carriers or algebra records. *)
Definition preadditive_zero_object_iff (z : C) :
  (IsInitialObj z ↔ (id[z] ≈ pzero)) *
  (IsTerminalObj z ↔ (id[z] ≈ pzero)) *
  ((∀ e : z ~> z, e ≈ pzero) ↔ (id[z] ≈ pzero)).
Proof.
  refine ((preadditive_initial_iff_id_pzero z,
           preadditive_terminal_iff_id_pzero z), _).
  split.
  - intro H. exact (H id).
  - intros H e.
    exact (is_initial_unique (snd (preadditive_initial_iff_id_pzero z) H)
                             e pzero).
Defined.

(** Keep the given structure. The new universal property lives on the
    same object, so the coincidence is the identity isomorphism. *)
Definition preadditive_zero_from_initial (J : @Initial C) : ZeroObject C :=
  let z := @initial_obj C J in
  let H := fst (preadditive_initial_iff_id_pzero z)
               (IsInitialObj_from_Initial J) in
  {| zero_initial := J;
     zero_terminal := Terminal_from_IsTerminalObj
                        (snd (preadditive_terminal_iff_id_pzero z) H);
     zero_coincide := @iso_id C z |}.

Definition preadditive_zero_from_terminal (T : @Terminal C) : ZeroObject C :=
  let z := @terminal_obj C T in
  let H := fst (preadditive_terminal_iff_id_pzero z)
               (IsTerminalObj_from_Terminal T) in
  {| zero_terminal := T;
     zero_initial := Initial_from_IsInitialObj
                       (snd (preadditive_initial_iff_id_pzero z) H);
     zero_coincide := @iso_id C z |}.

End Criterion.
