Require Import Category.Lib.
Require Import Category.Structure.Colimit.Finite.
Require Import Category.Structure.Limit.Product.Finite.
Require Import Category.Instance.FinSet.
Require Import Category.Instance.FinSet.Pushout.
Require Import Category.Construction.Opposite.
Require Import Category.Structure.Pushout.
Require Import Category.Structure.Coequalizer.
Require Import Category.Structure.Pullback.Reduction.

(** Seven Sketches, Corollary 6.36. First use the initial object and
    pushouts as in the text, then the other generators of Proposition 6.32. *)
Definition FinSet_FinitelyCocomplete : @FinitelyCocomplete FinSet :=
  finite_colimits_from_initial_and_pushouts FinSet_Initial FinSet_HasPushouts.

(** The dual of the diagonal equalizer construction uses the chosen
    [FinSet_HasPushouts] for both the coproducts and the final quotient.
    Thus the component algorithm of Instance/FinSet/Pushout.v suffices;
    neither a second quotient implementation nor a topos is needed. *)
#[export] Instance FinSet_HasCoequalizers : HasCoequalizers FinSet :=
  HasCoequalizers_of_HasEqualizers_op
    (@HasEqualizers_of_HasPullbacks_Terminal (FinSet^op) FinSet_Initial
      (HasPullbacks_op_of_HasPushouts FinSet_HasPushouts)).

Definition FinSet_FinitelyCocomplete_via_coequalizers : @FinitelyCocomplete FinSet :=
  finite_colimits_from_coequalizers_and_coproducts FinSet_HasCoequalizers
    (Cocartesian_Initial_HasFiniteCoproducts FinSet_Cocartesian FinSet_Initial).
