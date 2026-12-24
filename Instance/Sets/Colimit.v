Require Import Category.Lib.
Require Import Category.Structure.Colimit.Finite.
Require Import Category.Structure.Limit.Product.Finite.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Pushout.
Require Import Category.Instance.Sets.Cocartesian.
Require Export Category.Instance.Sets.Coequalizer.

(** Seven Sketches, Corollary 6.36. First use the initial object and
    pushouts as in the text, then the other generators of Proposition 6.32. *)
Definition Sets_FinitelyCocomplete : @FinitelyCocomplete Sets :=
  finite_colimits_from_initial_and_pushouts Sets_Initial Sets_HasPushouts.

(** Use the quotient setoid [Sets_HasCoequalizers] from #315, not a
    coequalizer extracted from cocompleteness. *)
Definition Sets_FinitelyCocomplete_via_coequalizers : @FinitelyCocomplete Sets :=
  finite_colimits_from_coequalizers_and_coproducts Sets_HasCoequalizers
    (Cocartesian_Initial_HasFiniteCoproducts Sets_Cocartesian Sets_Initial).
