Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Structure.Cartesian.
Require Import Category.Structure.Cocartesian.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Preadditive.
Require Import Category.Structure.Additive.
Require Import Category.Structure.AbCategory.
Require Import Category.Structure.Semiadditive.

Generalizable All Variables.

(** * Additive inverses from inverses of identities

    Mac Lane, Categories for the Working Mathematician, VIII.2,
    Exercise 4(b). In a category enriched in commutative monoids, it
    suffices to give an additive inverse [v a] for each identity.
    Composing [v a + id ≈ 0] on the left by [f : a ~> b] makes
    [f ∘ v a] an inverse for [f]. No naturality of [v] is assumed. *)

Section HomGroups.

Context {C : Category} `{P : @Preadditive C}.
Context (v : ∀ a : C, a ~> a).
Context (Hv : ∀ a : C, padd (v a) id ≈ pzero).

Lemma padd_source_negation {a b : C} (f : a ~> b) :
  padd f (f ∘ v a) ≈ pzero.
Proof using Hv.
  transitivity (f ∘ padd (v a) id).
  - rewrite compose_padd_left, id_right. apply padd_comm.
  - rewrite (Hv a). exact (@compose_pzero_right C P a a b f).
Qed.

Definition abenriched_from_negation_witnesses : AbEnriched C.
Proof using Hv.
  refine (@Build_AbEnriched C P (fun a b f => f ∘ v a) _ (@padd_source_negation)).
  intros a b f g H. now rewrite H.
Defined.

(** Composing with the target witness gives the same inverse. *)
Lemma negation_witnesses_natural {a b : C} (f : a ~> b) :
  v b ∘ f ≈ f ∘ v a.
Proof using Hv.
  apply (@abneg_unique C abenriched_from_negation_witnesses a b f (v b ∘ f)).
  change (@padd C P a b f (v b ∘ f) ≈ @pzero C P a b).
  transitivity (padd (v b) id ∘ f).
  - rewrite compose_padd_right, id_left. apply padd_comm.
  - rewrite (Hv b). exact (@compose_pzero_left C P a b b f).
Qed.

End HomGroups.

Section FromSemiadditive.

Context {C : Category}.
Context `{Z : @ZeroObject C} `{K : @Cartesian C} `{D : @Cocartesian C}.
Context (E : ∀ a b : C, IsIsomorphism (@can_comparison C Z K D a b)).
Let P := @bicartesian_preadditive C Z K D E.
Context (v : ∀ a : C, a ~> a).
Context (Hv : ∀ a : C, @padd C P a a (v a) id ≈ @pzero C P a a).
Let A := @abenriched_from_negation_witnesses C P v Hv.

(** The addition is the convolution of part (a); the chosen coproducts
    supply the biproducts with that preadditive structure. *)
Definition additive_from_negation_witnesses : @Additive C :=
  @Build_Additive C Z P (@cocartesian_has_biproducts C Z P D)
    (@abneg C A) (@abneg_respects C A) (@padd_abneg C A).

End FromSemiadditive.
