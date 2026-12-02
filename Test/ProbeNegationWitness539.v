Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Structure.Cartesian.
Require Import Category.Structure.Cocartesian.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Preadditive.
Require Import Category.Structure.Additive.
Require Import Category.Structure.AbCategory.
Require Import Category.Structure.Biproduct.
Require Import Category.Structure.Semiadditive.
Require Import Category.Structure.Additive.FromSemiadditive.
Require Import Category.Instance.Ab.

Section HomGroups.

Context {C : Category} `{P : @Preadditive C}.
Context (v : ∀ a : C, a ~> a).
Context (Hv : ∀ a : C, padd (v a) id ≈ pzero).
Let G := @abenriched_from_negation_witnesses C P v Hv.

Example p539_double_source {a b : C} (f : a ~> b) :
  (f ∘ v a) ∘ v a ≈ f :=
  @abneg_invol C G a b f.

Example p539_witness_unique (a : C) (u : a ~> a)
    (Hu : padd id u ≈ pzero) : u ≈ v a.
Proof using Hv.
  transitivity (@abneg C G a a id).
  - exact (@abneg_unique C G a a id u Hu).
  - apply id_left.
Qed.

Example p539_target_cancels {a b : C} (f : a ~> b) :
  padd (v b ∘ f) f ≈ pzero.
Proof using Hv.
  rewrite (@negation_witnesses_natural C P v Hv a b f), padd_comm.
  exact (@padd_source_negation C P v Hv a b f).
Qed.

(** A nonzero additively idempotent identity precludes such witnesses. *)
Example p539_idempotent_boundary (a : C)
    (Hdup : padd id[a] id[a] ≈ id[a]) (Hnz : (id[a] ≈ pzero) → False) :
  False :=
  Hnz (@padd_idem_zero C G a a id Hdup).

End HomGroups.

Section Convolution.

Context {C : Category}.
Context `{Z : @ZeroObject C} `{K : @Cartesian C} `{D : @Cocartesian C}.
Context (E : ∀ a b : C, IsIsomorphism (@can_comparison C Z K D a b)).
Context (v : ∀ a : C, a ~> a).
Context (Hv : ∀ a : C, @conv C Z K D E a a (v a) id ≈ @zero_mor C Z a a).
Let A := @additive_from_negation_witnesses C Z K D E v Hv.

(** Cancellation for the original convolution, not a new group law. *)
Example p539_conv_cancel {a b : C} (f g h : a ~> b) :
  @conv C Z K D E a b f h ≈ @conv C Z K D E a b g h → f ≈ g :=
  @padd_cancel_right C A a b f g h.

(** Pair into the chosen coproduct using its original injections. *)
Example p539_chosen_pair {x y z : C} (f : z ~> x) (g : z ~> y) :
  bi_pair (@biproduct C Z (@additive_biproducts C A) x y) f g
    ≈ @conv C Z K D E z (x + y)%object (inl ∘ f) (inr ∘ g).
Proof. reflexivity. Qed.

End Convolution.

(** In Ab the negatives of identities recover the usual pointwise
    inverse of every group homomorphism. *)
Example p539_recover_ab_inverse {x y : Ab} (f : x ~> y) :
  f ∘ @abneg Ab Ab_AbEnriched x x id ≈ @abneg Ab Ab_AbEnriched x y f.
Proof.
  apply (@abneg_unique Ab Ab_AbEnriched x y f).
  refine (@padd_source_negation Ab Ab_Preadditive
    (fun a : Ab => @abneg Ab Ab_AbEnriched a a id) _ x y f).
  intro a. rewrite padd_comm. exact (@padd_abneg Ab Ab_AbEnriched a a id).
Qed.
