Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Adjunction.
Require Import Category.Construction.Opposite.
Require Import Category.Functor.Opposite.
Require Import Category.Instance.Parallel.
Require Import Category.Instance.Roof.
Require Import Category.Structure.Cone.
Require Import Category.Structure.Limit.
Require Import Category.Structure.Limit.Preservation.
Require Import Category.Structure.Limit.FromProducts.
Require Import Category.Structure.Equalizer.Fork.
Require Import Category.Structure.Pullback.
Require Import Category.Structure.Pushout.
Require Import Category.Monad.Monadicity.Crude.
Require Import Category.Adjunction.Continuity.
Require Import Category.Adjunction.Diagonal.Finite.

(** #1364: exercise the bridges at composite functors, not just diagrams
    whose identity actions reduce. Test conversion of the chosen legs by
    letting the result type depend on the arrow. *)
Section Legs.
Context {C : Category}.

Definition fork_leg_readback (K : Parallel ⟶ C) (H : HasEqualizers C)
  (P : ∀ q : C, (q ~> K ParX) → Type)
  (p : let E := @equalizer C H _ _
         (fmap[K] ((true; ParOne) : ParX ~{Parallel}~> ParY))
         (fmap[K] ((false; ParTwo) : ParX ~{Parallel}~> ParY)) in
       P (`1 E) (`1 (`2 E))) :
  P _ (cone_leg (HasEqualizers_HasLimitsOfShape H K) ParX) := p.

Definition pullback_leg_readback (K : Roof^op ⟶ C) (H : HasPullbacks C)
  (P : ∀ q : C, (q ~> K RNeg) → (q ~> K RPos) → Type)
  (p : let B := @pullback C H _ _ _ (unop (fmap[K] ZeroNeg)) (unop (fmap[K] ZeroPos)) in
       P _ (pullback_fst _ _ B) (pullback_snd _ _ B)) :
  let N := HasPullbacks_HasLimitsOfShape H K in
  P _ (cone_leg N RNeg) (cone_leg N RPos) := p.

Definition pushout_leg_readback (K : Roof ⟶ C) (H : HasPushouts C)
  (P : ∀ q : C, (K RNeg ~> q) → (K RPos ~> q) → Type)
  (p : let B := @pushout C H _ _ _ (fmap[K] ZeroNeg) (fmap[K] ZeroPos) in
       P _ (pushout_in1 B) (pushout_in2 B)) :
  let N := HasPushouts_HasColimitsOfShape H K in
  P _ (cocone_inj N RNeg) (cocone_inj N RPos) := p.
End Legs.

Section Preservation.
Context {C D : Category} {F : D ⟶ C} {U : C ⟶ D} (A : F ⊣ U).

Definition right_preserves_forks : PreservesEqualizers U :=
  PreservesLimitCones_PreservesEqualizers (fun K => right_adjoint_PreservesLimitCone A K).

Definition right_preserves_parallel (K : Parallel ⟶ C) : PreservesLimitCone K U :=
  PreservesEqualizers_PreservesLimitCones right_preserves_forks K.

Definition left_preserves_reflexive : PreservesReflexiveCoequalizers F :=
  PreservesColimitCocones_PreservesReflexiveCoequalizers
    (fun K _ => left_adjoint_PreservesColimitCocone A K).

Definition left_preserves_reflexive_diagrams : PreservesReflexiveColimitCocones F :=
  PreservesReflexiveCoequalizers_PreservesColimitCocones left_preserves_reflexive.
End Preservation.
