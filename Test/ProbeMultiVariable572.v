Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Theory.Dinatural.
Require Import Category.Theory.Dinatural.MultiVariable.
Require Import Category.Functor.Bifunctor.Partial.
Require Import Category.Construction.Product.
Require Import Category.Construction.Opposite.
Require Import Category.Functor.Diagonal.
Require Import Category.Functor.Construction.Product.
Require Import Category.Functor.Product.
Require Import Category.Functor.Hom.
Require Import Category.Instance.Fun.
Require Import Category.Instance.One.
Require Import Category.Instance.Zero.
Require Import Category.Instance.Sets.
Require Import Category.Structure.Wedge.Examples.

(** The functor [0 ∏ 0 ⟶ 0] factors through either projection,
    but there is no object at which it could be constant. *)
Example empty_separate : DummyFirst (@Fst _0 _0) * DummySecond (@Fst _0 _0).
Proof.
  split; exists Id[_0]; unshelve eexists;
    intros [[] y].
Qed.

Example empty_not_constant : DummyBoth (@Fst _0 _0) → False.
Proof. intros [[] e]. Qed.

Example dummy_constant {C D B : Category} (b : B) :
  DummyFirst (Δ[C ∏ D](b)) * DummySecond (Δ[C ∏ D](b)).
Proof. apply dummy_both_separate; exists b; reflexivity. Qed.

(** The three variables are all active: [(h,x) ↦ (h x, id_d)] for
    [h : X → A]. This combines both examples of §IX.4. *)
Local Abbreviation I := ((Sets^op ∏ Sets) ∏ Sets).
Local Abbreviation J := (Sets ∏ (Sets^op ∏ Sets)).

Definition evaluation_source : I ⟶ Sets :=
  let X := @Fst (Sets^op) Sets ◯ @Fst (Sets^op ∏ Sets) Sets in
  let Y := @Snd (Sets^op) Sets ◯ @Fst (Sets^op ∏ Sets) Sets in
  let A := @Snd (Sets^op ∏ Sets) Sets in
  (Hom Sets ◯ ((X ∏⟶ A) ◯ Diagonal_Product I)) :*: Y.

Definition identity_target : J ⟶ Sets :=
  @Product.Product J Sets Sets_Product_Monoidal (@Fst Sets (Sets^op ∏ Sets))
    (Hom Sets ◯ @Snd Sets (Sets^op ∏ Sets)).

Definition evaluation_identity :
  @MultiNatural Sets Sets Sets Sets evaluation_source identity_target.
Proof.
  unshelve refine (@Build_Extranatural Sets Sets Sets Sets
    evaluation_source identity_target (fun X A d =>
      {| morphism := fun hx => (eval_leg A X hx, @id Sets d) |}) _ _ _).
  - intros hx hy e; split; [exact (proper_morphism (eval_leg _ _) _ _ e)|reflexivity].
  - intros X d A B k [h x]; split; reflexivity.
  - intros A d X Y f [h x]; split; reflexivity.
  - intros A X d e g [h x]; split; reflexivity.
Defined.

Example evaluate_identity_true :
  extra_component evaluation_identity unit_setoid_object bool_setoid_object
    bool_setoid_object (pick_true, ttt) ≈ (true, @id Sets bool_setoid_object).
Proof. split; reflexivity. Qed.

Example evaluation_slice (X A d : Sets) (h : X ~> A) (x : X) :
  transform (extra_slice evaluation_identity X d) A (h,x) ≈ (h x, @id Sets d).
Proof. split; reflexivity. Qed.

Example ordinary_recovery (X d : Sets) :
  extra_transform (transform_extra (extra_slice evaluation_identity X d)) ≈
  extra_slice evaluation_identity X d.
Proof. apply transform_extra_roundtrip. Qed.

Example dinatural_recovery (A : Sets) :
  extra_dinatural _ _ (dinatural_extra _ _ (eval_dinatural A)) ≈ eval_dinatural A.
Proof. apply dinatural_extra_roundtrip. Qed.

(** Recover the two separate squares of an actual combined family and
    assemble the product square again, retaining the same components. *)
Section ProductSlot.
Context {C A A' D B : Category}.
Context {S : (C^op ∏ C) ∏ (A ∏ A') ⟶ B} {T : (A ∏ A') ∏ (D^op ∏ D) ⟶ B}.
Context (γ : Extranatural S T) (c : C) (d : D).

Example product_square (p q : A ∏ A') (f : p ~> q) :
  fmap[Partial_l T (d,d)] f ∘ extra_component γ c p d ≈
  extra_component γ c q d ∘ fmap[Partial_r S (c,c)] f.
Proof.
  pose (both := extra_natural_product (S:=S) (T:=T) c d
    (fun r => extra_component γ c r d)).
  assert (separate :
    @NaturalIn1 A A' B (Partial_r S (c,c)) (Partial_l T (d,d))
      (fun a b => extra_component γ c (a,b) d) *
    @NaturalIn2 A A' B (Partial_r S (c,c)) (Partial_l T (d,d))
      (fun a b => extra_component γ c (a,b) d)).
  { exact (fst both (extra_natural γ c d)). }
  exact (snd both separate p q f).
Qed.
End ProductSlot.
