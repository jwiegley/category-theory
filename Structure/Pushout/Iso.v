Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Morphisms.
Require Import Category.Theory.Isomorphism.
Require Import Category.Construction.Opposite.
Require Import Category.Structure.Pullback.
Require Import Category.Structure.Pushout.

(** Seven Sketches, Example 6.23. A commuting square with invertible
    verticals is already a pushout. Keeping the bottom arrow explicit
    lets the identity case use [f] itself, not a composite with units. *)
Section IsoSquare.
Context {C : Category} {a x a' x' : C} (f : a ~> x)
        (i : a ≅ a') (j : x ≅ x').

Definition iso_square_ump (h : a' ~> x') (E : to j ∘ f ≈ h ∘ to i)
  (Q : C) (k : x ~> Q) (l : a' ~> Q) (H : k ∘ f ≈ l ∘ to i) :
  ∃! u : x' ~> Q, u ∘ to j ≈ k ∧ u ∘ h ≈ l.
Proof.
  refine (Build_Unique _ _ _ (k ∘ from j) _ _).
  - split.
    + rewrite <- comp_assoc, iso_from_to. cat.
    + apply (@epic C a a' (to i) (iso_to_epic i) Q).
      rewrite <- comp_assoc, <- E, comp_assoc, <- (comp_assoc k), iso_from_to.
      cat.
  - intros u [Hu _]. rewrite <- Hu, <- comp_assoc, iso_to_from. cat.
Defined.

Definition iso_square_pushout (h : a' ~> x') (E : to j ∘ f ≈ h ∘ to i) :
  IsPushout f (to i) :=
  @Build_Pullback (C^op) x a' a f (to i) x' (to j) h E (iso_square_ump h E).

Definition iso_is_pushout : IsPushout f (to i).
Proof using Type j.
  refine (iso_square_pushout (to j ∘ f ∘ from i) _).
  rewrite <- comp_assoc, iso_from_to. cat.
Defined.

Example iso_pushout_apex : pushout_apex iso_is_pushout = x' := eq_refl.

Lemma iso_pushout_legs :
  pushout_in1 iso_is_pushout ≈ to j ∧
  pushout_in2 iso_is_pushout ≈ to j ∘ f ∘ from i.
Proof. split; reflexivity. Qed.
End IsoSquare.

Definition iso_is_pullback {C : Category} {a x a' x' : C}
  (f : x ~> a) (i : a ≅ a') (j : x ≅ x') : Pullback f (from i) :=
  @iso_is_pushout (C^op) a x a' x' f (Isomorphism_Opposite i) (Isomorphism_Opposite j).

Definition pushout_along_id {C : Category} {a x : C} (f : a ~> x) :
  IsPushout f id.
Proof. refine (iso_square_pushout f iso_id iso_id f _). simpl; cat. Defined.

(** Compare a chosen pushout with the identity square. *)
Lemma pushout_along_id_inverse {C : Category} {a x : C} {f : a ~> x}
  (P : IsPushout f id) (m : pushout_apex P ~> x)
  (H1 : m ∘ pushout_in1 P ≈ id) (H2 : m ∘ pushout_in2 P ≈ f) :
  pushout_in1 P ∘ m ≈ id.
Proof.
  apply (pushout_med_eq P (pushout_commutes P)).
  - rewrite <- comp_assoc, H1. cat.
  - rewrite <- comp_assoc, H2, (pushout_commutes P). cat.
  - cat.
  - cat.
Qed.
