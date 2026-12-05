Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Morphisms.
Require Import Category.Theory.Isomorphism.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Additive.
Require Import Category.Structure.Abelian.
Require Import Category.Structure.Abelian.Exact.
Require Import Category.Structure.Abelian.Member.Lift.

(** * Transporting exactness along a commuting ladder of isomorphisms *)
Section Transport.
Context {C : Category} {A : Abelian C}.

Lemma exact_at_transport_iso {a b c a' b' c' : C}
  {f : a ~> b} {g : b ~> c} {f' : a' ~> b'} {g' : b' ~> c'}
  (i : a ≅ a') (j : b ≅ b') (k : c ≅ c')
  (P : f' ∘ to i ≈ to j ∘ f) (Q : g' ∘ to j ≈ to k ∘ g) (E : ExactAt f g) : ExactAt f' g'.
Proof.
  destruct (fst (exact_at_local_lift f g) E) as [Z L].
  apply (snd (exact_at_local_lift _ _)); split.
  - apply (@epic C _ _ _ (iso_to_epic i)).
    rewrite <- comp_assoc, P, comp_assoc, Q, <- comp_assoc, Z, zero_mor_left, zero_mor_right. reflexivity.
  - intros t y H. assert (F : g ∘ (from j ∘ y) ≈ zero_mor).
    { apply (@monic C _ _ _ (iso_to_monic k)).
      rewrite comp_assoc, <- Q, <- comp_assoc, (comp_assoc (to j)), iso_to_from, id_left, H, zero_mor_left. reflexivity. }
    destruct (L t _ F) as [s [e [x [V D]]]]. exists s, e, (to i ∘ x). split; [exact V |].
    rewrite comp_assoc, P, <- comp_assoc, D, !comp_assoc, iso_to_from, id_left. reflexivity.
Qed.

Lemma short_exact_transport_iso {a b c a' b' c' : C}
  {f : a ~> b} {g : b ~> c} {f' : a' ~> b'} {g' : b' ~> c'}
  (i : a ≅ a') (j : b ≅ b') (k : c ≅ c')
  (P : f' ∘ to i ≈ to j ∘ f) (Q : g' ∘ to j ≈ to k ∘ g) (E : ShortExact f g) : ShortExact f' g'.
Proof.
  destruct E as [L [M R]]. split; [| split].
  - refine (exact_at_transport_iso iso_id i j _ P L).
    etransitivity; [apply zero_mor_right | symmetry; apply zero_mor_left].
  - exact (exact_at_transport_iso i j k P Q M).
  - refine (exact_at_transport_iso j k iso_id Q _ R).
    etransitivity; [apply zero_mor_right | symmetry; apply zero_mor_left].
Qed.
End Transport.
