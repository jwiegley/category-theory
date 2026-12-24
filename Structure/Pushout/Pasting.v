Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Construction.Opposite.
Require Import Category.Theory.Morphisms.Stability.
Require Export Category.Theory.Morphisms.CokernelPair.

(** Pasting with specified legs: the two squares share an actual edge. *)
Section Pasting.
Context {C : Category} {a b c y : C}.
Context {k : b ~> a} {h : c ~> b} {m : c ~> y}.
Context {Q : C} {q1 : b ~> Q} {q2 : y ~> Q}.
Context {P : C} {p1 : a ~> P} {p2 : Q ~> P}.

Lemma pushout_paste (HQ : IsPushoutSquare h m Q q1 q2)
  (HP : IsPushoutSquare k q1 P p1 p2) :
  IsPushoutSquare (k ∘ h) m P p1 (p2 ∘ q2).
Proof. exact (@pullback_paste (C^op) a b c y k h m Q q1 q2 P p1 p2 HQ HP). Qed.

Lemma pushout_unpaste (HQ : IsPushoutSquare h m Q q1 q2)
  (Hcomm : p1 ∘ k ≈ p2 ∘ q1)
  (HO : IsPushoutSquare (k ∘ h) m P p1 (p2 ∘ q2)) :
  IsPushoutSquare k q1 P p1 p2.
Proof. exact (@pullback_unpaste (C^op) a b c y k h m Q q1 q2 P p1 p2 HQ Hcomm HO). Qed.
End Pasting.
