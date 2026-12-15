Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Dinatural.
Require Import Category.Functor.Diagonal.
Require Import Category.Functor.Hom.
Require Import Category.Structure.Terminal.
Require Import Category.Structure.Wedge.Examples.
Require Import Category.Instance.One.
Require Import Category.Instance.Two.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Fun.

(** * Dinaturals do not compose (Mac Lane §IX.4, Exercise 5)

    The identities give [1 ⇒ Hom] on the walking arrow. Colour each
    endomorphism by its object. The cowedge condition for [TwoXY]
    quantifies over arrows back from [TwoY] to [TwoX], so it is vacuous.
    But a dinatural between constant functors must have equivalent
    components at the two ends of [TwoXY]. *)
Local Abbreviation Point := (@terminal_obj Sets Sets_Terminal).

Definition endomorphism_colour : @Dinatural _2 Sets (Hom _2) (@Diagonal Sets _ bool_setoid_object).
Proof.
  unshelve refine (@Build_Dinatural _2 Sets (Hom _2) (@Diagonal Sets _ bool_setoid_object)
    (fun x => {| morphism := fun _ => match x with TwoX => false | TwoY => true end |}) _).
  - intros x y f g; destruct f; try reflexivity.
    destruct (TwoHom_Y_X_absurd g).
Defined.

Theorem no_dinatural_composite :
  (∀ γ : @Dinatural _2 Sets (Δ(Point)) (@Diagonal Sets _ bool_setoid_object),
    (∀ x, ditransform[γ] (x:=x) ≈
      ditransform[endomorphism_colour] (x:=x) ∘
      ditransform[identity_dinatural _2] (x:=x)) → False).
Proof.
  intros γ e.
  pose proof (@dinaturality _ _ _ _ γ TwoX TwoY TwoXY ttt) as h.
  change (ditransform[γ] (x:=TwoY) ttt ≈ ditransform[γ] (x:=TwoX) ttt) in h.
  rewrite (e TwoY ttt), (e TwoX ttt) in h.
  discriminate.
Qed.
