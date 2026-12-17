Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Construction.Product.
Require Import Category.Construction.Opposite.
Require Import Category.Functor.Diagonal.
Require Import Category.Instance.Fun.
Require Import Category.Instance.Parallel.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.End.
Require Import Category.Instance.Sets.Coend.
Require Import Category.Structure.Coend.
Require Import Category.Structure.End.Functorial.

(** Two different constant integrands on a shape with nonidentity
    arrows. The first map picks false, and the second flips it. *)
Local Abbreviation P := (Parallel^op ∏ Parallel)%category.
Local Abbreviation A := (@Diagonal Sets P unit_setoid_object).
Local Abbreviation B := (@Diagonal Sets P bool_setoid_object).
Definition flip_bool : bool_setoid_object ~{Sets}~> bool_setoid_object.
Proof.
  unshelve notypeclasses refine {| morphism := negb |}.
  intros b b' e; change (b = b') in e; now destruct e.
Defined.
Local Abbreviation pick := (fmap[@Diagonal Sets P] pick_false).
Local Abbreviation flip := (fmap[@Diagonal Sets P] flip_bool).
Definition ends_581 : [P, Sets] ⟶ Sets := EndFunctor Parallel Sets Sets_End.
Definition coends_581 : [P, Sets] ⟶ Sets := CoendFunctor Parallel Sets SetsCoend.
Definition unit_family : end_family A := ((fun _ => ttt); fun _ _ _ => eq_refl).

Example ends_composite_at_Y :
  end_projection B ParY (fmap[ends_581] (nat_compose flip pick) unit_family) = true.
Proof.
  exact (end_fmap_leg (nat_compose flip pick) (Sets_End A) (Sets_End B) ParY unit_family).
Qed.

Definition forget_arity : coend_obj (SetsCoend B) ~{Sets}~> bool_setoid_object.
Proof.
  refine (coend_med (SetsCoend B) bool_setoid_object (fun _ => id) _).
  intros x y f b; reflexivity.
Defined.

Lemma forget_arity_inj (x : Parallel) (b : bool) :
  forget_arity (@coend_inj _ _ B (SetsCoend B) x b) = b.
Proof.
  unfold forget_arity.
  exact (coend_med_inj (SetsCoend B) bool_setoid_object (fun _ => id) _ x b).
Qed.

Example coends_composite_at_X :
  forget_arity (fmap[coends_581] (nat_compose flip pick)
    (@coend_inj _ _ A (SetsCoend A) ParX ttt)) = true.
Proof.
  transitivity (forget_arity (@coend_inj _ _ B (SetsCoend B) ParX true)).
  - apply (proper_morphism forget_arity).
    exact (coend_fmap_inj (nat_compose flip pick) (SetsCoend A) (SetsCoend B) ParX ttt).
  - apply forget_arity_inj.
Qed.

Example coends_detect_flip :
  fmap[coends_581] (nat_compose flip pick) ≈ fmap[coends_581] pick → False.
Proof.
  intro e; pose proof (proper_morphism forget_arity _ _
    (e (@coend_inj _ _ A (SetsCoend A) ParX ttt))) as h.
  assert (pick_decodes : forget_arity (fmap[coends_581] pick
    (@coend_inj _ _ A (SetsCoend A) ParX ttt)) = false).
  { transitivity (forget_arity (@coend_inj _ _ B (SetsCoend B) ParX false)).
    - apply (proper_morphism forget_arity).
      exact (coend_fmap_inj pick (SetsCoend A) (SetsCoend B) ParX ttt).
    - apply forget_arity_inj. }
  rewrite coends_composite_at_X, pick_decodes in h; discriminate.
Qed.
