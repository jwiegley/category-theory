Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Construction.Ses.Ladder.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Additive.
Require Import Category.Structure.Abelian.
Require Import Category.Structure.Abelian.Exact.
Require Export Category.Structure.Abelian.NineLemma.Direct.
Require Export Category.Structure.Abelian.NineLemma.Snake.
Require Export Category.Structure.Abelian.Composite.

(** * The nine lemma (Mac Lane, CWM, §VIII.4, Exercise 5)

    The rows below are the three component pairs of [u,v]; their
    columns are already short exact by membership in [Ses A]. The
    middle implication requires the composite to be zero. See also
    nLab, “3x3 lemma”, for this distinction. The direct chases and
    the three deductions from the snake lemma have the same interface. *)
Theorem nine_lemma {C : Category} {A : Abelian C} {X Y Z : Ses A}
  (u : X ~{Ses A}~> Y) (v : Y ~{Ses A}~> Z) :
  let top := ShortExact (ses_left_map u) (ses_left_map v) in
  let mid := ShortExact (ses_middle_map u) (ses_middle_map v) in
  let bot := ShortExact (ses_right_map u) (ses_right_map v) in
  (mid → bot → top) ∧ (top → mid → bot) ∧
  (top → bot → ses_middle_map v ∘ ses_middle_map u ≈ zero_mor → mid).
Proof. exact (nine_top_direct u v, (nine_bottom_direct u v, nine_middle_direct u v)). Qed.
