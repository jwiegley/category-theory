Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Instance.Bool.
Require Import Category.Instance.Two.
Require Import Category.Instance.Two.Monoidal.
Require Import Category.Structure.Lattice.
Require Import Category.Structure.BooleanAlgebra.Closed.
Require Import Category.Structure.Cartesian.Closed.
Require Import Category.Structure.Thin.Closed.

(** * The walking arrow as a cartesian closed category

    [Two_Boolean] has carrier [bool]; the objects and arrows of [_2] are
    [TwoObj] and [TwoHom]. Interpret the Boolean exponential in these
    coordinates, keeping the walking arrow's existing products. *)
Definition two_truth (a : TwoObj) : bool := match a with TwoX => false | TwoY => true end.
Definition two_of_truth (v : bool) : TwoObj := if v then TwoY else TwoX.

Lemma two_hom_order (a b : TwoObj) :
  TwoHom a b ↔ lattice_le Two_Boolean (two_truth a) (two_truth b).
Proof.
  destruct a, b; split.
  - intros _; reflexivity.
  - intros _; exact TwoIdX.
  - intros _; reflexivity.
  - intros _; exact TwoXY.
  - intro f; contradiction (TwoHom_Y_X_absurd f).
  - intro h; discriminate h.
  - intros _; reflexivity.
  - intros _; exact TwoIdY.
Defined.

Lemma two_truth_meet (a b : TwoObj) :
  two_truth (two_meet a b) = sl_meet Two_Boolean (two_truth a) (two_truth b).
Proof. now destruct a. Qed.

Definition two_impl (a b : TwoObj) : TwoObj :=
  two_of_truth (boolean_impl Two_Boolean (two_truth a) (two_truth b)).

Lemma two_truth_impl (a b : TwoObj) :
  two_truth (two_impl a b) = boolean_impl Two_Boolean (two_truth a) (two_truth b).
Proof. unfold two_impl; now destruct (boolean_impl _ _ _). Qed.

Definition two_transposition (x a b : TwoObj) :
  TwoHom (two_meet x a) b ↔ TwoHom x (two_impl a b).
Proof.
  destruct (two_hom_order (two_meet x a) b) as [l l']; rewrite two_truth_meet in l, l'.
  destruct (two_hom_order x (two_impl a b)) as [r r']; rewrite two_truth_impl in r, r'.
  split; intro h.
  - apply r', boolean_curry, l, h.
  - apply l', boolean_uncurry, r, h.
Defined.

#[export] Instance Two_Closed : @Closed _2 Two_Cartesian :=
  thin_closed_of_transposition (P := Two_Cartesian) (@Two_thin) two_impl
    (fun x a b => fst (two_transposition x a b)) (fun x a b => snd (two_transposition x a b)).
