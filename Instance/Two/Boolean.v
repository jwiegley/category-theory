Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Structure.Terminal.
Require Import Category.Structure.Initial.
Require Import Category.Structure.Cartesian.
Require Import Category.Structure.Cocartesian.
Require Import Category.Instance.Two.
Require Import Category.Instance.Two.Monoidal.
Require Import Category.Instance.Two.Closed.
Require Category.Theory.Equivalence.Strict.

(** * The two truth values (Seven Sketches, Exercise 1.7 and Example 1.88)

    In [_2] the objects are literally the two endpoints. [Props] instead
    orders all propositions by implication. Reducing each proposition to
    [True] or [False] up to logical equivalence requires excluded middle;
    turning those equivalences into object equalities also calls for
    propositional extensionality. Neither principle is needed here. *)

(** Reuse the bottom object from the walking-arrow example for strict
    equivalences. There it is a witness, not a registered instance. *)
#[export] Instance Two_Initial : @Initial _2 :=
  Category.Theory.Equivalence.Strict.Two_Initial.

Example two_bottom : @initial_obj _2 _ = TwoX := eq_refl.

Definition two_join (x y : TwoObj) : TwoObj :=
  match x with TwoX => y | TwoY => TwoY end.

Definition two_inl (x y : TwoObj) : TwoHom x (two_join x y).
Proof. destruct x; [exact (@zero _2 Two_Initial y) | exact TwoIdY]. Defined.

Definition two_inr (x y : TwoObj) : TwoHom y (two_join x y).
Proof. destruct x; [exact (@id _2 y) | exact (two_one y)]. Defined.

Definition two_merge (z x y : TwoObj) (f : TwoHom x z) (g : TwoHom y z) :
  TwoHom (two_join x y) z.
Proof. destruct x; [exact g | exact f]. Defined.

#[export] Program Instance Two_Cocartesian : @Cocartesian _2 := {|
  product_obj := two_join;
  fork := two_merge;
  exl := two_inl;
  exr := two_inr
|}.
Next Obligation. split; intros; try split; apply two_thin. Qed.

Lemma two_join_idempotent (x : TwoObj) : two_join x x = x.
Proof. now destruct x. Qed.

Lemma two_meet_idempotent (x : TwoObj) : two_meet x x = x.
Proof. now destruct x. Qed.

(** Exercise 1.7, in the order asked. *)
Example two_join_true_false : @Coprod _2 _ TwoY TwoX = TwoY := eq_refl.
Example two_join_false_true : @Coprod _2 _ TwoX TwoY = TwoY := eq_refl.
Example two_join_true_true : @Coprod _2 _ TwoY TwoY = TwoY := eq_refl.
Example two_join_false_false : @Coprod _2 _ TwoX TwoX = TwoX := eq_refl.

(** Example 1.88, with the same coordinates as the exponential. *)
Lemma two_truth_roundtrip (x : TwoObj) : two_of_truth (two_truth x) = x.
Proof. now destruct x. Qed.

Lemma two_of_truth_roundtrip (b : bool) : two_truth (two_of_truth b) = b.
Proof. now destruct b. Qed.

Lemma two_meet_andb (x y : TwoObj) :
  two_truth (two_meet x y) = andb (two_truth x) (two_truth y).
Proof. exact (two_truth_meet x y). Qed.

Lemma two_join_orb (x y : TwoObj) :
  two_truth (two_join x y) = orb (two_truth x) (two_truth y).
Proof. now destruct x. Qed.
