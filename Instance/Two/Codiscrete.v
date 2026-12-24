Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Structure.Terminal.
Require Import Category.Structure.Initial.
Require Import Category.Instance.Two.Discrete.
Require Import Category.Instance.Discrete.Reconstruct.

(** Seven Sketches, Exercise 6.3. Keep the same two objects as in the
    discrete example, but put a unique arrow between every ordered pair. *)
Definition Two_Codiscrete := Indiscrete TwoDObj.

Definition indiscrete_is_initial {A : Type} (a : A) :
  @IsInitialObj (Indiscrete A) a.
Proof.
  intro x. refine {| unique_obj := tt; unique_property := I |}.
  intros [] _. reflexivity.
Defined.

Definition TwoDX_initial : @IsInitialObj Two_Codiscrete TwoDX :=
  indiscrete_is_initial TwoDX.
Definition TwoDY_initial : @IsInitialObj Two_Codiscrete TwoDY :=
  indiscrete_is_initial TwoDY.
