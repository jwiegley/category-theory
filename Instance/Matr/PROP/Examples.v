Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Instance.Sets.Propositional.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Preadditive.
Require Import Category.Structure.Biproduct.
Require Import Category.Structure.Semiadditive.
Require Import Category.Theory.Algebra.Rig.
Require Import Category.Instance.Matr.
Require Import Category.Construction.PROP.StrictPROP.
Require Import Category.Instance.Matr.PROP.
Require Import Stdlib.Lists.List.
Import ListNotations.
Local Open Scope nat_scope.

(** Exercise 5.51. Read all entries of the actual PROP tensor, including
    the identity casts of [ptensor]. *)
Definition exercise_A : Matrix Nat_Rig 2 3 := fun i j =>
  match proj1_sig (Fin.to_nat i), proj1_sig (Fin.to_nat j) with
  | 0, 0 => 3 | 0, 1 => 3 | 0, _ => 1
  | _, 0 => 2 | _, 1 => 0 | _, _ => 4
  end.
Definition exercise_B : Matrix Nat_Rig 1 4 := fun _ j =>
  match proj1_sig (Fin.to_nat j) with 0 => 2 | 1 => 5 | 2 => 6 | _ => 1 end.

Fixpoint read_entries {A : Type} (n : nat) : (Fin.t n → A) → list A :=
  match n with
  | 0 => fun _ => []
  | S m => fun f => f Fin.F1 :: read_entries m (fun i => f (Fin.FS i))
  end.

Definition exercise_sum : Matrix Nat_Rig 3 7 :=
  @ptensor (prop_book_data (Mat_PROP Nat_Rig)) 2 3 1 4 exercise_A exercise_B.

Example exercise_5_51 : read_entries 3 (fun i => read_entries 7 (exercise_sum i)) =
  [[3;3;1;0;0;0;0]; [2;0;4;0;0;0;0]; [0;0;0;2;5;6;1]] := eq_refl.

(** The middle dimension two. In the endomorphism rig multiplication
    is composition, so the copair entries come first in the book's row
    convention. This compares a single product, not a functor choosing
    biproducts at all arities. *)
Section Binary.
Context {C : Category} `{Z : @ZeroObject C} `{P : @Preadditive C}
        `{LP : @LocallyPropositional C} (x : C) (B : Biproduct x x).
Local Abbreviation R := (EndRig P x).

Definition binary_row (u v : x ~> x) : Matrix R 1 2 := fun _ j =>
  if Fin.eq_dec j Fin.F1 then u else v.
Definition binary_column (f g : x ~> x) : Matrix R 2 1 := fun i _ =>
  if Fin.eq_dec i Fin.F1 then f else g.

Lemma Mat_bi_copair_pair (u v f g : x ~> x) :
  (@compose (Mat R) 1 2 1 (binary_column f g) (binary_row u v)) Fin.F1 Fin.F1
    ≈ bi_copair B u v ∘ bi_pair B f g.
Proof.
  etransitivity; [|symmetry; apply bi_copair_pair].
  change (padd (u ∘ f) (padd (v ∘ g) pzero) ≈ padd (u ∘ f) (v ∘ g)).
  apply padd_respects; [reflexivity | apply padd_zero_right].
Qed.
End Binary.
