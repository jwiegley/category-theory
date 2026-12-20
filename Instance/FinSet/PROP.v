Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Lists.List.
Require Import Stdlib.Vectors.Fin.
Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Functor.Bifunctor.
Require Import Category.Structure.Monoidal.
Require Import Category.Structure.Monoidal.Strict.
Require Import Category.Structure.Monoidal.Braided.
Require Import Category.Structure.Monoidal.Symmetric.
Require Import Category.Construction.PROP.
Require Import Category.Construction.PROP.Interp.
Require Import Category.Construction.PROP.StrictPROP.
Require Import Category.Instance.FinSet.
Require Import Category.Structure.Cocartesian.
Require Import Category.Instance.FinSet.Monoidal.
Local Open Scope nat_scope.

(** * FinSet as the PROP of finite-set functions *)

(* Fong and Spivak, Seven Sketches, Example 5.3, formula (5.4) and
   Exercise 5.5 (printed p. 150, PDF p. 162, arXiv:1803.05316v3).
   [FinSet_PROP] uses the coproduct-induced strict symmetric monoidal
   structure from [Instance/FinSet/Monoidal.v], and [FinSet_StrictPROP]
   witnesses that its names are exactly its objects.  The five named
   accessors below are projections of [prop_book_data], not a parallel
   implementation of the PROP operations.

   [FinSet_prop_tensor_left] and [FinSet_prop_tensor_right] prove (5.4)
   on both summands for arbitrary functions.  [Fin.L] and [Fin.R] are the
   canonical injections; [Fin.R b] contributes the output offset [b].
   The examples choose the exercise's unspecified functions and evaluate
   every input of their tensor, composite and selected symmetry.  Positions
   are zero-based here, while the book labels them from one. *)

Definition FinSet_PROP : PROP := {|
  prop_cat := FinSet;
  prop_strict := FinSet_StrictMonoidal;
  prop_symmetric := FinSet_SymmetricMonoidal;
  prop_monoidal_coherence := eq_refl;
  prop_of_nat := fun n => n;
  prop_unit_zero := eq_refl;
  prop_tensor_plus := fun _ _ => eq_refl
|}.
#[export] Instance FinSet_StrictPROP : @StrictPROP FinSet_PROP.
Proof.
  refine {| prop_of_nat_bijective := _ |}; intro x.
  refine {| unique_obj := x; unique_property := eq_refl; uniqueness := _ |}.
  intros n E; symmetry; exact E.
Defined.
Definition FinSet_prop_data := prop_book_data FinSet_PROP.
Definition FinSet_prop_hom (m n : nat) := @phom FinSet_prop_data m n.
Definition FinSet_prop_id (n : nat) := @pid FinSet_prop_data n.
Definition FinSet_prop_sym (m n : nat) := @psym FinSet_prop_data m n.
Definition FinSet_prop_comp {m n p} (f : FinSet_prop_hom m n) (g : FinSet_prop_hom n p) :=
  @pcomp FinSet_prop_data m n p f g.
Definition FinSet_prop_tensor {m m' n n'} (f : FinSet_prop_hom m m') (g : FinSet_prop_hom n n') :=
  @ptensor FinSet_prop_data m m' n n' f g.

(** Comparison with the coproduct vocabulary, and the book's two cases. *)
Lemma FinSet_prop_tensor_is_cover {a b c d : nat} (f : Fin.t a -> Fin.t b) (g : Fin.t c -> Fin.t d) :
  FinSet_prop_tensor f g ≈[FinSet] @cover FinSet FinSet_Cocartesian a b c d f g.
Proof. intros i; reflexivity. Qed.
Lemma FinSet_prop_tensor_left {a b c d : nat} (f : Fin.t a -> Fin.t b) (g : Fin.t c -> Fin.t d) (i : Fin.t a) :
  FinSet_prop_tensor f g (Fin.L c i) = Fin.L d (f i).
Proof.
  transitivity (@cover FinSet FinSet_Cocartesian a b c d f g (Fin.L c i)).
  - exact (FinSet_prop_tensor_is_cover f g (Fin.L c i)).
  - exact (@cover_inl FinSet FinSet_Cocartesian a b c d f g i).
Qed.
Lemma FinSet_prop_tensor_right {a b c d : nat} (f : Fin.t a -> Fin.t b) (g : Fin.t c -> Fin.t d) (i : Fin.t c) :
  FinSet_prop_tensor f g (Fin.R a i) = Fin.R b (g i).
Proof.
  transitivity (@cover FinSet FinSet_Cocartesian a b c d f g (Fin.R a i)).
  - exact (FinSet_prop_tensor_is_cover f g (Fin.R a i)).
  - exact (@cover_inr FinSet FinSet_Cocartesian a b c d f g i).
Qed.
Lemma FinSet_prop_sym_is_paws (a b : nat) : FinSet_prop_sym a b ≈[FinSet] @paws FinSet FinSet_Cocartesian a b.
Proof. intros i; reflexivity. Qed.

(** Exercise 5.5: choose [f : 3 → 2] with positions [0,1,0], and
    [g : 2 → 4] with positions [2,0]. *)
Import ListNotations.
Definition finset_ex55_f (i : Fin.t 3) : Fin.t 2 :=
  match finset_position i with 1 => Fin.FS Fin.F1 | _ => Fin.F1 end.
Definition finset_ex55_g (i : Fin.t 2) : Fin.t 4 :=
  match finset_position i with 0 => Fin.FS (Fin.FS Fin.F1) | _ => Fin.F1 end.
Definition finset_ex55_tensor : Fin.t 5 -> Fin.t 6 := FinSet_prop_tensor finset_ex55_f finset_ex55_g.
Definition finset_ex55_comp : Fin.t 3 -> Fin.t 4 := FinSet_prop_comp finset_ex55_f finset_ex55_g.
Definition finset_ex55_sym : Fin.t 5 -> Fin.t 5 := FinSet_prop_sym 2 3.
Example finset_ex55_f_values :
  [finset_position (finset_ex55_f Fin.F1);
   finset_position (finset_ex55_f (Fin.FS Fin.F1));
   finset_position (finset_ex55_f (Fin.FS (Fin.FS Fin.F1)))] = [0;1;0] := eq_refl.
Example finset_ex55_g_values :
  [finset_position (finset_ex55_g Fin.F1);
   finset_position (finset_ex55_g (Fin.FS Fin.F1))] = [2;0] := eq_refl.
Example finset_ex55_tensor_values :
  [finset_position (finset_ex55_tensor Fin.F1);
   finset_position (finset_ex55_tensor (Fin.FS Fin.F1));
   finset_position (finset_ex55_tensor (Fin.FS (Fin.FS Fin.F1)));
   finset_position (finset_ex55_tensor (Fin.FS (Fin.FS (Fin.FS Fin.F1))));
   finset_position (finset_ex55_tensor (Fin.FS (Fin.FS (Fin.FS (Fin.FS Fin.F1)))))]
  = [0;1;0;4;2] := eq_refl.
Example finset_ex55_comp_values :
  [finset_position (finset_ex55_comp Fin.F1);
   finset_position (finset_ex55_comp (Fin.FS Fin.F1));
   finset_position (finset_ex55_comp (Fin.FS (Fin.FS Fin.F1)))] = [2;0;2] := eq_refl.
Example finset_ex55_id_values :
  [finset_position (FinSet_prop_id 3 Fin.F1);
   finset_position (FinSet_prop_id 3 (Fin.FS Fin.F1));
   finset_position (FinSet_prop_id 3 (Fin.FS (Fin.FS Fin.F1)))] = [0;1;2] := eq_refl.
Example finset_ex55_sym_values :
  [finset_position (finset_ex55_sym Fin.F1);
   finset_position (finset_ex55_sym (Fin.FS Fin.F1));
   finset_position (finset_ex55_sym (Fin.FS (Fin.FS Fin.F1)));
   finset_position (finset_ex55_sym (Fin.FS (Fin.FS (Fin.FS Fin.F1))));
   finset_position (finset_ex55_sym (Fin.FS (Fin.FS (Fin.FS (Fin.FS Fin.F1)))))]
  = [3;4;0;1;2] := eq_refl.
