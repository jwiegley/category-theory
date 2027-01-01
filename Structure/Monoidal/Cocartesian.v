Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Functor.Bifunctor.
Require Import Category.Construction.Opposite.
Require Import Category.Construction.Opposite.Monoidal.
Require Import Category.Structure.Cartesian.
Require Import Category.Structure.Cocartesian.
Require Import Category.Structure.Terminal.
Require Import Category.Structure.Initial.
Require Import Category.Structure.Monoidal.
Require Import Category.Structure.Monoidal.Braided.
Require Import Category.Structure.Monoidal.Symmetric.
Require Import Category.Structure.Monoidal.Internal.Product.

(** * Finite coproducts give a symmetric monoidal structure

    Mac Lane, Categories for the Working Mathematician, §VII.1;
    Fong and Spivak, Seven Sketches, Exercise 6.18; Riehl, Category
    Theory in Context, §E.2. Products in the opposite category supply
    the coherence laws. Taking the opposite again returns to [C] by
    conversion: neither the tensor nor its unit requires transport.
    As with [Cartesian_Monoidal], callers choose this structure explicitly;
    a category may support both tensors. *)
Section CocartesianIsMonoidal.
  Context {C : Category} `{S : @Cocartesian C} `{Z : @Initial C}.

  Definition Cocartesian_Monoidal : @Monoidal C :=
    @Monoidal_op (C^op) (@CC_Monoidal (C^op) S Z).

  Definition Cocartesian_BraidedMonoidal : @BraidedMonoidal C :=
    @Braided_op (C^op) (@CC_BraidedMonoidal (C^op) S Z).

  Definition Cocartesian_SymmetricMonoidal : @SymmetricMonoidal C :=
    @Symmetric_op (C^op) (@CC_SymmetricMonoidal (C^op) S Z).

  Lemma cocartesian_tensor_map {a b c d : C} (f : a ~> b) (g : c ~> d) :
    @bimap C C C (@tensor C Cocartesian_Monoidal) a b c d f g ≈[C]
    @cover C S a b c d f g.
  Proof. reflexivity. Qed.

  Lemma cocartesian_unit_left (x : C) :
    to (@unit_left C Cocartesian_Monoidal x) ≈[C] to (@coprod_zero_l C S Z x).
  Proof. reflexivity. Qed.

  Lemma cocartesian_unit_right (x : C) :
    to (@unit_right C Cocartesian_Monoidal x) ≈[C] to (@coprod_zero_r C S Z x).
  Proof. reflexivity. Qed.

  Lemma cocartesian_associator (x y z : C) :
    to (@tensor_assoc C Cocartesian_Monoidal x y z) ≈[C] to (@coprod_assoc C S x y z).
  Proof. reflexivity. Qed.

  Lemma cocartesian_braid (x y : C) :
    @braid C Cocartesian_BraidedMonoidal x y ≈[C] to (@coprod_comm C S x y).
  Proof. reflexivity. Qed.
End CocartesianIsMonoidal.
