Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Additive.
Require Import Category.Structure.AbCategory.
Require Import Category.Structure.Kernel.
Require Import Category.Structure.Abelian.
Require Import Category.Structure.Biproduct.Cartesian.
Require Import Category.Structure.Equalizer.Difference.
Require Import Category.Structure.Limit.Finite.

(** * Finite limits and colimits in abelian categories

    Mac Lane, CWM, §VIII.3. Biproducts give the binary products and
    coproducts, and the zero object supplies the nullary ones. A kernel
    of the difference equalizes a parallel pair; dually a cokernel of
    the difference coequalizes it. Normality is not needed here: each
    construction uses just the corresponding choices on an additive
    category. *)

Section AdditiveLimits.
Context {C : Category} (A : @Additive C).
Let Z := @additive_zero C A.
Let B := @additive_biproducts C A.

Definition additive_finitely_complete (K : @HasKernels C Z) :
  @FinitelyComplete C :=
  @finitely_complete_from_generators C
    (@zero_terminal C Z) (@biproduct_Cartesian C Z B)
    (@equalizers_from_kernels C (Additive_AbEnriched A) Z K).

Definition additive_finitely_cocomplete (K : @HasCokernels C Z) :
  @FinitelyCocomplete C :=
  @finitely_cocomplete_from_generators C
    (@zero_initial C Z) (@biproduct_Cocartesian C Z B)
    (@coequalizers_from_cokernels C (Additive_AbEnriched A) Z K).

End AdditiveLimits.

Definition abelian_finitely_complete {C : Category} (A : Abelian C) :
  @FinitelyComplete C :=
  additive_finitely_complete (@abelian_additive C A) (@abelian_kernels C A).

Definition abelian_finitely_cocomplete {C : Category} (A : Abelian C) :
  @FinitelyCocomplete C :=
  additive_finitely_cocomplete (@abelian_additive C A) (@abelian_cokernels C A).
