Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Functor.Structure.Monoidal.
Require Import Category.Functor.Structure.Monoidal.Braided.
Require Import Category.Structure.Cocartesian.
Require Import Category.Structure.Initial.
Require Import Category.Structure.Terminal.
Require Import Category.Structure.Pushout.
Require Import Category.Structure.Monoidal.Symmetric.
Require Import Category.Structure.Monoidal.Hypergraph.
Require Import Category.Structure.Monoidal.Internal.Product.
Require Import Category.Structure.Limit.Finite.
Require Import Category.Theory.Algebra.SpecialCommutativeFrobenius.
Require Import Category.Construction.Cospan.HypergraphInstance.
Require Import Category.Construction.DecoratedCospan.
Require Import Category.Construction.DecoratedCospan.Category.
Require Import Category.Construction.DecoratedCospan.Symmetric.
Require Import Category.Construction.DecoratedCospan.Monoidal.
Require Import Category.Construction.DecoratedCospan.Braided.
Require Import Category.Construction.DecoratedCospan.Hypergraph.
Require Import Category.Construction.Cospan.BlackBox.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Cartesian.
Require Import Category.Instance.FinSet.
Require Import Category.Instance.FinSet.Pushout.
Require Import Category.Instance.FinSet.Monoidal.
Require Import Category.Instance.FinSet.Colimit.

(** #872: canonical instances and the four lifted supply maps. *)
Section Consumer.
Context {C : Category} (HP : HasPushouts C).
Context `{H_Coc : @Cocartesian C} `{H_Ini : @Initial C}.
Context {D : Category} `{SD : @SymmetricMonoidal D} {F : C ⟶ D}.
Context (S : @SymmetricLaxMonoidalFunctor C D Coproduct_SymmetricMonoidal SD F).
Local Abbreviation LM := (@braided_is_lax _ _ _ _ _ S).
Local Abbreviation E := (empty_decoration LM).
Local Abbreviation DC := (DecoratedCospanCat HP LM E decoration_merge).
Local Abbreviation SM := (DecoratedCospan_SymmetricMonoidal HP LM E decoration_merge).
Definition hg : @Hypergraph DC SM := DecoratedCospan_Hypergraph HP S.
Definition forget := forget_decoration HP LM E decoration_merge.
Example check_category : DecCospan_Coherent HP LM E decoration_merge := ltac:(typeclasses eauto).
Example check_tensor : DecCospan_Bifunctor_Coherent HP LM E decoration_merge := ltac:(typeclasses eauto).
Example check_monoidal : DecCospan_Monoidal_Coherent HP LM E decoration_merge := ltac:(typeclasses eauto).
Example check_braid : DecCospan_Braided_Coherent HP LM E decoration_merge := ltac:(typeclasses eauto).
Example check_symmetry : DecCospan_Symmetric_Coherent HP LM E decoration_merge := ltac:(typeclasses eauto).
Example check_supply : DecCospan_Hypergraph_Coherent HP S := ltac:(typeclasses eauto).
Local Abbreviation supply X := (@scfa _ _ hg X).
Local Abbreviation plain X := (@scfa _ _ (Cospan_Hypergraph HP) X).
Example mu_transport (X : C) : scfa_mu (supply X) ≈ decorate_empty LM (scfa_mu (plain X)).
Proof. reflexivity. Qed.
Example eta_transport (X : C) : scfa_eta (supply X) ≈ decorate_empty LM (scfa_eta (plain X)).
Proof. reflexivity. Qed.
Example delta_transport (X : C) : scfa_delta (supply X) ≈ decorate_empty LM (scfa_delta (plain X)).
Proof. reflexivity. Qed.
Example epsilon_transport (X : C) : scfa_epsilon (supply X) ≈ decorate_empty LM (scfa_epsilon (plain X)).
Proof. reflexivity. Qed.
End Consumer.

(** Both concrete witnesses are checked by make print-assumptions. *)
Definition FinSetIdentityHypergraph :=
  DecoratedCospan_Hypergraph FinSet_HasPushouts
    (@Id_BraidedLaxMonoidalFunctor FinSet FinSet_SymmetricMonoidal).

Program Definition trivial : FinSet ⟶ Sets := {|
  fobj := fun _ => 1%object;
  fmap := fun _ _ _ => id
|}.
Local Abbreviation HC := (FinitelyComplete_Cartesian
  (FinitelyCocomplete_FinitelyComplete_op FinSet_FinitelyCocomplete)).
Local Abbreviation HI := (FinitelyCocomplete_Initial FinSet_FinitelyCocomplete).
Local Abbreviation SM := (@CC_SymmetricMonoidal Sets Sets_Cartesian Sets_Terminal).
Definition trivial_lax (SC : @SymmetricMonoidal FinSet) : @SymmetricLaxMonoidalFunctor FinSet Sets
    SC SM trivial.
Proof.
  unshelve refine (@Build_BraidedLaxMonoidalFunctor FinSet Sets SC SM trivial
    (@Build_LaxMonoidalFunctor FinSet Sets SC SM trivial id _ _ _ _) _).
  - unshelve refine (@Build_Transform' _ _ _ _ _ _).
    + intros. exact (@one Sets Sets_Terminal _).
    + intros. apply (@one_unique Sets Sets_Terminal).
  - intros. apply (@one_unique Sets Sets_Terminal).
  - intros. apply (@one_unique Sets Sets_Terminal).
  - intros. apply (@one_unique Sets Sets_Terminal).
  - intros. apply (@one_unique Sets Sets_Terminal).
Defined.
Definition BookHypergraph :=
  DecoratedCospan_Hypergraph_Sets FinSet_FinitelyCocomplete
    (trivial_lax (@Coproduct_SymmetricMonoidal FinSet HC HI)).
