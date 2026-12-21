Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Adjunction.
Require Import Category.Instance.Proset.
Require Import Category.Structure.Cartesian.
Require Import Category.Structure.Cocartesian.
Require Import Category.Construction.Opposite.
Require Import Category.Functor.Opposite.
Require Import Category.Functor.Structure.Cartesian.
Require Import Category.Adjunction.Continuity.Finite.
Require Import Stdlib.Classes.RelationClasses.
Require Import Stdlib.Relations.Relation_Definitions.

(** The binary consequences reuse the existing general adjunction
    results in [Adjunction/Continuity/Finite.v]; the earlier claim that
    the cocartesian functor notation had no inhabitant was stale. *)
Section Binary.
  Context {A B : Type} {R : relation A} {S : relation B}
    (P : PreOrder R) (Q : PreOrder S)
    (F : Proset P ⟶ Proset Q) (U : Proset Q ⟶ Proset P) (Adj : F ⊣ U).

  Definition preorder_right_preserves_binary_meets
    (CQ : @Cartesian (Proset Q)) (CP : @Cartesian (Proset P)) :
    @CartesianFunctor (Proset Q) (Proset P) U CQ CP :=
    @right_adjoint_preserves_binary_products (Proset Q) (Proset P) F U Adj CQ CP.

  Definition preorder_left_preserves_binary_joins
    (CP : @Cocartesian (Proset P)) (CQ : @Cocartesian (Proset Q)) :
    @CartesianFunctor ((Proset P)^op) ((Proset Q)^op) (F^op) CP CQ :=
    @left_adjoint_preserves_binary_coproducts (Proset Q) (Proset P) F U Adj CQ CP.
End Binary.
