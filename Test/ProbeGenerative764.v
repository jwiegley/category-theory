Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Instance.Proset.
Require Import Category.Instance.Proset.Order.
Require Import Category.Instance.Poset.Preservation.
Require Import Stdlib.Classes.RelationClasses.
Require Import Stdlib.Relations.Relation_Definitions.
Require Import Category.Structure.Limit.BinaryComparison.
Require Import Category.Construction.Opposite.
Require Import Category.Structure.Cartesian.
Require Import Category.Structure.Cocartesian.
Require Import Category.Structure.Cone.
Require Import Category.Structure.Limit.Preservation.
Require Import Category.Functor.Hom.Limit.

(** Positive controls: neither predicate requires globally chosen bounds,
    or even antisymmetry. The two supplied witnesses can be different. *)
Section Identity.
  Context {A : Type} {R : relation A} (P : PreOrder R).

  Definition id_preserves_joins : PreservesBinaryJoins P P Id.
  Proof.
    intros a b j k J K.
    unshelve refine {| two_sided_inverse := _ |}.
    - exact (join_comparison_le P P Id K J).
    - exact I.
    - exact I.
  Defined.

  Definition id_preserves_meets : PreservesBinaryMeets P P Id.
  Proof.
    intros a b m n M N.
    unshelve refine {| two_sided_inverse := _ |}.
    - exact (meet_comparison_le P P Id N M).
    - exact I.
    - exact I.
  Defined.

  Lemma identity_not_generative : HasGenerativeEffect P P Id → False.
  Proof. intro H; exact (H id_preserves_joins). Qed.
End Identity.

Definition either_join (b : bool) : IsSupremum (codiscrete_rel bool) true false b.
Proof. split; [split | intros]; exact I. Defined.

Definition distinct_join_comparison :=
  id_preserves_joins (codiscrete_PreOrder bool) true false true false
    (either_join true) (either_join false).


Example chosen_product_readback {C D : Category} (F : C ⟶ D)
  `{@Cartesian C} `{@Cartesian D} (x y : C) :
  prod_comparison_at F (cartesian_IsCartesianProduct x y)
    (cartesian_IsCartesianProduct (F x) (F y)) ≈ prod_comparison F x y.
Proof. reflexivity. Qed.

Example chosen_coproduct_readback {C D : Category} (F : C ⟶ D)
  `{S : @Cocartesian C} `{T : @Cocartesian D} (x y : C) :
  coprod_comparison_at F (@cartesian_IsCartesianProduct (C^op) S x y)
    (@cartesian_IsCartesianProduct (D^op) T (F x) (F y)) ≈ coprod_comparison F x y.
Proof. reflexivity. Qed.

Example fmap_cocone_readback {J C D : Category} (F : C ⟶ D)
  {K : J ⟶ C} (N : Cocone K) (x : J) :
  cocone_inj (fmap_cocone F N) x ≈ fmap[F] (cocone_inj N x).
Proof. reflexivity. Qed.
