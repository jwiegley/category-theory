Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Structure.Initial.
Require Import Category.Structure.Complete.
Require Import Category.Structure.Thin.
Require Import Category.Theory.Skeleton.
Require Import Category.Instance.Proset.Skeletal.
Require Import Category.Instance.Proset.
Require Import Category.Instance.Proset.Order.
Require Import Category.Instance.Proset.Limit.
Require Import Category.Structure.Monoidal.Preorder.
Require Import Category.Structure.Monoidal.Preorder.Closed.
Require Import Category.Structure.Monoidal.Preorder.Closed.Calculus.
Require Import Stdlib.Classes.RelationClasses.
Require Import Stdlib.Relations.Relation_Definitions.

(** * Unital commutative quantales

    Seven Sketches Definition 2.90 (printed p. 71, PDF p. 83) calls a
    closed symmetric monoidal preorder with all joins a quantale; as in
    the book, this class is unital and commutative. Noncommutative
    variants mentioned in §2.6 need a separate definition. [q_joins]
    is the existing Type-valued [HasAllJoins] of #684, not a duplicate
    join interface, and supplies choices as data without a choice axiom.
    The empty join supplies bottom; #798's arbitrary-join preservation
    supplies tensor absorption. [QuantaleSkeletal] reuses the existing
    categorical [Skeletal] predicate on the underlying preorder category.
    Pointwise products and the general thin-category dictionary are in
    [Structure/Quantale/Product.v] and [Structure/Quantale/Thin.v]. *)
Class Quantale {A : Type} {R : relation A} (P : PreOrder R) := {
  q_monoidal : SymmetricMonoidalPreorder P;
  q_closed : ClosedMonoidalPreorder P q_monoidal;
  q_joins : HasAllJoins R
}.

Section Facts.
  Context {A : Type} {R : relation A} {P : PreOrder R} (Q : Quantale P).
  Definition quantale_join {Ix : Type} (d : Ix → A) : A := projT1 (q_joins Ix d).
  Definition quantale_join_lub {Ix : Type} (d : Ix → A) : IsLUB R d (quantale_join d) :=
    projT2 (q_joins Ix d).
  Definition quantale_bottom : A := quantale_join (@empty_family A).
  Definition quantale_bottom_lub : IsLUB R (@empty_family A) quantale_bottom :=
    quantale_join_lub (@empty_family A).
  Definition quantale_bottom_least (x : A) : R quantale_bottom x :=
    snd (least_iff_empty_lub R quantale_bottom) quantale_bottom_lub x.

  Definition quantale_cocomplete : @Cocomplete (Proset P) :=
    snd (proset_Cocomplete_iff_all_joins P) (@q_joins _ _ P Q).

  Definition quantale_initial : @Initial (Proset P) :=
    Proset_Initial P quantale_bottom quantale_bottom_least.

  Definition quantale_tensor_monotone (x y z w : A) :
    R x y -> R z w -> R (@smp_tensor _ _ _ (@q_monoidal _ _ P Q) x z)
                             (@smp_tensor _ _ _ (@q_monoidal _ _ P Q) y w) :=
    @smp_monotone _ _ _ (@q_monoidal _ _ P Q) x y z w.

  Definition quantale_tensor_bottom (v : A) :
    R (@smp_tensor _ _ _ (@q_monoidal _ _ P Q) quantale_bottom v) quantale_bottom *
    R quantale_bottom (@smp_tensor _ _ _ (@q_monoidal _ _ P Q) quantale_bottom v).
  Proof.
    split.
    - rewrite smp_comm.
      pose (H := tensor_left_preserves_join (@q_monoidal _ _ P Q) (@q_closed _ _ P Q) v
                   (@empty_family A) quantale_bottom quantale_bottom_lub).
      apply (snd H quantale_bottom). intros [].
    - apply quantale_bottom_least.
  Defined.

  Definition quantale_tensor_bottom_iso (v : A) :
    (@smp_tensor _ _ _ (@q_monoidal _ _ P Q) quantale_bottom v) ≅[Proset P] quantale_bottom :=
    @thin_iso (Proset P) (proset_thin P) _ _
      (fst (quantale_tensor_bottom v)) (snd (quantale_tensor_bottom v)).

  Definition QuantaleSkeletal (_ : Quantale P) : Type := Skeletal (Proset P).
  Definition skeletal_mutual_equal (S : QuantaleSkeletal Q) x y : R x y -> R y x -> x = y :=
    fst (Proset_Skeletal_iff_Antisymmetric P) S x y.
End Facts.
