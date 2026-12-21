Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Construction.Product.
Require Import Category.Functor.Bifunctor.
Require Import Category.Structure.Thin.
Require Import Category.Structure.Monoidal.Symmetric.
Require Import Category.Instance.Proset.
Require Import Category.Instance.Proset.Order.
Require Import Stdlib.Classes.RelationClasses.
Require Import Stdlib.Relations.Relation_Definitions.

Generalizable All Variables.

(** * Weak symmetric monoidal preorders

    Seven Sketches Remark 2.3 replaces the object equalities of Definition
    2.2 by mutual order.  This record contains only those order-theoretic
    fields; it has no categorical coherence fields.  On [Proset P] each
    hom-setoid is subsingleton, so the existing symmetric monoidal structure
    and the weak data determine one another without choice or skeletality.
    Unit and tensor round trips are definitional; equality of whole records
    or their proof fields is not claimed. *)
Definition mutual_order {A : Type} (R : relation A) (x y : A) : Prop :=
  R x y /\ R y x.

Record WeakSymmetricMonoidalPreorder {A : Type} {R : relation A}
    (P : PreOrder R) := {
  weak_unit : A;
  weak_tensor : A → A → A;
  weak_monotone : ∀ x x' y y', R x x' → R y y' →
    R (weak_tensor x y) (weak_tensor x' y');
  weak_unit_left : ∀ x, mutual_order R (weak_tensor weak_unit x) x;
  weak_unit_right : ∀ x, mutual_order R (weak_tensor x weak_unit) x;
  weak_assoc : ∀ x y z, mutual_order R
    (weak_tensor (weak_tensor x y) z) (weak_tensor x (weak_tensor y z));
  weak_comm : ∀ x y, mutual_order R (weak_tensor x y) (weak_tensor y x)
}.

Arguments weak_unit {A R P} _.
Arguments weak_tensor {A R P} _ _ _.
Arguments weak_monotone {A R P} _ _ _ _ _ _ _.
Arguments weak_unit_left {A R P} _ _.
Arguments weak_unit_right {A R P} _ _.
Arguments weak_assoc {A R P} _ _ _ _.
Arguments weak_comm {A R P} _ _ _.

Section WeakSymmetric.
Context {A : Type} {R : relation A} {P : PreOrder R}.

Definition weak_preorder_tensor (W : WeakSymmetricMonoidalPreorder P) :
    Proset P ∏ Proset P ⟶ Proset P.
Proof.
  refine (@Build_Functor (Proset P ∏ Proset P) (Proset P)
    (fun p => weak_tensor W (fst p) (snd p))
    (fun p q h => weak_monotone W (fst p) (fst q)
      (snd p) (snd q) (fst h) (snd h)) _ _ _).
  - intros p q f g h; apply (proset_thin P).
  - intros; apply (proset_thin P).
  - intros; apply (proset_thin P).
Defined.

Definition proset_iso_of_mutual {x y : A} (h : mutual_order R x y) :
    x ≅[Proset P] y :=
  thin_iso (proset_thin P) (proj1 h) (proj2 h).

Definition weak_preorder_monoidal (W : WeakSymmetricMonoidalPreorder P) :
    @Monoidal (Proset P).
Proof.
  refine {| I := (weak_unit W : obj[Proset P]);
            tensor := weak_preorder_tensor W;
            unit_left := fun x => proset_iso_of_mutual (weak_unit_left W x);
            unit_right := fun x => proset_iso_of_mutual (weak_unit_right W x);
            tensor_assoc := fun x y z => proset_iso_of_mutual (weak_assoc W x y z) |};
    intros; apply (proset_thin P).
Defined.

(* One orientation suffices for [braid]; swapping the inputs gives the other. *)
Definition weak_preorder_braided (W : WeakSymmetricMonoidalPreorder P) :
    @BraidedMonoidal (Proset P).
Proof.
  refine {| braided_is_monoidal := weak_preorder_monoidal W;
            braid := fun x y => proj1 (weak_comm W x y) |}.
  - intros x y f z w g; apply (proset_thin P).
  - intros; apply (proset_thin P).
  - intros; apply (proset_thin P).
Defined.

Definition weak_preorder_symmetric (W : WeakSymmetricMonoidalPreorder P) :
    @SymmetricMonoidal (Proset P) := {|
  symmetric_is_braided := weak_preorder_braided W;
  braid_invol := fun x y => proset_thin P _ _ _ _
|}.

Definition proset_mutual_of_iso {x y : A} (i : x ≅[Proset P] y) :
    mutual_order R x y := @conj (R x y) (R y x) (to i) (from i).

Definition weak_preorder_of_symmetric (S : @SymmetricMonoidal (Proset P)) :
    WeakSymmetricMonoidalPreorder P := {|
  weak_unit := @I _ S;
  weak_tensor := fun x y => (x ⨂[S] y)%object;
  weak_monotone := fun x x' y y' f g => @bimap _ _ _ (@tensor _ S) x x' y y' f g;
  weak_unit_left := fun x => proset_mutual_of_iso (@unit_left _ S x);
  weak_unit_right := fun x => proset_mutual_of_iso (@unit_right _ S x);
  weak_assoc := fun x y z => proset_mutual_of_iso (@tensor_assoc _ S x y z);
  weak_comm := fun x y => proset_mutual_of_iso
    (thin_iso (proset_thin P) (@braid _ S x y) (@braid _ S y x))
|}.

Example weak_preorder_roundtrip_unit (W : WeakSymmetricMonoidalPreorder P) :
  weak_unit (weak_preorder_of_symmetric (weak_preorder_symmetric W)) =
    weak_unit W := eq_refl.

Example weak_preorder_roundtrip_tensor (W : WeakSymmetricMonoidalPreorder P) :
  weak_tensor (weak_preorder_of_symmetric (weak_preorder_symmetric W)) =
    weak_tensor W := eq_refl.

Example proset_symmetric_roundtrip_unit (S : @SymmetricMonoidal (Proset P)) :
  @I _ (weak_preorder_symmetric (weak_preorder_of_symmetric S)) =
    @I _ S := eq_refl.

Example proset_symmetric_roundtrip_tensor (S : @SymmetricMonoidal (Proset P))
    (x y : A) :
  (x ⨂[weak_preorder_symmetric (weak_preorder_of_symmetric S)] y)%object =
    (x ⨂[S] y)%object := eq_refl.

End WeakSymmetric.

Definition weak_preorder_symmetric_iff {A : Type} {R : relation A} (P : PreOrder R) :
    WeakSymmetricMonoidalPreorder P ↔ @SymmetricMonoidal (Proset P) :=
  (weak_preorder_symmetric, weak_preorder_of_symmetric).
