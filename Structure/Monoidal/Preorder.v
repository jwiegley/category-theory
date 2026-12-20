Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Instance.Proset.
Require Import Category.Instance.Proset.Order.
Require Import Category.Structure.Monoidal.Strict.
Require Import Category.Structure.Monoidal.Symmetric.
Require Import Stdlib.Classes.Equivalence.
Require Import Stdlib.Relations.Relation_Definitions.
Require Import Stdlib.Arith.PeanoNat.
Require Import Category.Structure.Monoidal.Preorder.Weak.

(** * Strict and weak symmetric monoidal preorders

    Seven Sketches Definition 2.2 and Remark 2.3 (printed pp. 41–42)
    distinguish strict object equalities from mutual comparison.  The
    named strict data below has precisely the book's clauses; the weak
    order presentation and its categorical equivalence are in [Weak.v].
    Strict data first becomes weak data, so both constructions share the
    same existing symmetric monoidal structure on [Proset P].

    Conversely, an existing symmetric monoidal structure on a skeletal
    proset yields the strict data with the same unit and object tensor.
    This is the issue's skeletal route; it does not assert that an
    arbitrary preorder has a quotient type or chosen skeleton.  Any
    monoidal category also induces its Prop-squashed hom-preorder, with
    the symmetric upgrade when supplied.  The reverse functor from that
    squash still needs [HomChoice], as explained in [Structure/Thin.v]. *)

(** Seven Sketches, Definition 2.2. The named constructor takes the two
    constituents and exactly clauses (a)–(d), with both unit equations. *)
Class SymmetricMonoidalPreorder {A : Type} {R : relation A} (P : PreOrder R) :=
  symmetric_monoidal_preorder {
    smp_unit : A;
    smp_tensor : A -> A -> A;
    smp_monotone : forall x y z w, R x y -> R z w ->
      R (smp_tensor x z) (smp_tensor y w);
    smp_unit_left : forall x, smp_tensor smp_unit x = x;
    smp_unit_right : forall x, smp_tensor x smp_unit = x;
    smp_assoc : forall x y z,
      smp_tensor (smp_tensor x y) z = smp_tensor x (smp_tensor y z);
    smp_comm : forall x y, smp_tensor x y = smp_tensor y x
  }.

Arguments symmetric_monoidal_preorder {A R} P _ _ _ _ _ _ _.

Section FromStrict.
  Context {A : Type} {R : relation A} {P : PreOrder R}
          (D : SymmetricMonoidalPreorder P).

  Local Lemma mutual_order_of_eq {x y : A} (e : x = y) : mutual_order R x y.
  Proof using P. destruct e; split; exact (@PreOrder_Reflexive A R P x). Qed.

  Definition strict_to_weak : WeakSymmetricMonoidalPreorder P := {|
    weak_unit := smp_unit;
    weak_tensor := smp_tensor;
    weak_monotone := smp_monotone;
    weak_unit_left := fun x => mutual_order_of_eq (smp_unit_left x);
    weak_unit_right := fun x => mutual_order_of_eq (smp_unit_right x);
    weak_assoc := fun x y z => mutual_order_of_eq (smp_assoc x y z);
    weak_comm := fun x y => mutual_order_of_eq (smp_comm x y)
  |}.

  Definition smp_monoidal : @Monoidal (Proset P) :=
    weak_preorder_monoidal strict_to_weak.

  Definition smp_symmetric : @SymmetricMonoidal (Proset P) :=
    weak_preorder_symmetric strict_to_weak.

  Definition smp_strict : @StrictMonoidal (Proset P).
  Proof using D.
    refine {| strict_is_monoidal := smp_monoidal;
              strict_assoc_obj := smp_assoc;
              strict_unit_left_obj := smp_unit_left;
              strict_unit_right_obj := smp_unit_right |};
      intros; apply (proset_thin P).
  Defined.

  Definition smp_commutative : StrictTensorCommutative smp_strict :=
    @Build_StrictTensorCommutative (Proset P) smp_strict smp_comm.
End FromStrict.

Definition nat_addition : SymmetricMonoidalPreorder Nat.le_preorder :=
  symmetric_monoidal_preorder Nat.le_preorder 0%nat Nat.add
    Nat.add_le_mono Nat.add_0_l Nat.add_0_r
    (fun x y z => eq_sym (Nat.add_assoc x y z)) Nat.add_comm.

Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Skeleton.
Require Import Category.Functor.Bifunctor.
Require Import Category.Construction.Product.
Require Import Category.Structure.Thin.
Require Import Category.Instance.Proset.Skeletal.


(** Remark 2.3 on a skeletal base. The braiding supplies opposing arrows;
    thinness makes them an isomorphism, not an equality of objects. *)
Section SkeletalComparison.
  Context {A : Type} {R : relation A} {P : PreOrder R}.

  Definition smp_of_symmetric (Sk : Skeletal (Proset P))
    (S : @SymmetricMonoidal (Proset P)) : SymmetricMonoidalPreorder P :=
    symmetric_monoidal_preorder P (@I _ S) (fun x y => (x ⨂[S] y)%object)
      (fun x y z w => @bimap _ _ _ (@tensor _ S) x y z w)
      (fun x => Sk _ _ (@unit_left _ S x))
      (fun x => Sk _ _ (@unit_right _ S x))
      (fun x y z => Sk _ _ (@tensor_assoc _ S x y z))
      (fun x y => Sk _ _ (thin_iso (proset_thin P)
        (@braid _ S x y) (@braid _ S y x))).

  Definition smp_of_symmetric_unit (Sk : Skeletal (Proset P))
    (S : @SymmetricMonoidal (Proset P)) :
    @smp_unit _ _ _ (smp_of_symmetric Sk S) = @I _ S := eq_refl.

  Definition smp_of_symmetric_tensor (Sk : Skeletal (Proset P))
    (S : @SymmetricMonoidal (Proset P)) :
    @smp_tensor _ _ _ (smp_of_symmetric Sk S) =
      (fun x y => (x ⨂[S] y)%object) := eq_refl.

  (** Maps in both directions, not equality of records or proof fields. *)
  Definition skeletal_smp_iff_symmetric (Sk : Skeletal (Proset P)) :
    let W := @SymmetricMonoidal (Proset P) in
    (SymmetricMonoidalPreorder P -> W) * (W -> SymmetricMonoidalPreorder P) :=
    (smp_symmetric, smp_of_symmetric Sk).

  (** The order-theoretic weak and strict presentations have the same
      unit and tensor on a skeletal proset.  This is a pair of maps, not
      equality of the records' proof fields. *)
  Definition skeletal_weak_to_strict (Sk : Skeletal (Proset P))
    (W : WeakSymmetricMonoidalPreorder P) : SymmetricMonoidalPreorder P :=
    smp_of_symmetric Sk (weak_preorder_symmetric W).

  Definition skeletal_weak_strict_iff (Sk : Skeletal (Proset P)) :
    WeakSymmetricMonoidalPreorder P ↔ SymmetricMonoidalPreorder P :=
    (skeletal_weak_to_strict Sk, strict_to_weak).

  Example skeletal_weak_strict_unit (Sk : Skeletal (Proset P))
    (W : WeakSymmetricMonoidalPreorder P) :
    @smp_unit _ _ _ (skeletal_weak_to_strict Sk W) = weak_unit W := eq_refl.
  Example skeletal_weak_strict_tensor (Sk : Skeletal (Proset P))
    (W : WeakSymmetricMonoidalPreorder P) :
    @smp_tensor _ _ _ (skeletal_weak_to_strict Sk W) = weak_tensor W := eq_refl.

  Definition antisymmetric_smp_iff_symmetric (Anti : @Antisymmetric A eq Poset.eq_equiv R) :
    let W := @SymmetricMonoidal (Proset P) in
    (SymmetricMonoidalPreorder P -> W) * (W -> SymmetricMonoidalPreorder P) :=
    skeletal_smp_iff_symmetric (snd (Proset_Skeletal_iff_Antisymmetric P) Anti).
End SkeletalComparison.

(** A monoidal category induces a monoidal structure on its hom-preorder.
    Only the Prop-valued monotonicity proof opens inhabited witnesses. *)
Section HomPreorder.
  Context {C : Category}.
  Local Abbreviation H := (Proset (thin_PreOrder C)).

  Local Definition hom_preorder_iso {x y : C} (i : x ≅ y) : x ≅[H] y :=
    @thin_iso H (proset_thin (thin_PreOrder C)) x y
      (inhabits (to i)) (inhabits (from i)).

  Lemma hom_preorder_monotone (M : @Monoidal C) (x y z w : C) :
    thin_preorder C x y -> thin_preorder C z w ->
    thin_preorder C (x ⨂[M] z)%object (y ⨂[M] w)%object.
  Proof. intros [f] [g]. exact (inhabits (f ⨂[M] g)%morphism). Qed.

  Definition hom_preorder_tensor (M : @Monoidal C) : H ∏ H ⟶ H.
  Proof.
    refine (@Build_Functor (H ∏ H) H
      (fun p => (fst p ⨂[M] snd p)%object)
      (fun x y h => hom_preorder_monotone M (fst x) (fst y) (snd x) (snd y)
                                            (fst h) (snd h)) _ _ _).
    - intros x y f g Hfg; apply (proset_thin (thin_PreOrder C)).
    - intros; apply (proset_thin (thin_PreOrder C)).
    - intros; apply (proset_thin (thin_PreOrder C)).
  Defined.

  Definition hom_preorder_monoidal (M : @Monoidal C) : @Monoidal H.
  Proof.
    refine (@Build_Monoidal H (@I _ M) (hom_preorder_tensor M)
      (fun x => hom_preorder_iso (@unit_left _ M x))
      (fun x => hom_preorder_iso (@unit_right _ M x))
      (fun x y z => hom_preorder_iso (@tensor_assoc _ M x y z))
      _ _ _ _ _ _ _ _);
      intros; apply (proset_thin (thin_PreOrder C)).
  Defined.

  Definition hom_preorder_braided (B : @BraidedMonoidal C) : @BraidedMonoidal H.
  Proof.
    refine {| braided_is_monoidal := hom_preorder_monoidal B;
              braid := fun x y => inhabits (@braid _ B x y) |}.
    - unfold Naturality.natural; cbn [Naturality.ArityTwo]; intros; apply (proset_thin (thin_PreOrder C)).
    - intros; apply (proset_thin (thin_PreOrder C)).
    - intros; apply (proset_thin (thin_PreOrder C)).
  Defined.

  Definition hom_preorder_symmetric (S : @SymmetricMonoidal C) : @SymmetricMonoidal H :=
    {| symmetric_is_braided := hom_preorder_braided S;
       braid_invol := fun _ _ => proset_thin (thin_PreOrder C) _ _ _ _ |}.
End HomPreorder.
