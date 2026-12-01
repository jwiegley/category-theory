From Stdlib Require Import Vectors.Fin.

Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Construction.Opposite.
Require Import Category.Structure.Initial.
Require Import Category.Structure.Terminal.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Cartesian.
Require Import Category.Structure.Cocartesian.
Require Import Category.Structure.Biproduct.
Require Import Category.Structure.Preadditive.
Require Import Category.Structure.Semiadditive.
Require Import Category.Structure.Limit.Product.
Require Import Category.Structure.Limit.Coproduct.
Require Import Category.Structure.Limit.Product.Finite.
Require Import Category.Structure.Bicartesian.Matrix.
Require Import Category.Structure.Biproduct.Finite.

(** * When the identity matrix is an isomorphism

    For a family with a decidable index, the Kronecker matrix defines an
    arrow from any chosen coproduct to any chosen product (Mac Lane §III.5;
    Riehl §3.1). A zero object suffices to define it, not to invert it.
    The exact additional condition is that the identity-matrix legs into
    this product exhibit a coproduct. For a finite family, a category with
    binary biproducts meets this condition by [finite_biproduct_coproduct].
    The chosen product need not be the biproduct fold. *)

(** Transport the coproduct property, including its legs, not just its
    vertex. The mediating arrow out of [p] goes back along [from e]. *)
Local Definition icoprod_via_iso {C : Category} {I : Type} {A : I → C}
  {q p : C} {inj : ∀ i, A i ~> q} {leg : ∀ i, A i ~> p}
  (HQ : IsIndexedCoproduct A q inj) (e : q ≅ p)
  (legs : ∀ i, to e ∘ inj i ≈ leg i) : IsIndexedCoproduct A p leg.
Proof.
  apply Build_IsIndexedCoproduct. intros c a.
  pose (D := icoprod_desc HQ a).
  assert (back : ∀ i, from e ∘ leg i ≈ inj i).
  { intro i. rewrite <- (legs i), comp_assoc, iso_from_to. apply id_left. }
  unshelve eapply Build_Unique.
  - exact (unique_obj D ∘ from e).
  - intro i. rewrite <- comp_assoc, back. exact (unique_property D i).
  - intros v Hv.
    assert (E : unique_obj D ≈ v ∘ to e).
    { apply (uniqueness D). intro i. rewrite <- comp_assoc, legs. apply Hv. }
    rewrite E, <- comp_assoc, iso_to_from. apply id_right.
Defined.

Section Criterion.
Context {C : Category} `{Z : @ZeroObject C}.
Context {I : Type} (A : I → C) (dec : ∀ i j : I, {i = j} + {i <> j}).
Context {q p : C} {inj : ∀ i, A i ~> q} {proj : ∀ i, p ~> A i}.
Context (HQ : IsIndexedCoproduct A q inj) (HP : IsIndexedProduct A p proj).

Definition can_matrix_iso_iff_coproduct :
  IsIsomorphism (can_matrix A dec HQ HP) ↔
  IsIndexedCoproduct A p (matrix_row HP (kron A dec)).
Proof.
  split.
  - intro H.
    apply (icoprod_via_iso HQ (IsIsoToIso _ H)).
    exact (matrix_mor_inj HQ HP (kron A dec)).
  - intro HK.
    (* In the opposite category this is the unique comparison of two
       products. Its forward arrow in the opposite is [can_matrix] in C,
       so its two inverse laws exchange roles. *)
    pose (e := @iprod_unique_iso (C^op) I A p q (matrix_row HP (kron A dec))
                 inj HK HQ).
    exact (@Build_IsIsomorphism C q p _ (from e) (iso_from_to e) (iso_to_from e)).
Defined.
End Criterion.

Section Finite.
Context {C : Category} `{Z : @ZeroObject C} `{B : @HasBiproducts C Z}.

(** Compare independently chosen (co)products with the common carrier.
    Product uniqueness identifies the Kronecker legs, so transporting the
    coproduct along that product isomorphism supplies the criterion. *)
Definition finite_can_matrix_iso {n : nat} (A : Fin.t n → C)
  {q p : C} {inj : ∀ i, A i ~> q} {proj : ∀ i, p ~> A i}
  (HQ : IsIndexedCoproduct A q inj) (HP : IsIndexedProduct A p proj) :
  IsIsomorphism (can_matrix A Fin.eq_dec HQ HP).
Proof using B C Z.
  apply (snd (can_matrix_iso_iff_coproduct A Fin.eq_dec HQ HP)).
  pose (e := iprod_unique_iso A (finite_biproduct A) p (finite_biproduct_proj A)
               proj (finite_biproduct_product A) HP).
  assert (legs : ∀ j, proj j ∘ to e ≈ finite_biproduct_proj A j).
  { exact (iprod_compare_commutes A _ _ _ _ HP). }
  apply (icoprod_via_iso (finite_biproduct_coproduct A) e).
  intro i. apply (iprod_ext HQ HP); intro j.
  rewrite comp_assoc, legs, finite_biproduct_entry.
  symmetry. apply (matrix_row_commutes HQ HP).
Defined.

Definition fin_can_iso {CP : @Cartesian C} {T : @Terminal C}
  (CC : @Cocartesian C) (I : @Initial C) {n : nat} (A : Fin.t n → C) :
  IsIsomorphism (@fin_can C Z CP T CC I n A) :=
  finite_can_matrix_iso A (fin_IsIndexedCoproduct CC I n A) (fin_IsIndexedProduct n A).

Definition finite_can_iso {HP : HasFiniteProducts C} {HQ : HasFiniteCoproducts C}
  {n : nat} (A : Fin.t n → C) : IsIsomorphism (@finite_can C Z HP HQ n A) :=
  finite_can_matrix_iso A (finite_coproduct_ump A) (finite_product_ump A).

End Finite.

(** Exercise 1 for finite families. The caller's chosen finite
    (co)products remain independent; the enrichment supplies the binary
    biproducts required by the finite comparison theorem. *)
Section PreadditiveFinite.
Context {C : Category} `{Z : @ZeroObject C} `{P : @Preadditive C}.

Definition preadditive_fin_can_iso {CP : @Cartesian C} {T : @Terminal C}
  (CC : @Cocartesian C) (I : @Initial C) {n : nat} (A : Fin.t n → C) :
  IsIsomorphism (@fin_can C Z CP T CC I n A) :=
  @fin_can_iso C Z (@cocartesian_has_biproducts C Z P CC) CP T CC I n A.

Definition preadditive_finite_can_iso {HP : HasFiniteProducts C}
  {HQ : HasFiniteCoproducts C} {n : nat} (A : Fin.t n → C) :
  IsIsomorphism (@finite_can C Z HP HQ n A) :=
  @finite_can_iso C Z
    (@cocartesian_has_biproducts C Z P (HasFiniteCoproducts_Cocartesian HQ))
    HP HQ n A.

End PreadditiveFinite.
