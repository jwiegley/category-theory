From Stdlib Require Import Vectors.Fin.

Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Structure.Initial.
Require Import Category.Structure.Terminal.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Cartesian.
Require Import Category.Structure.Cocartesian.
Require Import Category.Structure.Biproduct.
Require Import Category.Structure.Biproduct.Cartesian.
Require Import Category.Structure.Limit.Product.
Require Import Category.Structure.Limit.Coproduct.
Require Import Category.Structure.Limit.Product.Finite.
Require Import Category.Structure.Bicartesian.Matrix.
Require Import Category.Structure.Biproduct.Comparison.

Section LocalCriterion.
Context {C : Category} `{Z : @ZeroObject C}.
Context {I : Type} (A : I → C) (dec : ∀ i j : I, {i = j} + {i <> j}).
Context {q p : C} {inj : ∀ i, A i ~> q} {proj : ∀ i, p ~> A i}.
Context (HQ : IsIndexedCoproduct A q inj) (HP : IsIndexedProduct A p proj).

(** With an invertible comparison, an arbitrary family of arrows out of the
    summands has a unique extension out of the chosen product. *)
Example p336_copair_from_inverse (H : IsIsomorphism (can_matrix A dec HQ HP))
  {x : C} (a : ∀ i, A i ~> x) :
  ∃! u : p ~> x, ∀ i, u ∘ matrix_row HP (kron A dec) i ≈ a i :=
  icoprod_desc (fst (can_matrix_iso_iff_coproduct A dec HQ HP) H) a.

(** Conversely the inverse supplied by the criterion takes each Kronecker
    leg back to the original injection. No biproduct structure is assumed. *)
Context (HK : IsIndexedCoproduct A p (matrix_row HP (kron A dec))).
Local Abbreviation E := (snd (can_matrix_iso_iff_coproduct A dec HQ HP) HK).
Example p336_inverse_leg (i : I) :
  @two_sided_inverse C q p _ E ∘ matrix_row HP (kron A dec) i ≈ inj i.
Proof.
  rewrite <- (matrix_mor_inj HQ HP (kron A dec) i), comp_assoc.
  rewrite (@is_left_inverse C q p _ E). apply id_left.
Qed.
End LocalCriterion.

Section Finite.
Context {C : Category} `{Z : @ZeroObject C} `{B : @HasBiproducts C Z}.

Example p336_classes_roundtrip {P : HasFiniteProducts C} {Q : HasFiniteCoproducts C}
  {n : nat} (A : Fin.t n → C) :
  let f := @finite_can C Z P Q n A in
  let g := @two_sided_inverse C _ _ f (@finite_can_iso C Z B P Q n A) in
  (f ∘ g ≈ id) * (g ∘ f ≈ id) :=
  (@is_right_inverse C _ _ _ (@finite_can_iso C Z B P Q n A),
   @is_left_inverse C _ _ _ (@finite_can_iso C Z B P Q n A)).

(** Distinct choices of initial and terminal objects are allowed: even the
    empty comparison is a specified isomorphism between these choices. *)
Example p336_empty_units {CP : @Cartesian C} {T : @Terminal C}
  (CC : @Cocartesian C) (I : @Initial C) (A : Fin.t 0 → C) :
  let f := @fin_can C Z CP T CC I 0 A in
  let g := @two_sided_inverse C _ _ f (@fin_can_iso C Z B CP T CC I 0 A) in
  (g ∘ f ≈ id[@initial_obj C I]) * (f ∘ g ≈ id[@terminal_obj C T]) :=
  (@is_left_inverse C _ _ _ (@fin_can_iso C Z B CP T CC I 0 A),
   @is_right_inverse C _ _ _ (@fin_can_iso C Z B CP T CC I 0 A)).
End Finite.

Require Import Category.Instance.CMon.
Require Import Category.Instance.CMon.Biproduct.

(** An inhabited finite example: the actual comparison in commutative
    monoids is invertible for every finite family, not just pairs. *)
Example p336_CMon_direct_sum {n : nat} (A : Fin.t n → obj[CMon]) :
  IsIsomorphism
    (@fin_can CMon CMon_Zero (@biproduct_Cartesian CMon CMon_Zero CMon_Biproducts)
      CMon_Terminal (@biproduct_Cocartesian CMon CMon_Zero CMon_Biproducts)
      CMon_Initial n A) :=
  @fin_can_iso CMon CMon_Zero CMon_Biproducts _ _ _ _ n A.
