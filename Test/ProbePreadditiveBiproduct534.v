From Stdlib Require Import Vectors.Fin.

Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Structure.Initial.
Require Import Category.Structure.Terminal.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Preadditive.
Require Import Category.Structure.Cartesian.
Require Import Category.Structure.Cocartesian.
Require Import Category.Structure.Biproduct.
Require Import Category.Structure.Semiadditive.
Require Import Category.Structure.Limit.Product.Finite.
Require Import Category.Structure.Bicartesian.Matrix.
Require Import Category.Structure.Biproduct.Comparison.

Section Preadditive.
Context {C : Category} `{Z : @ZeroObject C} `{P : @Preadditive C}.

Section Binary.
Context {CC : @Cocartesian C}.

(** The original coproduct, with the two Kronecker projections, has the
    product UMP. No product of [x] and [y] was supplied. *)
Example p534_pair_into_coproduct {x y z : C} (f : z ~> x) (g : z ~> y) :
  ∃! h : z ~{C}~> x + y,
    ((id ▽ zero_mor) ∘ h ≈ f) ∧ ((zero_mor ▽ id) ∘ h ≈ g) :=
  bi_is_product (@cocartesian_biproduct C Z P CC x y) z f g.

Example p534_pair_sum {x y z : C} (f : z ~> x) (g : z ~> y) :
  bi_pair (@biproduct C Z (@cocartesian_has_biproducts C Z P CC) x y) f g
    ≈ padd (inl ∘ f) (inr ∘ g).
Proof. reflexivity. Qed.

Context {CP : @Cartesian C}.

(** The derived inverse works in the existing [can_inv] API, on both
    columns, for an independently chosen product. *)
Example p534_inverse_columns (x y : C) :
  let v := @can_inv C Z CP CC (@can_comparison_iso C Z CP CC P) x y in
  (v ∘ (id △ zero_mor) ≈ inl) ∧ (v ∘ (zero_mor △ id) ≈ inr) :=
  (@can_inv_fork_inl C Z CP CC (@can_comparison_iso C Z CP CC P) x y,
   @can_inv_fork_inr C Z CP CC (@can_comparison_iso C Z CP CC P) x y).

Example p534_empty_units {T : @Terminal C} (I : @Initial C) (A : Fin.t 0 → C) :
  let f := @fin_can C Z CP T CC I 0 A in
  let E := @preadditive_fin_can_iso C Z P CP T CC I 0 A in
  let g := @two_sided_inverse C _ _ f E in
  (g ∘ f ≈ id[@initial_obj C I]) ∧ (f ∘ g ≈ id[@terminal_obj C T]) :=
  (@is_left_inverse C _ _ _ (@preadditive_fin_can_iso C Z P CP T CC I 0 A),
   @is_right_inverse C _ _ _ (@preadditive_fin_can_iso C Z P CP T CC I 0 A)).
End Binary.

(** For arbitrary chosen finite cones, the inverse recovers each summand
    injection from its column in the product. *)
Example p534_finite_inverse_column {HP : HasFiniteProducts C}
  {HQ : HasFiniteCoproducts C} {n : nat} (A : Fin.t n → C) (i : Fin.t n) :
  let f := @finite_can C Z HP HQ n A in
  let E := @preadditive_finite_can_iso C Z P HP HQ n A in
  @two_sided_inverse C _ _ f E ∘ matrix_row (finite_product_ump A) (kron A Fin.eq_dec) i
    ≈ finite_coproduct_inj A i.
Proof.
  cbv zeta.
  rewrite <- (matrix_mor_inj (finite_coproduct_ump A) (finite_product_ump A)
    (kron A Fin.eq_dec) i), comp_assoc.
  rewrite (@is_left_inverse C _ _ _ (@preadditive_finite_can_iso C Z P HP HQ n A)).
  apply id_left.
Qed.
End Preadditive.

Require Import Category.Instance.Ab.
Require Import Category.Instance.Ab.Coproduct.
Require Import Category.Structure.AbCategory.

(** Awodey's comparison in the category of abelian groups: invertibility
    of the stated morphism, not just an isomorphism of its endpoints. *)
Example p534_Ab_comparison (x y : AbObject) :
  IsIsomorphism (@can_comparison Ab Ab_Zero Ab_Cartesian Ab_Cocartesian x y) :=
  @can_comparison_iso Ab Ab_Zero Ab_Cartesian Ab_Cocartesian Ab_Preadditive x y.
