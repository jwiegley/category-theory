Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Construction.Product.
Require Import Category.Instance.Fun.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Cartesian.
Require Import Category.Structure.Cocartesian.
Require Import Category.Structure.Biproduct.
Require Import Category.Structure.Biproduct.Cartesian.
Require Import Category.Structure.Semiadditive.
Require Import Category.Adjunction.Diagonal.Coproduct.
Require Import Category.Structure.Biproduct.Functor.

Section Consumers.
Context {C : Category} `{Z : @ZeroObject C} `{B : @HasBiproducts C Z}.
Local Notation "x ⊕ y" := (biproduct_obj (biproduct x y)) (at level 50).
Local Notation "f ⊞ g" := (Biproduct.bimap (biproduct _ _) (biproduct _ _) f g)
  (at level 40).

(** Product-defined action agrees with the actual coproduct bifunctor's
    action; the two UMPs need not compute to the same mediator. *)
Example p535_two_actions {x y x' y' : C} (f : x ~> x') (g : y ~> y') :
  @fmap (C ∏ C) C (@BiproductFunctor C Z B) (x, y) (x', y') (f, g) ≈
    @fmap (C ∏ C) C (@InternalCoproductFunctor C (@biproduct_Cocartesian C Z B))
      (x, y) (x', y') (f, g).
Proof. apply bimap_as_copair. Qed.

Example p535_composite_column {x y x' y' x'' y'' : C}
  (f : x ~> x') (g : y ~> y') (f' : x' ~> x'') (g' : y' ~> y'') :
  ((f' ⊞ g') ∘ (f ⊞ g)) ∘ bi_inr (biproduct x y)
    ≈ bi_inr (biproduct x'' y'') ∘ (g' ∘ g).
Proof. rewrite <- bimap_comp. apply bimap_inr. Qed.

(** Forward and inverse columns on independently specified carriers. *)
Example p535_comparison_columns {K : @Cartesian C} {L : @Cocartesian C}
  (x y : C) :
  let e := @biproduct_comparison_iso C Z K L B in
  (transform[to e] (x, y) ∘ inl ≈ id △ zero_mor) ∧
  (transform[from e] (x, y) ∘ (zero_mor △ id) ≈ inr).
Proof.
  split; [apply can_inl |].
  exact (@can_inv_fork_inr C Z K L
    (@can_comparison_iso C Z K L (@Finite.biproduct_preadditive C Z B)) x y).
Qed.

Example p535_swap_projection (x y : C) :
  bi_exl (biproduct y x) ∘ transform[to bi_comm_iso] (x, y) ≈
    bi_exr (biproduct x y).
Proof. apply bi_exl_pair. Qed.

(** Follow the middle projection through both bracketings. *)
Example p535_assoc_middle (x y z : C) :
  (bi_exl (biproduct y z) ∘ bi_exr (biproduct x (y ⊕ z))) ∘
    transform[to bi_assoc_iso] ((x, y), z) ≈
    bi_exr (biproduct x y) ∘ bi_exl (biproduct (x ⊕ y) z).
Proof.
  pose (l := bi_exl (biproduct (x ⊕ y) z)).
  pose (r := bi_exr (biproduct (x ⊕ y) z)).
  change (transform[to bi_assoc_iso] ((x,y),z)) with
    (bi_pair (biproduct x (y ⊕ z)) (bi_exl (biproduct x y) ∘ l)
       (bi_pair (biproduct y z) (bi_exr (biproduct x y) ∘ l) r)).
  now rewrite <- comp_assoc, bi_exr_pair, bi_exl_pair.
Qed.

Example p535_inverse_assoc_square {x y z x' y' z' : C}
  (f : x ~> x') (g : y ~> y') (h : z ~> z') :
  ((f ⊞ g) ⊞ h) ∘ transform[from bi_assoc_iso] ((x, y), z) ≈
    transform[from bi_assoc_iso] ((x', y'), z') ∘ (f ⊞ (g ⊞ h)).
Proof. exact (naturality[from bi_assoc_iso] ((x,y),z) ((x',y'),z') ((f,g),h)). Qed.
End Consumers.
