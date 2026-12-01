Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Construction.Product.
Require Import Category.Functor.Product.
Require Import Category.Functor.Product.Internal.
Require Import Category.Adjunction.Diagonal.Coproduct.
Require Import Category.Instance.Fun.
Require Import Category.Instance.Fun.Morphisms.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Cartesian.
Require Import Category.Structure.Cocartesian.
Require Import Category.Structure.Biproduct.
Require Import Category.Structure.Biproduct.Cartesian.
Require Import Category.Structure.Biproduct.Finite.
Require Import Category.Structure.Semiadditive.
Require Import Category.Structure.Monoidal.
Require Import Category.Structure.Monoidal.Symmetric.
Require Import Category.Structure.Monoidal.Internal.Product.

(** Mac Lane, VIII.2. The map on two arrows can be read either by its
    projections or by its restrictions to the two summands. *)
Section Maps.
Context {C : Category} `{Z : @ZeroObject C}.

Lemma bimap_id {x y : C} (U : Biproduct x y) :
  Biproduct.bimap U U id id ≈ id.
Proof. apply bi_pair_unique; now rewrite id_left, id_right. Qed.

Lemma bimap_comp {x y x' y' x'' y'' : C}
  (U : Biproduct x y) (V : Biproduct x' y') (W : Biproduct x'' y'')
  (f : x ~> x') (g : y ~> y') (f' : x' ~> x'') (g' : y' ~> y'') :
  Biproduct.bimap U W (f' ∘ f) (g' ∘ g) ≈
    Biproduct.bimap V W f' g' ∘ Biproduct.bimap U V f g.
Proof.
  apply bi_pair_unique.
  - now rewrite comp_assoc, bimap_exl, <- comp_assoc, bimap_exl, comp_assoc.
  - now rewrite comp_assoc, bimap_exr, <- comp_assoc, bimap_exr, comp_assoc.
Qed.

Lemma bimap_inl {x y x' y' : C} (U : Biproduct x y) (V : Biproduct x' y')
  (f : x ~> x') (g : y ~> y') :
  Biproduct.bimap U V f g ∘ bi_inl U ≈ bi_inl V ∘ f.
Proof.
  apply (bi_pair_eq V f zero_mor).
  - now rewrite comp_assoc, bimap_exl, <- comp_assoc, bi_exl_inl, id_right.
  - now rewrite comp_assoc, bimap_exr, <- comp_assoc, bi_exr_inl, zero_mor_left.
  - now rewrite comp_assoc, bi_exl_inl, id_left.
  - now rewrite comp_assoc, bi_exr_inl, zero_mor_right.
Qed.

Lemma bimap_inr {x y x' y' : C} (U : Biproduct x y) (V : Biproduct x' y')
  (f : x ~> x') (g : y ~> y') :
  Biproduct.bimap U V f g ∘ bi_inr U ≈ bi_inr V ∘ g.
Proof.
  apply (bi_pair_eq V zero_mor g).
  - now rewrite comp_assoc, bimap_exl, <- comp_assoc, bi_exl_inr, zero_mor_left.
  - now rewrite comp_assoc, bimap_exr, <- comp_assoc, bi_exr_inr, id_right.
  - now rewrite comp_assoc, bi_exl_inr, zero_mor_right.
  - now rewrite comp_assoc, bi_exr_inr, id_left.
Qed.

Lemma bimap_as_copair {x y x' y' : C} (U : Biproduct x y) (V : Biproduct x' y')
  (f : x ~> x') (g : y ~> y') :
  Biproduct.bimap U V f g ≈ bi_copair U (bi_inl V ∘ f) (bi_inr V ∘ g).
Proof. symmetry; apply bi_copair_unique; [apply bimap_inl | apply bimap_inr]. Qed.
End Maps.

(** Assemble specified component isomorphisms from their forward square.
    [componentwise_iso] constructs the inverse natural transformation. *)
Local Definition iso_of_square {D E : Category} {F G : D ⟶ E}
  (i : ∀ p : D, F p ≅ G p)
  (square : ∀ (p q : D) (h : p ~> q),
    fmap[G] h ∘ to (i p) ≈ to (i q) ∘ fmap[F] h) : F ≅[Fun] G.
Proof.
  pose (t := @Build_Transform' D E F G (fun p => to (i p)) square).
  refine (@IsIsoToIso ([D, E]) F G t (@componentwise_iso D E F G t _)).
  intro p; exact (@Build_IsIsomorphism E _ _ _ (from (i p))
                   (iso_to_from (i p)) (iso_from_to (i p))).
Defined.

Section Comparison.
Context {C : Category} `{Z : @ZeroObject C} `{K : @Cartesian C} `{L : @Cocartesian C}.

(** Naturality of the comparison does not require invertibility. *)
Lemma can_comparison_natural {x y x' y' : C} (f : x ~> x') (g : y ~> y') :
  Cartesian.split f g ∘ can_comparison x y ≈ can_comparison x' y' ∘ cover f g.
Proof.
  apply merge_ext; unfold cover, Cartesian.split.
  - rewrite <- !comp_assoc, can_inl, inl_merge, comp_assoc, can_inl.
    rewrite <- !fork_comp, <- !comp_assoc, exl_fork, exr_fork.
    now rewrite id_left, id_right, zero_mor_left, zero_mor_right.
  - rewrite <- !comp_assoc, can_inr, inr_merge, comp_assoc, can_inr.
    rewrite <- !fork_comp, <- !comp_assoc, exl_fork, exr_fork.
    now rewrite id_left, id_right, zero_mor_left, zero_mor_right.
Qed.

(** The caller's coproducts and products need not use the biproduct
    carrier. The forward component is the canonical Kronecker matrix. *)
Definition biproduct_comparison_iso `{B : @HasBiproducts C Z} :
  @InternalCoproductFunctor C L ≅[Fun] @InternalProductFunctor C K.
Proof.
  refine (@iso_of_square (C ∏ C) C (@InternalCoproductFunctor C L) (@InternalProductFunctor C K)
    (fun p : C ∏ C =>
    @IsIsoToIso C _ _ (can_comparison (fst p) (snd p))
      (@can_comparison_iso C Z K L (@biproduct_preadditive C Z B) (fst p) (snd p))) _).
  intros p q h; apply (can_comparison_natural (fst h) (snd h)).
Defined.
End Comparison.

Section Chosen.
Context {C : Category} `{Z : @ZeroObject C} `{B : @HasBiproducts C Z}.
Local Notation "'K'" := (@biproduct_Cartesian C Z B).
Local Notation "'M'" := (@CC_Monoidal C K (@zero_terminal C Z)).
Local Notation "x ⊕ y" := (biproduct_obj (biproduct x y)) (at level 50).
Local Notation "f ⊞ g" := (Biproduct.bimap (biproduct _ _) (biproduct _ _) f g)
  (at level 40).

Definition BiproductFunctor : C ∏ C ⟶ C := @InternalProductFunctor C K.

Definition bi_comm (x y : C) : x ⊕ y ≅ y ⊕ x := @prod_comm C K x y.

Lemma bi_comm_natural {x y x' y' : C} (f : x ~> x') (g : y ~> y') :
  (g ⊞ f) ∘ to (bi_comm x y) ≈ to (bi_comm x' y') ∘ (f ⊞ g).
Proof. exact (@bimap_braid C (@CC_SymmetricMonoidal C K (@zero_terminal C Z)) _ _ _ _ f g). Qed.

Definition bi_comm_iso : BiproductFunctor ≅[Fun] (BiproductFunctor ◯ Swap)%functor.
Proof.
  refine (@iso_of_square (C ∏ C) C BiproductFunctor (BiproductFunctor ◯ Swap)%functor
    (fun p : C ∏ C => bi_comm (fst p) (snd p)) _).
  intros p q h; apply (bi_comm_natural (fst h) (snd h)).
Defined.

Definition bi_assoc (x y z : C) : (x ⊕ y) ⊕ z ≅ x ⊕ (y ⊕ z) :=
  @tensor_assoc C M x y z.

Lemma bi_assoc_natural {x y z x' y' z' : C}
  (f : x ~> x') (g : y ~> y') (h : z ~> z') :
  (f ⊞ (g ⊞ h)) ∘ to (bi_assoc x y z) ≈
    to (bi_assoc x' y' z') ∘ ((f ⊞ g) ⊞ h).
Proof. exact (@to_tensor_assoc_natural C M _ _ _ _ _ _ f g h). Qed.

(** Both parenthesizations are functors on the same category of triples. *)
Local Notation "'D'" := ((C ∏ C) ∏ C)%category.
Local Notation "'X'" := ((@Fst C C) ◯ (@Fst (C ∏ C) C))%functor.
Local Notation "'Y'" := ((@Snd C C) ◯ (@Fst (C ∏ C) C))%functor.
Local Notation "'W'" := (@Snd (C ∏ C) C).
Local Notation "F ⊠ G" := (@Product D C M F G) (at level 40).

Definition bi_assoc_iso : ((X ⊠ Y) ⊠ W) ≅[Fun] (X ⊠ (Y ⊠ W)).
Proof.
  refine (@iso_of_square D C ((X ⊠ Y) ⊠ W) (X ⊠ (Y ⊠ W))
    (fun p : D => bi_assoc (fst (fst p)) (snd (fst p)) (snd p)) _).
  intros p q h; apply (bi_assoc_natural (fst (fst h)) (snd (fst h)) (snd h)).
Defined.
End Chosen.
