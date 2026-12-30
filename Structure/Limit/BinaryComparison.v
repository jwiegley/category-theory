Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Construction.Opposite.
Require Import Category.Functor.Opposite.
Require Import Category.Structure.Cartesian.
Require Import Category.Structure.Cocartesian.
Require Import Category.Structure.Cone.
Require Import Category.Structure.Limit.Preservation.
Require Import Category.Structure.Limit.Comparison.

(** * Binary comparisons for an arbitrary functor

    Fong and Spivak, Seven Sketches in Compositionality, §1.3.2,
    Exercise 1.94.  Mapping the two injections gives a cocone, hence a
    map from the coproduct of the images to the image of the coproduct.
    Only these two coproducts are needed.  As in Structure/Pushout/Coproduct.v,
    an individual coproduct is an [IsCartesianProduct] in the opposite
    category.  Uniqueness here means uniqueness among arrows commuting
    with the two legs; it does not require thinness or preservation. *)

Section DesignatedProducts.
Context {C D : Category} (F : C ⟶ D) {x y p : C} {q : D}.
Context (P : IsCartesianProduct x y p) (Q : IsCartesianProduct (F x) (F y) q).

Definition prod_comparison_at : F p ~{D}~> q :=
  @fork' D _ _ q Q (F p) (fmap[F] (@exl' C x y p P)) (fmap[F] (@exr' C x y p P)).

Lemma prod_comparison_at_exl :
  @exl' D _ _ q Q ∘ prod_comparison_at ≈ fmap[F] (@exl' C x y p P).
Proof. apply exl'_fork. Qed.

Lemma prod_comparison_at_exr :
  @exr' D _ _ q Q ∘ prod_comparison_at ≈ fmap[F] (@exr' C x y p P).
Proof. apply exr'_fork. Qed.

Lemma prod_comparison_at_unique (v : F p ~{D}~> q) :
  @exl' D _ _ q Q ∘ v ≈ fmap[F] (@exl' C x y p P) →
  @exr' D _ _ q Q ∘ v ≈ fmap[F] (@exr' C x y p P) →
  prod_comparison_at ≈ v.
Proof.
  intros Hl Hr; symmetry.
  exact (snd (@ump_product D _ _ q Q _ _ _ v) (Hl, Hr)).
Qed.
End DesignatedProducts.

Section DesignatedCoproducts.
Context {C D : Category} (F : C ⟶ D) {x y p : C} {q : D}.
Context (P : @IsCartesianProduct (C^op) x y p)
        (Q : @IsCartesianProduct (D^op) (F x) (F y) q).

Definition coprod_comparison_at : q ~{D}~> F p :=
  prod_comparison_at (F^op) P Q.

Lemma coprod_comparison_at_inl :
  coprod_comparison_at ∘[D] (@exl' (D^op) _ _ q Q) ≈ fmap[F] (@exl' (C^op) x y p P).
Proof. exact (prod_comparison_at_exl (F^op) P Q). Qed.

Lemma coprod_comparison_at_inr :
  coprod_comparison_at ∘[D] (@exr' (D^op) _ _ q Q) ≈ fmap[F] (@exr' (C^op) x y p P).
Proof. exact (prod_comparison_at_exr (F^op) P Q). Qed.

Lemma coprod_comparison_at_unique (v : q ~{D}~> F p) :
  v ∘[D] (@exl' (D^op) _ _ q Q) ≈ fmap[F] (@exl' (C^op) x y p P) →
  v ∘[D] (@exr' (D^op) _ _ q Q) ≈ fmap[F] (@exr' (C^op) x y p P) →
  coprod_comparison_at ≈ v.
Proof. exact (prod_comparison_at_unique (F^op) P Q v). Qed.
End DesignatedCoproducts.

(** With chosen products and coproducts the same formulas use [△] and [▽]. *)
Section ChosenProducts.
Context {C D : Category} (F : C ⟶ D) `{@Cartesian C} `{@Cartesian D} (x y : C).

Definition prod_comparison : F (x × y) ~{D}~> F x × F y :=
  fmap[F] exl △ fmap[F] exr.

Lemma prod_comparison_exl : exl ∘ prod_comparison ≈ fmap[F] exl.
Proof. apply exl_fork. Qed.

Lemma prod_comparison_exr : exr ∘ prod_comparison ≈ fmap[F] exr.
Proof. apply exr_fork. Qed.

Lemma prod_comparison_unique (v : F (x × y) ~{D}~> F x × F y) :
  exl ∘ v ≈ fmap[F] exl → exr ∘ v ≈ fmap[F] exr → prod_comparison ≈ v.
Proof.
  intros Hl Hr; symmetry.
  exact (snd (ump_products _ _ v) (Hl, Hr)).
Qed.
End ChosenProducts.

Section ChosenCoproducts.
Context {C D : Category} (F : C ⟶ D) `{@Cocartesian C} `{@Cocartesian D} (x y : C).

Definition coprod_comparison : F x + F y ~{D}~> F (x + y) :=
  fmap inl ▽ fmap inr.

Lemma coprod_comparison_inl : coprod_comparison ∘ inl ≈ fmap[F] inl.
Proof. apply inl_merge. Qed.

Lemma coprod_comparison_inr : coprod_comparison ∘ inr ≈ fmap[F] inr.
Proof. apply inr_merge. Qed.

Lemma coprod_comparison_unique (v : F x + F y ~{D}~> F (x + y)) :
  v ∘ inl ≈ fmap[F] inl → v ∘ inr ≈ fmap[F] inr → coprod_comparison ≈ v.
Proof. exact (prod_comparison_unique (F^op) x y v). Qed.
End ChosenCoproducts.

(** For arbitrary shapes the source need only be a cocone.  The existing
    [cocone_comparison] is the mediator into its image [FCocone]. *)
Section ImageCocone.
Context {J C D : Category} (F : C ⟶ D) {K : J ⟶ C} (N : Cocone K).

Definition fmap_cocone : Cocone (F ◯ K) := FCocone F N.

Context {M : Cocone (F ◯ K)} (HM : IsColimitCocone M).

Lemma fmap_cocone_comparison_commutes (x : J) :
  cocone_comparison F N HM ∘ cocone_inj M x ≈ cocone_inj fmap_cocone x.
Proof. exact (cocone_comparison_commutes F N HM x). Qed.

Lemma fmap_cocone_comparison_unique (v : vertex_obj[M] ~{D}~> F (vertex_obj[N])) :
  (∀ x : J, v ∘ cocone_inj M x ≈ cocone_inj fmap_cocone x) →
  cocone_comparison F N HM ≈ v.
Proof. exact (cocone_comparison_unique F N HM v). Qed.
End ImageCocone.
