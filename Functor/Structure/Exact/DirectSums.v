Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Construction.Opposite.
Require Import Category.Functor.Opposite.
Require Import Category.Instance.Discrete.
Require Import Category.Structure.Preadditive.
Require Import Category.Structure.AbCategory.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Biproduct.
Require Import Category.Structure.Biproduct.Cartesian.
Require Import Category.Structure.Initial.
Require Import Category.Structure.Terminal.
Require Import Category.Structure.Cartesian.
Require Import Category.Structure.Cocartesian.
Require Import Category.Structure.Limit.Product.
Require Import Category.Structure.Limit.Coproduct.
Require Import Category.Structure.Limit.Product.Finite.
Require Import Category.Structure.Limit.Comparison.
Require Import Category.Structure.Limit.Finite.
Require Import Category.Adjunction.Additive.
Require Import Category.Functor.Structure.Additive.
Require Import Category.Functor.Structure.Exact.FiniteDiagrams.
Require Import Category.Functor.Structure.Exact.Generators.

(** * Preservation of finite direct sums

    Riehl §4.6, Proposition 4.6.8 uses all finite sums, including the
    empty sum. Test both universal properties on the supplied families
    of legs, together with their diagonal and off-diagonal entries.
    Finiteness is a split enumeration of the index type, not a choice
    principle or an equality of chosen sum objects. *)

Definition DirectSumLegs {C : Category} {P : @Preadditive C} {I : Type}
  (X : I → C) (b : C) (p : ∀ i, b ~> X i) (s : ∀ i, X i ~> b) : Type :=
  ((∀ i, p i ∘ s i ≈ id) * (∀ i j, i <> j → p j ∘ s i ≈ pzero)) *
  (IsIndexedProduct X b p * IsIndexedCoproduct X b s).

Definition PreservesFiniteDirectSums {C D : Category}
  {PC : @Preadditive C} {PD : @Preadditive D} (F : C ⟶ D) : Type :=
  ∀ (I : Type), FiniteObjects (DiscreteCat I) →
    ∀ (X : I → C) (b : C) (p : ∀ i, b ~> X i) (s : ∀ i, X i ~> b),
      DirectSumLegs X b p s → DirectSumLegs (fun i => F (X i)) (F b)
        (fun i => fmap[F] (p i)) (fun i => fmap[F] (s i)).

Section IndexedProducts.
Context {C D : Category} {AC : AbEnriched C} {AD : AbEnriched D}
  {TC : @Terminal C} {PC : @Cartesian C} (F : C ⟶ D) (A : AdditiveFunctor F).

Local Definition additive_indexed_product {I : Type} (O : FiniteObjects (DiscreteCat I))
  (X : I → C) (b : C) (p : ∀ i, b ~> X i) (P : IsIndexedProduct X b p) :
  IsIndexedProduct (fun i => F (X i)) (F b) (fun i => fmap[F] (p i)).
Proof using Type TC PC A.
  pose (Y := fun j => X (fo_obj O j)).
  refine (mapped_retract_product F (fo_obj O) (fo_idx O) (fo_rt O) X p
    (@fin_proj C PC TC _ Y) P (fin_IsIndexedProduct _ Y) _).
  apply (mapped_fin_product F (snd (additive_preserves_zero_object F A
           (IsTerminalObj_from_Terminal TC)))).
  intros x y. apply (additive_preserves_binary_products F A), chosen_product_legs.
Defined.
End IndexedProducts.

Definition additive_preserves_finite_direct_sums {C D : Category}
  {AC : AbEnriched C} {AD : AbEnriched D} {Z : @ZeroObject C}
  {B : @HasBiproducts C Z} (F : C ⟶ D) (A : AdditiveFunctor F) :
  PreservesFiniteDirectSums F.
Proof.
  intros I O X b p s [[Dg Off] [P Q]]; split; split.
  - intro i. rewrite <- fmap_comp, Dg. apply fmap_id.
  - intros i j H. rewrite <- fmap_comp, (Off i j H). apply (@fmap_pzero _ _ AC AD F A).
  - exact (@additive_indexed_product C D AC AD (@zero_terminal C Z)
      (@biproduct_Cartesian C Z B) F A I O X b p P).
  - exact (@additive_indexed_product (C^op) (D^op) (AbEnriched_op AC) (AbEnriched_op AD)
      (@zero_initial C Z) (@biproduct_Cocartesian C Z B) (Opposite_Functor F)
      (AdditiveFunctor_op F A) I O X b s Q).
Defined.

Local Definition two_cases {T : bool → Type} (t : T true) (f : T false)
  (i : bool) : T i := match i as k return T k with true => t | false => f end.

(** Binary products are the two-index test; no equality between an
    arbitrary family and its case expansion is needed. *)
Local Definition bool_product_legs {C : Category} (X : bool → C) {b : C}
  (p : ∀ j, b ~> X j) :
  BinaryProductLegs (p true) (p false) ↔ IsIndexedProduct X b p.
Proof.
  split.
  - intro P. constructor; intros z h. destruct (P z (h true) (h false)) as [u [Hl Hr] Hu].
    exists u; [intros []; assumption | intros v Hv; exact (Hu v (Hv true, Hv false))].
  - intros P z f g. pose (h := @two_cases (fun j => z ~> X j) f g).
    destruct (iprod_desc P h) as [u H Hu]. exists u; [exact (H true, H false) |].
    intros v [Hl Hr]. apply Hu; intros []; [exact Hl | exact Hr].
Defined.

Definition finite_direct_sums_preserve_binary {C D : Category}
  {PC : @Preadditive C} {PD : @Preadditive D} (F : C ⟶ D)
  (S : PreservesFiniteDirectSums F) : PreservesBinaryBiproducts F.
Proof.
  intros x y b p q i j [[ [H11 H12] [H21 H22] ] [P Q]].
  pose (X := binary_fam x y).
  pose (pr := @two_cases (fun k => b ~> X k) p q).
  pose (inj := @two_cases (fun k => X k ~> b) i j).
  assert (L : DirectSumLegs X b pr inj).
  { split; split.
    - intros []; [exact H11 | exact H22].
    - intros [] [] H; try (exfalso; apply H; reflexivity); [exact H21 | exact H12].
    - exact (fst (bool_product_legs X pr) P).
    - exact (fst (@bool_product_legs (C^op) X b inj) Q). }
  destruct (S bool (finite_morphisms_implies_finite_objects BinaryShape_FiniteCategory)
    X b pr inj L) as [[Dg Off] [P' Q']].
  split.
  - split; split; [exact (Dg true) | apply (Off false true); discriminate |
                  apply (Off true false); discriminate | exact (Dg false)].
  - exact (snd (bool_product_legs _ _) P',
           snd (@bool_product_legs (D^op) (fun k => F (X k)) (F b)
             (fun k => fmap[F] (inj k))) Q').
Defined.

Definition additive_iff_finite_direct_sums {C D : Category}
  {AC : AbEnriched C} {AD : AbEnriched D} {Z : @ZeroObject C} {B : @HasBiproducts C Z}
  (F : C ⟶ D) : AdditiveFunctor F ↔ PreservesFiniteDirectSums F :=
  (@additive_preserves_finite_direct_sums C D AC AD Z B F,
   fun S => snd (additive_iff_preserves_biproduct F (@bundled_biproduct_diagrams C _ Z B))
     (finite_direct_sums_preserve_binary F S)).
