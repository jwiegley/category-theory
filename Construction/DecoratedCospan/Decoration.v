Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Functor.Bifunctor.
Require Import Category.Construction.Product.
Require Import Category.Construction.Opposite.
Require Import Category.Construction.Opposite.Monoidal.
Require Import Category.Structure.Cocartesian.
Require Import Category.Structure.Initial.
Require Import Category.Structure.Monoidal.
Require Import Category.Structure.Monoidal.Symmetric.
Require Import Category.Structure.Monoidal.Internal.Product.
Require Import Category.Structure.Monoidal.Braided.Proofs.
Require Import Category.Functor.Structure.Monoidal.
Require Import Category.Functor.Structure.Monoidal.Braided.
Require Import Category.Construction.Cospan.Bridging.
Require Import Category.Construction.Cospan.Hypergraph.

(** * Decorations at a common apex (Seven Sketches §6.4.2, equation 6.76)

    A lax monoidal functor out of a coproduct category gives a natural
    monoid of decorations at each apex. Its product is the laxator followed
    by the image of the fold map. Pushing two decorations to any common
    apex and adding there computes the image of the copairing. This works
    with global elements in a monoidal target; the symmetric hypothesis
    of Definition 6.68 enters only for commutativity and middle exchange.

    As in [FinSet_Monoidal], dualize the cartesian structure on the
    opposite category. Do not register a competing tensor on [C]. *)

Definition Coproduct_SymmetricMonoidal {C : Category}
    `{H_Coc : @Cocartesian C} `{H_Ini : @Initial C} : @SymmetricMonoidal C :=
  @Symmetric_op (C^op) (@CC_SymmetricMonoidal (C^op) H_Coc H_Ini).

Definition decoration_merge {C : Category} `{H_Coc : @Cocartesian C}
    (x y : C) : (x + y) ~{C}~> (x + y) := id.

Section Decorations.
Context {C : Category} `{H_Coc : @Cocartesian C} `{H_Ini : @Initial C}.
Context {D : Category} `{MD : @Monoidal D} {F : C ⟶ D}.
Context (LM : @LaxMonoidalFunctor C D Coproduct_SymmetricMonoidal MD F).

Local Abbreviation E x := (@I D MD ~{D}~> F x).

Definition empty_decoration (x : C) : E x := fmap[F] zero ∘ (@lax_pure _ _ _ _ _ LM).

Definition pair_decoration {x y : C} (a : E x) (b : E y) : E (x + y)%object :=
  (@lax_ap _ _ _ _ _ LM _ _) ∘ (a ⨂ b) ∘ from unit_left.

Definition add_decoration {x : C} (a b : E x) : E x :=
  fmap[F] (id ▽ id) ∘ pair_decoration a b.

#[export] Instance pair_decoration_respects {x y : C} :
  Proper (equiv ==> equiv ==> equiv) (@pair_decoration x y).
Proof.
  intros a a' Ha b b' Hb. unfold pair_decoration. now rewrite Ha, Hb.
Qed.

#[export] Instance add_decoration_respects {x : C} :
  Proper (equiv ==> equiv ==> equiv) (@add_decoration x).
Proof.
  intros a a' Ha b b' Hb. unfold add_decoration. now rewrite Ha, Hb.
Qed.

Lemma empty_decoration_natural {x y : C} (f : x ~> y) :
  fmap[F] f ∘ empty_decoration x ≈ empty_decoration y.
Proof.
  unfold empty_decoration. now rewrite comp_assoc, <- fmap_comp, zero_comp.
Qed.

Lemma pair_decoration_natural {x y z w : C} (f : x ~> z) (g : y ~> w)
    (a : E x) (b : E y) :
  fmap[F] (cover f g) ∘ pair_decoration a b
    ≈ pair_decoration (fmap[F] f ∘ a) (fmap[F] g ∘ b).
Proof.
  assert (H : fmap[F] (cover f g) ∘ (@lax_ap _ _ _ _ _ LM _ _)
                ≈ (@lax_ap _ _ _ _ _ LM _ _) ∘ (fmap[F] f ⨂ fmap[F] g)).
  { exact (@naturality _ _ _ _ (@ap_functor_nat _ _ _ _ _ LM)
             (x,y) (z,w) (f,g)). }
  unfold pair_decoration. now rewrite bimap_comp, !comp_assoc, H.
Qed.

Lemma copair_decoration {x y z : C} (f : x ~> z) (g : y ~> z)
    (a : E x) (b : E y) :
  fmap[F] (f ▽ g) ∘ pair_decoration a b
    ≈ add_decoration (fmap[F] f ∘ a) (fmap[F] g ∘ b).
Proof.
  unfold add_decoration.
  rewrite <- pair_decoration_natural, comp_assoc, <- fmap_comp.
  now rewrite merge_cover_compose, !id_left.
Qed.

Lemma add_decoration_natural {x y : C} (f : x ~> y) (a b : E x) :
  fmap[F] f ∘ add_decoration a b
    ≈ add_decoration (fmap[F] f ∘ a) (fmap[F] f ∘ b).
Proof.
  unfold add_decoration at 1.
  rewrite comp_assoc, <- fmap_comp, <- merge_comp, !id_right.
  apply copair_decoration.
Qed.

Lemma pair_decoration_unit_left {x : C} (a : E x) :
  fmap[F] (to coprod_zero_l) ∘ pair_decoration (@lax_pure _ _ _ _ _ LM) a ≈ a.
Proof.
  unfold pair_decoration.
  rewrite <- (id_left a) at 1. rewrite <- (id_right (@lax_pure _ _ _ _ _ LM)) at 1.
  rewrite bimap_comp, !comp_assoc.
  rewrite <- (@lax_monoidal_unit_left _ _ _ _ _ LM x).
  now rewrite <- to_unit_left_natural, <- comp_assoc, iso_to_from, id_right.
Qed.

Lemma pair_decoration_unit_right {x : C} (a : E x) :
  fmap[F] (to coprod_zero_r) ∘ pair_decoration a (@lax_pure _ _ _ _ _ LM) ≈ a.
Proof.
  unfold pair_decoration.
  rewrite <- (id_left a) at 1. rewrite <- (id_right (@lax_pure _ _ _ _ _ LM)) at 1.
  rewrite bimap_comp, !comp_assoc.
  rewrite <- (@lax_monoidal_unit_right _ _ _ _ _ LM x).
  now rewrite <- to_unit_right_natural, <- comp_assoc, unit_identity_from, iso_to_from, id_right.
Qed.

Lemma add_decoration_empty_left {x : C} (a : E x) :
  add_decoration (empty_decoration x) a ≈ a.
Proof.
  unfold empty_decoration.
  pose proof (copair_decoration (zero : 0 ~{C}~> x) id (@lax_pure _ _ _ _ _ LM) a) as H.
  rewrite fmap_id, id_left in H. rewrite <- H. apply pair_decoration_unit_left.
Qed.

Lemma add_decoration_empty_right {x : C} (a : E x) :
  add_decoration a (empty_decoration x) ≈ a.
Proof.
  unfold empty_decoration.
  pose proof (copair_decoration id (zero : 0 ~{C}~> x) a (@lax_pure _ _ _ _ _ LM)) as H.
  rewrite fmap_id, id_left in H. rewrite <- H. apply pair_decoration_unit_right.
Qed.

Lemma pair_decoration_assoc {x y z : C} (a : E x) (b : E y) (c : E z) :
  fmap[F] (to coprod_assoc) ∘ pair_decoration (pair_decoration a b) c
    ≈ pair_decoration a (pair_decoration b c).
Proof.
  assert (U : to (@tensor_assoc D MD I I I) ∘ (from unit_left ⨂ id)
              ≈ id ⨂ from unit_left).
  { rewrite unit_identity_from at 1.
    now rewrite <- tensor_assoc_from_unit_left, comp_assoc, iso_to_from, id_left. }
  unfold pair_decoration.
  rewrite <- (id_left c) at 1. rewrite <- (id_right c) at 1.
  rewrite <- (id_left a) at 2. rewrite <- (id_right a) at 2.
  rewrite !comp_assoc.
  rewrite !bimap_comp, !comp_assoc.
  rewrite (@lax_monoidal_assoc _ _ _ _ _ LM x y z).
  rewrite <- !comp_assoc.
  rewrite (comp_assoc (to tensor_assoc)), <- to_tensor_assoc_natural.
  rewrite <- comp_assoc, (comp_assoc (to tensor_assoc)), U. reflexivity.
Qed.

Lemma add_decoration_assoc {x : C} (a b c : E x) :
  add_decoration (add_decoration a b) c ≈ add_decoration a (add_decoration b c).
Proof.
  pose proof (copair_decoration (id ▽ id) id (pair_decoration a b) c) as L.
  pose proof (copair_decoration id (id ▽ id) a (pair_decoration b c)) as R.
  rewrite fmap_id, id_left in L, R.
  unfold add_decoration at 2 4.
  rewrite <- L, <- R, <- pair_decoration_assoc, comp_assoc, <- fmap_comp.
  apply compose_respects; [apply fmap_respects|reflexivity].
  symmetry. apply coprod_ext.
  - apply coprod_ext; rewrite <- !comp_assoc, ?assoc_to_inl_inl, ?assoc_to_inl_inr;
      rewrite ?comp_assoc, !inl_merge, ?inr_merge, ?id_left, ?inl_merge; reflexivity.
  - rewrite <- comp_assoc, assoc_to_inr, comp_assoc, !inr_merge; reflexivity.
Qed.

End Decorations.

Section SymmetricDecorations.
Context {C : Category} `{H_Coc : @Cocartesian C} `{H_Ini : @Initial C}.
Context {D : Category} `{SD : @SymmetricMonoidal D} {F : C ⟶ D}.
Context (S : @SymmetricLaxMonoidalFunctor C D Coproduct_SymmetricMonoidal SD F).
Local Abbreviation LM := (@braided_is_lax _ _ _ _ _ S).
Local Abbreviation E x := (@I D SD ~{D}~> F x).

Lemma pair_decoration_braid {x y : C} (a : E x) (b : E y) :
  fmap[F] paws ∘ pair_decoration LM a b ≈ pair_decoration LM b a.
Proof.
  unfold pair_decoration.
  rewrite !comp_assoc, (@lax_braid_compat _ _ _ _ _ S x y).
  rewrite <- (comp_assoc _ braid), <- bimap_braid, braid_I_I, id_right. reflexivity.
Qed.

Lemma add_decoration_comm {x : C} (a b : E x) :
  add_decoration LM a b ≈ add_decoration LM b a.
Proof.
  unfold add_decoration.
  rewrite <- (pair_decoration_braid a b), comp_assoc, <- fmap_comp.
  apply compose_respects; [apply fmap_respects|reflexivity].
  apply coprod_ext; rewrite <- comp_assoc, ?paws_inl, ?paws_inr, inl_merge, inr_merge; reflexivity.
Qed.

Lemma add_decoration_exchange {x : C} (a b c d : E x) :
  add_decoration LM (add_decoration LM a b) (add_decoration LM c d)
    ≈ add_decoration LM (add_decoration LM a c) (add_decoration LM b d).
Proof.
  rewrite !add_decoration_assoc, <- (add_decoration_assoc LM b), (add_decoration_comm b c).
  now rewrite add_decoration_assoc.
Qed.

End SymmetricDecorations.
