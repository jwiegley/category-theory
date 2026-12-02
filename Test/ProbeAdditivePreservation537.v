Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Functor.Diagonal.
Require Import Category.Structure.Terminal.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Preadditive.
Require Import Category.Structure.Biproduct.
Require Import Category.Structure.AbCategory.
Require Import Category.Functor.Structure.Additive.

Section Consumers.
Context {C D : Category} {AC : AbEnriched C} {AD : AbEnriched D} (F : C ⟶ D).

(** Start with an arbitrary product presentation, not a chosen product.
    The vertex [d] of the test cone need not be in the image of [F]. *)
Example p537_image_pair_unique (A : AdditiveFunctor F) {x y b : C}
  (p : b ~> x) (q : b ~> y) (U : BinaryProductLegs p q)
  {d : D} (u v : d ~> F b)
  (Hl : fmap[F] p ∘ u ≈ fmap[F] p ∘ v)
  (Hr : fmap[F] q ∘ u ≈ fmap[F] q ∘ v) : u ≈ v.
Proof.
  pose (H := additive_preserves_binary_products F A x y b p q U d
               (fmap[F] p ∘ v) (fmap[F] q ∘ v)).
  transitivity (unique_obj H).
  - symmetry; exact (uniqueness H u (Hl,Hr)).
  - apply (uniqueness H v); split; reflexivity.
Qed.

Section Binary.
Context (B : BinaryBiproductDiagrams C).

(** Spell out the single universal property on both sides. Strengthening
    either preservation predicate to require a second UMP would break
    these consumers. Neither category has a chosen zero object here. *)
Example p537_products_give_sum
  (P : ∀ (a c b : C) (p : b ~> a) (q : b ~> c),
    (∀ (d : C) (u : d ~> a) (v : d ~> c),
      ∃! h : d ~> b, (p ∘ h ≈ u) ∧ (q ∘ h ≈ v)) →
    ∀ (d : D) (u : d ~> F a) (v : d ~> F c),
      ∃! h : d ~> F b, (fmap[F] p ∘ h ≈ u) ∧ (fmap[F] q ∘ h ≈ v))
  {x y : C} (f g : x ~> y) : fmap[F] (padd f g) ≈ padd (fmap[F] f) (fmap[F] g).
Proof using Type B.
  exact (@fmap_padd C D AC AD F (snd (additive_iff_preserves_products F B) P) x y f g).
Qed.

Example p537_coproducts_give_zero
  (Q : ∀ (a c b : C) (i : a ~> b) (j : c ~> b),
    (∀ (d : C) (u : a ~> d) (v : c ~> d),
      ∃! h : b ~> d, (h ∘ i ≈ u) ∧ (h ∘ j ≈ v)) →
    ∀ (d : D) (u : F a ~> d) (v : F c ~> d),
      ∃! h : F b ~> d, (h ∘ fmap[F] i ≈ u) ∧ (h ∘ fmap[F] j ≈ v))
  (x y : C) : fmap[F] (@pzero C _ x y) ≈ pzero.
Proof using Type B.
  exact (@fmap_pzero C D AC AD F (snd (additive_iff_preserves_coproducts F B) Q) x y).
Qed.

(** Product preservation recovers the other UMP on the actual mapped
    injections, even for a diagram not used to witness [B]. *)
Example p537_products_give_copair (P : PreservesBinaryProducts F) {x y b : C}
  (p : b ~> x) (q : b ~> y) (i : x ~> b) (j : y ~> b)
  (L : BinaryBiproductLegs p q i j) (d : D) (u : F x ~> d) (v : F y ~> d) :
  ∃! h : F b ~> d, (h ∘ fmap[F] i ≈ u) ∧ (h ∘ fmap[F] j ≈ v).
Proof using Type AC AD B.
  pose (A := snd (additive_iff_preserves_products F B) P).
  exact (snd (snd (fst (additive_iff_preserves_biproduct F B) A x y b p q i j L)) d u v).
Qed.

Example p537_biproducts_give_neg (H : PreservesBinaryBiproducts F)
  {x y : C} (f : x ~> y) : fmap[F] (abneg f) ≈ abneg (fmap[F] f).
Proof using Type B.
  exact (@fmap_abneg C D AC AD F (snd (additive_iff_preserves_biproduct F B) H) x y f).
Qed.

(** At a source object [x], the constant functor sends the zero
    endomorphism to the identity. A nonzero identity rules it out. *)
Example p537_constant_boundary (x : C) (d : D) (Q : PreservesBinaryCoproducts (Δ[C](d))) :
  id[d] ≈ pzero.
Proof using Type AC B.
  pose (G := Δ[C](d)).
  pose (A := snd (@additive_iff_preserves_coproducts C D AC AD G B) Q).
  exact (@fmap_pzero C D AC AD G A x x).
Qed.
End Binary.

Context {Z : @ZeroObject C}.

Example p537_zero_comparison (A : AdditiveFunctor F) (ZD : ZeroObject D) :
  F (@zero_obj C Z) ≅ @zero_obj D ZD.
Proof.
  pose (H := snd (additive_preserves_zero_object F A
              (IsTerminalObj_from_Terminal (@zero_terminal C Z)))).
  exact (terminal_unique (Terminal_from_IsTerminalObj H) (@zero_terminal D ZD)).
Qed.

Context {BC : @HasBiproducts C Z}.

Example p537_bundled_to_products
  (H : ∀ (x y : C) (B : Biproduct x y),
    BinaryBiproductLegs (fmap[F] (bi_exl B)) (fmap[F] (bi_exr B))
                       (fmap[F] (bi_inl B)) (fmap[F] (bi_inr B))) :
  PreservesBinaryProducts F.
Proof using Type AC BC.
  pose (A := snd (additive_iff_preserves_bundled_biproduct F) H).
  exact (fst (additive_iff_preserves_products F (@bundled_biproduct_diagrams C _ Z BC)) A).
Qed.
End Consumers.
