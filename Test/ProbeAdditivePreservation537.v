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

Context `{Z : @ZeroObject C} `{BC : @HasBiproducts C Z}.

Example p537_products_give_sum (P : PreservesBinaryProducts F) {x y : C}
  (f g : x ~> y) : fmap[F] (padd f g) ≈ padd (fmap[F] f) (fmap[F] g).
Proof using Type BC.
  exact (@fmap_padd C D AC AD F (snd (additive_iff_preserves_products F) P) x y f g).
Qed.

Example p537_coproducts_give_zero (Q : PreservesBinaryCoproducts F) (x y : C) :
  fmap[F] (@pzero C _ x y) ≈ pzero.
Proof using Type BC.
  exact (@fmap_pzero C D AC AD F (snd (additive_iff_preserves_coproducts F) Q) x y).
Qed.

(** A single kind of preservation recovers the other UMP on exactly the
    mapped injections, including for an independently supplied biproduct. *)
Example p537_products_give_copair (P : PreservesBinaryProducts F) {x y : C}
  (B : Biproduct x y) (d : D) (u : F x ~> d) (v : F y ~> d) :
  ∃! h : F (biproduct_obj B) ~> d,
    (h ∘ fmap[F] (bi_inl B) ≈ u) ∧ (h ∘ fmap[F] (bi_inr B) ≈ v).
Proof using Type AC AD BC.
  pose (A := snd (additive_iff_preserves_products F) P).
  exact (snd (snd (fst (additive_iff_preserves_biproduct F) A x y B)) d u v).
Qed.

Example p537_biproducts_give_neg (H : PreservesBinaryBiproducts F)
  {x y : C} (f : x ~> y) : fmap[F] (abneg f) ≈ abneg (fmap[F] f).
Proof using Type BC.
  exact (@fmap_abneg C D AC AD F (snd (additive_iff_preserves_biproduct F) H) x y f).
Qed.

Example p537_zero_comparison (A : AdditiveFunctor F) (ZD : ZeroObject D) :
  F (@zero_obj C Z) ≅ @zero_obj D ZD.
Proof.
  pose (H := snd (additive_preserves_zero_object F A
              (IsTerminalObj_from_Terminal (@zero_terminal C Z)))).
  exact (terminal_unique (Terminal_from_IsTerminalObj H) (@zero_terminal D ZD)).
Qed.

(** A constant functor at a nonzero object cannot preserve all binary
    coproducts: it sends even the zero endomorphism to the identity. *)
Example p537_constant_boundary (d : D) (Q : PreservesBinaryCoproducts (Δ[C](d))) :
  id[d] ≈ pzero.
Proof using Type AC BC.
  pose (G := Δ[C](d)).
  pose (A := snd (@additive_iff_preserves_coproducts C D AC AD Z G BC) Q).
  exact (@fmap_pzero C D AC AD G A (@zero_obj C Z) (@zero_obj C Z)).
Qed.
End Consumers.
