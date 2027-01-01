Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Morphisms.
Require Import Category.Theory.Morphisms.Classes.
Require Import Category.Theory.Functor.
Require Import Category.Construction.Opposite.
Require Import Category.Functor.Opposite.
Require Import Category.Construction.Reflective.Idempotent.
Require Import Category.Structure.Limit.Preservation.

Generalizable All Variables.

(** * Functors inverting a class of morphisms *)

(* nLab: https://ncatlab.org/nlab/show/localization
   Mathlib: CategoryTheory/MorphismProperty/IsInvertedBy.lean

   A functor F inverts a class W when it sends every morphism of W to an
   isomorphism.  [IsIsomorphism] carries the inverse, so a proof of
   [IsInvertedBy W F] is a family of inverses, unique up to ≈.

   W need not respect ≈.  The image of a morphism equivalent to one in W is
   still invertible, by [inverted_respects]. *)

Definition IsInvertedBy {C D : Category} (W : MorphismClass C) (F : C ⟶ D) :
  Type := ∀ (x y : C) (f : x ~> y), W x y f → IsIsomorphism (fmap[F] f).

(* Construction/Reflective/FixedPoints.v's [fixed_IsIso_along] is the same
   statement; the short proof is repeated rather than importing that file. *)
Lemma IsIsomorphism_respects {C : Category} {x y : C} (f g : x ~> y) :
  f ≈ g → IsIsomorphism f → IsIsomorphism g.
Proof.
  intros E [h R L].
  refine {| two_sided_inverse := h |}.
  - now rewrite <- E.
  - now rewrite <- E.
Defined.

Section Inverted.

Context {C D : Category}.

Lemma inverted_respects {W : MorphismClass C} {F : C ⟶ D}
  (H : IsInvertedBy W F) {x y : C} (f g : x ~> y) :
  f ≈ g → W x y f → IsIsomorphism (fmap[F] g).
Proof.
  intros E w.
  exact (IsIsomorphism_respects _ _ (fmap_respects _ _ _ _ E) (H x y f w)).
Defined.

(* [IsInvertedBy W F] is containment of W in the class of the morphisms that
   F inverts. *)
Definition inverted_iff_contained (W : MorphismClass C) (F : C ⟶ D) :
  IsInvertedBy W F ↔
  (∀ (x y : C) (f : x ~> y), W x y f → IsoClass _ _ (fmap[F] f)) :=
  (fun H => H, fun H => H).

Definition inverted_mono {W W' : MorphismClass C} {F : C ⟶ D}
  (S : ∀ (x y : C) (f : x ~> y), W x y f → W' x y f)
  (H : IsInvertedBy W' F) : IsInvertedBy W F :=
  fun x y f w => H x y f (S x y f w).

Definition inverted_iso (F : C ⟶ D) : IsInvertedBy IsoClass F :=
  fun x y f I => fmap_IsIsomorphism F f I.

Definition inverted_postcompose {E : Category} {W : MorphismClass C}
  {F : C ⟶ D} (G : D ⟶ E) (H : IsInvertedBy W F) : IsInvertedBy W (G ◯ F) :=
  fun x y f w => fmap_IsIsomorphism G (fmap[F] f) (H x y f w).

Definition inverted_reflect {E : Category} {W : MorphismClass C}
  {F : C ⟶ D} (G : D ⟶ E) `{R : @ReflectsIsos D E G}
  (H : IsInvertedBy W (G ◯ F)) : IsInvertedBy W F :=
  fun x y f w => reflects_iso (fmap[F] f) (H x y f w).

Definition inverted_postcompose_iff {E : Category} (W : MorphismClass C)
  (F : C ⟶ D) (G : D ⟶ E) `{R : @ReflectsIsos D E G} :
  IsInvertedBy W F ↔ IsInvertedBy W (G ◯ F) :=
  (inverted_postcompose G, inverted_reflect G).

(** ** Invariance under natural isomorphism *)

(* The inverse of G f is the conjugate of the inverse of F f. *)
Lemma inverted_nat_iso {W : MorphismClass C} {F G : C ⟶ D} :
  F ≈ G → IsInvertedBy W F → IsInvertedBy W G.
Proof.
  intros [i N] H x y f w.
  destruct (H x y f w) as [h R L].
  apply (IsIsomorphism_respects (to (i y) ∘ fmap[F] f ∘ from (i x))).
  { rewrite (N x y f), !comp_assoc, iso_to_from, id_left.
    now rewrite <- comp_assoc, iso_to_from, id_right. }
  refine {| two_sided_inverse := to (i x) ∘ h ∘ from (i y) |}.
  - rewrite <- !comp_assoc.
    rewrite (comp_assoc (from (i x)) (to (i x))), iso_from_to, id_left.
    rewrite (comp_assoc (fmap[F] f) h), R, id_left.
    apply iso_to_from.
  - rewrite <- !comp_assoc.
    rewrite (comp_assoc (from (i y)) (to (i y))), iso_from_to, id_left.
    rewrite (comp_assoc h (fmap[F] f)), L, id_left.
    apply iso_to_from.
Defined.

#[export] Instance IsInvertedBy_Proper (W : MorphismClass C) :
  Proper (equiv ==> iffT) (@IsInvertedBy C D W).
Proof.
  intros F G E; split; apply inverted_nat_iso; [ exact E | symmetry; exact E ].
Defined.

End Inverted.

Definition inverted_id_iff {C : Category} (W : MorphismClass C) :
  IsInvertedBy W Id[C] ↔ (∀ (x y : C) (f : x ~> y), W x y f → IsoClass x y f) :=
  (fun H => H, fun H => H).

(** ** Duality *)

Definition OpClass {C : Category} (W : MorphismClass C) : MorphismClass (C^op) :=
  fun x y f => W y x f.

(* Theory/Morphisms/CokernelPair.v's [op_IsIsomorphism_of] is the same
   construction, repeated here rather than importing that file. *)
Definition IsIsomorphism_op {C : Category} {x y : C} (f : x ~> y)
  (I : IsIsomorphism f) : @IsIsomorphism (C^op) y x f :=
  @Build_IsIsomorphism (C^op) y x f
    (@two_sided_inverse C x y f I)
    (@is_left_inverse C x y f I)
    (@is_right_inverse C x y f I).

(* C^op^op is C, so the converse is the same statement at F^op. *)
Definition inverted_op {C D : Category} {W : MorphismClass C} {F : C ⟶ D}
  (H : IsInvertedBy W F) : IsInvertedBy (OpClass W) (F^op) :=
  fun x y f w => IsIsomorphism_op (fmap[F] f) (H y x f w).

Definition inverted_op_iff {C D : Category} (W : MorphismClass C) (F : C ⟶ D) :
  IsInvertedBy W F ↔ IsInvertedBy (OpClass W) (F^op) :=
  (inverted_op, fun H => @inverted_op (C^op) (D^op) (OpClass W) (F^op) H).
