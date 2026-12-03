Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Adjunction.
Require Import Category.Theory.Sheaf.
Require Import Category.Construction.Opposite.
Require Import Category.Construction.Subcategory.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Roof.
Require Import Category.Structure.Cone.
Require Import Category.Structure.Span.
Require Import Category.Structure.Terminal.
Require Import Category.Structure.Cartesian.
Require Import Category.Structure.Limit.Preservation.
Require Import Category.Structure.Limit.Finite.
Require Import Category.Structure.Topos.Grothendieck.
Require Import Category.Functor.Structure.Terminal.
Require Import Category.Functor.Structure.Cartesian.

Open Scope category_scope.

(** Consume all three generators without assuming global continuity or
    asking typeclass search for a chosen limit. *)
Section Generators.
Context {C D : Category} {F : C ⟶ D}.
Context {TC : @Terminal C} {TD : @Terminal D}
        {PC : @Cartesian C} {PD : @Cartesian D}.
Context (P : @PreservesFiniteLimits C D F TC TD PC PD).

Example p1013_terminal : @terminal_obj D TD ≅ F (@terminal_obj C TC) :=
  @fobj_one_iso C D F TC TD (pfl_terminal P).

Example p1013_product (x y : C) :
  F (@product_obj C PC x y) ≅ @product_obj D PD (F x) (F y) :=
  @fobj_prod_iso C D F PC PD (pfl_cartesian P) x y.

Example p1013_apex (K : Cospan C) : PreservesLimit K F :=
  pfl_cospan_apex P K.

(* The triangles use the image of each original leg, not the legs of
   an unspecified cone carried by an isomorphic apex. *)
Example p1013_mapped_ump (K : Cospan C) (N : Cone K) (H : IsLimitCone N)
  (M : Cone (F ◯ K)) :
  ∃! u : vertex_obj[M] ~{D}~> F (vertex_obj[N]),
    ∀ j : Roof^op, fmap[F] (cone_leg N j) ∘[D] u ≈[D] cone_leg M j :=
  pfl_cospan P K N H M.
End Generators.

Section Presentation.
Universes i h so.
(* Test an arbitrary reflector with index objects strictly smaller than its homs. *)
Constraint i < h, h < so.
Context (G : GrothendieckTopos@{i h so _ _ _ _ _ _ _ _}).

Example p1013_lift_arrow (x y : gt_category G)
  (f : gt_inclusion G x ~> gt_inclusion G y) :
  ∃ k : x ~{gt_category G}~> y, fmap[gt_inclusion G] k ≈ f.
Proof.
  exists (f; gt_full G _ _ (projT2 x) (projT2 y) f).
  reflexivity.
Qed.

Example p1013_reflector_ump (K : Cospan (@Presheaves (gt_index G) Sets@{h so}))
  (N : Cone K) (H : IsLimitCone N) (M : Cone (gt_reflector G ◯ K)) :
  ∃! u : vertex_obj[M] ~{gt_category G}~> gt_reflector G (vertex_obj[N]),
    ∀ j : Roof^op, fmap[gt_reflector G] (cone_leg N j) ∘[gt_category G] u
      ≈[gt_category G] cone_leg M j :=
  p1013_mapped_ump (gt_lex G) K N H M.
End Presentation.

Section IdentityReflection.
Universes i h so.
(* In particular the identity presentation does not identify these levels. *)
Constraint i < h, h < so.
Context (C : Category@{i h h}).
Local Abbreviation PS := (@Presheaves C Sets@{h so}).
Let G := Presheaves_GrothendieckTopos C.

Example p1013_identity_object (X : PS) :
  gt_inclusion G (gt_reflector G X) = X := eq_refl.

Example p1013_identity_arrow (X Y : PS) (f : X ~{PS}~> Y) :
  fmap[gt_inclusion G] (fmap[gt_reflector G] f) ≈[PS] f.
Proof. reflexivity. Qed.

(* The unit of the particular adjunction supplied by the witness. *)
Example p1013_identity_unit (X : PS) :
  @Category.Theory.Adjunction.unit _ _ _ _ (gt_adjunction G) X ≈[PS] @id PS X.
Proof. reflexivity. Qed.

Example p1013_identity_counit (Y : gt_category G) :
  fmap[gt_inclusion G] (@Category.Theory.Adjunction.counit _ _ _ _ (gt_adjunction G) Y)
    ≈[PS] @id PS (gt_inclusion G Y).
Proof. reflexivity. Qed.
End IdentityReflection.
