Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Structure.Monoidal.
Require Import Category.Functor.Structure.Monoidal.
Require Import Category.Functor.Structure.Monoidal.Preorder.
Require Import Category.Construction.Enriched.
Require Import Category.Construction.Enriched.BaseChange.
Require Import Category.Functor.Structure.Monoidal.Id.
Require Import Category.Instance.Cost.Metric.
Require Import Category.Instance.Cost.Bool.

(** Boundaries of #792: Seven Sketches Construction 2.64. *)

(* Objects are kept and the functor is applied to each hom-object. *)
Example p792_objects {V W : Category} `{MV : @Monoidal V} `{MW : @Monoidal W}
  {F : V ⟶ W} (L : LaxMonoidalFunctor F) (C : Enriched V) :
  @eobj W MW (Enriched_BaseChange L C) = @eobj V MV C := eq_refl.

Example p792_identity {V W : Category} `{MV : @Monoidal V} `{MW : @Monoidal W}
  {F : V ⟶ W} (L : LaxMonoidalFunctor F) (C : Enriched V) (x : C) :
  @eid W MW (Enriched_BaseChange L C) x = (fmap[F] eid ∘ lax_pure) := eq_refl.

Example p792_composition {V W : Category} `{MV : @Monoidal V} `{MW : @Monoidal W}
  {F : V ⟶ W} (L : LaxMonoidalFunctor F) (C : Enriched V) (x y z : C) :
  @ecompose W MW (Enriched_BaseChange L C) x y z
    = (fmap[F] ecompose ∘ lax_ap) := eq_refl.

(* A lax monotone that is not strong suffices. *)
Definition p792_square := monotone_base_change square_lax.

(* The two monotones from Cost to Bool. *)
Definition p792_zero (X : LawvereMetricSpace) :=
  monotone_base_change
    (strong_is_lax _ _ (strict_is_strong _ _ cost_to_bool_zero_strict)) X.
Definition p792_finite (X : LawvereMetricSpace) :=
  monotone_base_change
    (strong_is_lax _ _ (strict_is_strong _ _ cost_to_bool_finite_strict)) X.

Example p792_zero_hom (X : LawvereMetricSpace) (x y : @eobj _ _ X) :
  @ehom _ _ (p792_zero X) x y = cost_to_bool_zero (lawvere_dist X x y)
  := eq_refl.
Example p792_finite_hom (X : LawvereMetricSpace) (x y : @eobj _ _ X) :
  @ehom _ _ (p792_finite X) x y = cost_to_bool_finite (lawvere_dist X x y)
  := eq_refl.

(* Base change along the identity is not the identity by conversion, which is
   why [BaseChange_id] is an isomorphism. *)
Fail Example p792_id_strict {V : Category} `{MV : @Monoidal V}
  (C : Enriched V) :
  Enriched_BaseChange Id_LaxMonoidalFunctor C = C := eq_refl.
