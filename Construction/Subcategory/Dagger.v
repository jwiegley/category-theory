Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Structure.Dagger.
Require Import Category.Construction.Subcategory.

Generalizable All Variables.

(** * The dagger on a dagger-closed subcategory *)

(* nLab: https://ncatlab.org/nlab/show/dagger+category
   nLab: https://ncatlab.org/nlab/show/full+subcategory

   Heunen and Karvonen, "Limits in dagger categories", TAC 34 (2019),
   Definition 2.1 and Example 2.2; Karvonen, "The Way of the Dagger" (2018),
   Example 2.1.2; UniMath, CategoryTheory/DaggerCategories/Examples/Fullsub.v.

   A subcategory whose morphisms are closed under the dagger of the ambient
   category is a dagger category, and its inclusion preserves the dagger.  A
   full subcategory is closed under the dagger because it retains every
   morphism between selected objects.  The hom-setoid of [Sub] compares underlying morphisms, so the
   dagger laws are those of the ambient category.

   The daggers are definitions and not instances: resolution cannot find the
   closure proof, and [Sub C S] may carry another dagger.

   Instance/Rel/Finite.v has a full example and one that is not full. *)

Section SubcategoryDagger.

Context {C : Category}.
Context {D : DaggerCategory C}.
Context (S : Subcategory C).

Definition DaggerClosed : Type :=
  ∀ (x y : C) (ox : sobj C S x) (oy : sobj C S y) (f : x ~> y),
    shom C S ox oy f → shom C S oy ox (f†).

Definition Full_DaggerClosed (full : Subcategory.Full C S) : DaggerClosed :=
  fun x y ox oy f _ => full y x oy ox (f†).

Definition Sub_Dagger (H : DaggerClosed) : DaggerCategory (Sub C S).
Proof using D.
  unshelve refine
    {| dagger := fun (x y : Sub C S) (f : x ~{Sub C S}~> y) =>
         ((`1 f)†; H _ _ (`2 x) (`2 y) (`1 f) (`2 f)) |}.
  - intros x y f g Hfg; simpl in *; exact (dagger_respects _ _ Hfg).
  - intros x y f; simpl; exact (dagger_involution (`1 f)).
  - intro x; simpl; exact dagger_id.
  - intros x y z f g; simpl; exact (dagger_compose (`1 f) (`1 g)).
Defined.

Definition Full_Sub_Dagger (full : Subcategory.Full C S) :
  DaggerCategory (Sub C S) := Sub_Dagger (Full_DaggerClosed full).

Section Properties.

Context (H : DaggerClosed).

#[local] Instance Sub_D : DaggerCategory (Sub C S) := Sub_Dagger H.

(** ** The inclusion preserves the dagger, and determines it *)

Lemma Incl_dagger {x y : Sub C S} (f : x ~> y) :
  fmap[Incl C S] (f†) ≈ (fmap[Incl C S] f)†.
Proof. reflexivity. Qed.

(* It does so on the nose. *)
Example Incl_dagger_strict {x y : Sub C S} (f : x ~> y) :
  fmap[Incl C S] (f†) = (fmap[Incl C S] f)† := eq_refl.

Lemma Sub_Dagger_unique (D' : DaggerCategory (Sub C S))
  (HD' : ∀ (x y : Sub C S) (f : x ~> y),
     fmap[Incl C S] (@dagger _ D' x y f) ≈ (fmap[Incl C S] f)†)
  {x y : Sub C S} (f : x ~> y) :
  @dagger _ D' x y f ≈ @dagger _ Sub_D x y f.
Proof. simpl; exact (HD' x y f). Qed.

(** ** Isometries, coisometries and unitaries of the subcategory *)

(* The equations are those of the ambient category. *)
Lemma Sub_isometry_iff {x y : Sub C S} (f : x ~> y) :
  f† ∘ f ≈ id ↔ (`1 f)† ∘ `1 f ≈ id.
Proof. simpl; split; intro E; exact E. Qed.

Lemma Sub_coisometry_iff {x y : Sub C S} (f : x ~> y) :
  f ∘ f† ≈ id ↔ `1 f ∘ (`1 f)† ≈ id.
Proof. simpl; split; intro E; exact E. Qed.

End Properties.

(* A unitary between selected objects lifts to a full subcategory, as
   [Full_sub_iso] lifts an isomorphism. *)
Definition Full_sub_unitary (full : Subcategory.Full C S) {x y : C}
  (ox : sobj C S x) (oy : sobj C S y) (u : x ~> y)
  (Hl : u† ∘ u ≈ id) (Hr : u ∘ u† ≈ id) :
  { v : ((x; ox) : Sub C S) ~{Sub C S}~> (y; oy)
  & (`1 v ≈ u) ∧
    ((@dagger _ (Full_Sub_Dagger full) _ _ v ∘ v ≈ id) ∧
     (v ∘ @dagger _ (Full_Sub_Dagger full) _ _ v ≈ id)) }.
Proof using D.
  exists (u; full x y ox oy u).
  split; [ reflexivity | split ]; [ exact Hl | exact Hr ].
Defined.

End SubcategoryDagger.

Arguments DaggerClosed {C D} S.
Arguments Full_DaggerClosed {C D S} full.
Arguments Sub_Dagger {C D S} H.
Arguments Full_Sub_Dagger {C D S} full.
