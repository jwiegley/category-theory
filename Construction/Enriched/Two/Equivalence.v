Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Equivalence.
Require Import Category.Construction.Enriched.
Require Import Category.Construction.Enriched.Two.
Require Import Category.Instance.Two.
Require Import Category.Instance.Two.Monoidal.
Require Import Category.Construction.Enriched.Cat.
Require Import Category.Instance.Preord.

(** * Decidable preorders and Bool-categories

    Seven Sketches, Remarks 2.71 and 3.59. The forward translation uses
    [tpre_dec] to compute a truth value for each hom. Conversely, every
    Bool-category has such a decision, since its hom objects are already
    truth values. No decidability of equality on objects is required. *)

Local Abbreviation BoolEnriched := (@Enriched _2 Two_Monoidal).

Definition monotone_bool_functor {P Q : TwoPreorder} (f : MonotoneMap P Q) :
    EnrichedFunctor _2 (Enriched_of_TwoPreorder P) (Enriched_of_TwoPreorder Q) :=
  snd (EnrichedFunctor_Two_monotone P Q) f.

(** For an arbitrary Bool-category the hom objects need not be computed
    by [ehom_of_le]. The map on hom objects sends a true comparison to
    a true comparison directly. *)
Definition bool_functor_monotone {C D : BoolEnriched} (F : EnrichedFunctor _2 C D) :
    MonotoneMap (TwoPreorder_of_Enriched C) (TwoPreorder_of_Enriched D).
Proof.
  refine (@Build_MonotoneMap (TwoPreorder_of_Enriched C)
            (TwoPreorder_of_Enriched D) (@efobj _ _ _ _ F) _).
  intros x y H; apply two_from_top.
  pose proof (@efmap _ _ _ _ F x y) as u.
  change (@ehom _ _ C x y = TwoY) in H.
  rewrite H in u; exact u.
Defined.

Definition preorder_unit_to (P : TwoPreorder) :
    MonotoneMap P (TwoPreorder_of_Enriched (Enriched_of_TwoPreorder P)) :=
  @Build_MonotoneMap P (TwoPreorder_of_Enriched (Enriched_of_TwoPreorder P))
    (fun x => x) (fun x y => snd (preorder_enriched_roundtrip P x y)).

Definition preorder_unit_from (P : TwoPreorder) :
    MonotoneMap (TwoPreorder_of_Enriched (Enriched_of_TwoPreorder P)) P :=
  @Build_MonotoneMap (TwoPreorder_of_Enriched (Enriched_of_TwoPreorder P)) P
    (fun x => x) (fun x y => fst (preorder_enriched_roundtrip P x y)).

Definition bool_counit_to (C : BoolEnriched) :
    EnrichedFunctor _2 (Enriched_of_TwoPreorder (TwoPreorder_of_Enriched C)) C.
Proof.
  unshelve refine (@Build_EnrichedFunctor _2 Two_Monoidal
    (Enriched_of_TwoPreorder (TwoPreorder_of_Enriched C)) C (fun x => x) _ _ _).
  - intros x y; simpl. rewrite enriched_preorder_roundtrip. exact (@id _2 (@ehom _ _ C x y)).
  - intros; apply Two_thin.
  - intros; apply Two_thin.
Defined.

Definition bool_counit_from (C : BoolEnriched) :
    EnrichedFunctor _2 C (Enriched_of_TwoPreorder (TwoPreorder_of_Enriched C)).
Proof.
  unshelve refine (@Build_EnrichedFunctor _2 Two_Monoidal
    C (Enriched_of_TwoPreorder (TwoPreorder_of_Enriched C)) (fun x => x) _ _ _).
  - intros x y; simpl. rewrite enriched_preorder_roundtrip. exact (@id _2 (@ehom _ _ C x y)).
  - intros; apply Two_thin.
  - intros; apply Two_thin.
Defined.

Definition BoolCat : Category := @VCat _2 Two_Monoidal.

Lemma bool_functors_agree {C D : BoolEnriched} {F G : EnrichedFunctor _2 C D}
    (p : ∀ x : C, @efobj _ _ _ _ F x = @efobj _ _ _ _ G x) :
    F ≈[BoolCat] G.
Proof. exact (@VCat_equiv_of_thin _2 Two_Monoidal C D F G (@Two_thin) p). Qed.

Definition bool_counit (C : BoolCat) :
    Enriched_of_TwoPreorder (TwoPreorder_of_Enriched C) ≅[BoolCat] C.
Proof.
  unshelve refine (@Build_Isomorphism BoolCat _ _ (bool_counit_to C)
                     (bool_counit_from C) _ _);
    apply bool_functors_agree; intro; reflexivity.
Defined.

Definition Preord_to_BoolCat : Preord ⟶ BoolCat.
Proof.
  unshelve refine (@Build_Functor Preord BoolCat Enriched_of_TwoPreorder
                     (@monotone_bool_functor) _ _ _).
  - intros P Q f g H; apply bool_functors_agree; exact H.
  - intro P; apply bool_functors_agree; intro; reflexivity.
  - intros; apply bool_functors_agree; intro; reflexivity.
Defined.

Definition BoolCat_to_Preord : BoolCat ⟶ Preord.
Proof.
  unshelve refine (@Build_Functor BoolCat Preord TwoPreorder_of_Enriched
                     (@bool_functor_monotone) _ _ _).
  - intros C D F G H; exact (@VCat_equiv_obj _2 Two_Monoidal C D F G H).
  - intros C x; reflexivity.
  - intros C D E G F x; reflexivity.
Defined.

Definition preorder_unit (P : Preord) :
    P ≅[Preord] fobj[BoolCat_to_Preord] (fobj[Preord_to_BoolCat] P).
Proof.
  unshelve refine (@Build_Isomorphism Preord _ _ (preorder_unit_to P)
                     (preorder_unit_from P) _ _); intro; reflexivity.
Defined.

Definition Preord_BoolCat_equivalence : EquivalenceOfCategories Preord_to_BoolCat.
Proof.
  unshelve refine {| quasi_inverse := BoolCat_to_Preord |}.
  - exists bool_counit. intros; apply bool_functors_agree; intro; reflexivity.
  - exists preorder_unit. intros P Q f x; reflexivity.
Defined.
