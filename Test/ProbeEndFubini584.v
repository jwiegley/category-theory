Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Construction.Product.
Require Import Category.Construction.Opposite.
Require Import Category.Functor.Diagonal.
Require Import Category.Instance.Parallel.
Require Import Category.Instance.Two.Discrete.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.End.
Require Import Category.Instance.Sets.Coend.
Require Import Category.Structure.End.
Require Import Category.Structure.Wedge.
Require Import Category.Structure.Coend.
Require Import Category.Structure.End.Parameter.
Require Category.Theory.Coend.Fubini.
Require Import Category.Structure.End.Fubini.
Require Import Category.Theory.Coend.Fubini.Recovery.

Local Abbreviation C := Parallel.
Local Abbreviation D := Two_Discrete.
Local Abbreviation P := (C ∏ D)%category.
Definition bool_integrand : P^op ∏ P ⟶ Sets := @Diagonal Sets (P^op ∏ P) bool_setoid_object.
Local Abbreviation H := bool_integrand.
Local Abbreviation K := (fubini_swap H).
Local Abbreviation E := (fun z => Sets_End (fibre (fubini_reindex H) z)).
Local Abbreviation F := (fun z => Sets_End (fibre (fubini_reindex K) z)).
Local Abbreviation U := (fubini_outer H E).
Local Abbreviation V := (fubini_outer K F).

Definition constant_end_family (b : bool) : end_family H :=
  ((fun _ => b); fun _ _ _ => eq_refl).

Example end_interchange_keeps_coordinate (b : bool) :
  end_projection (fibre (fubini_reindex K) (TwoDY,TwoDY)) ParX
    (end_projection V TwoDY
      (to (end_interchange H E F (Sets_End U) (Sets_End V))
        (to (end_fubini H E (Sets_End H) (Sets_End U)) (constant_end_family b)))) = b.
Proof.
  transitivity (end_projection (fibre (fubini_reindex H) (ParX,ParX)) TwoDY
    (end_projection U ParX
      (to (end_fubini H E (Sets_End H) (Sets_End U)) (constant_end_family b)))).
  - exact (end_interchange_leg H E F (Sets_End U) (Sets_End V) ParX TwoDY _).
  - exact (end_fubini_leg H E (Sets_End H) (Sets_End U) ParX TwoDY _).
Qed.

Local Abbreviation J := (coend_fubini_swapped H).
Local Abbreviation CE := (fun z => SetsCoend (coend_fubini_fibre H z)).
Local Abbreviation CF := (fun z => SetsCoend (coend_fubini_fibre J z)).
Local Abbreviation CU := (@coend_outer C D Sets H CE).
Local Abbreviation CV := (@coend_outer D C Sets J CF).

Example coend_interchange_keeps_generator (b : bool) :
  to (@coend_interchange C D Sets H CE CF (SetsCoend CU) (SetsCoend CV))
    (ci CU ParX (ci (coend_fubini_fibre H (ParX,ParX)) TwoDY b)) ≈
  ci CV TwoDY (ci (coend_fubini_fibre J (TwoDY,TwoDY)) ParX b).
Proof. exact (@coend_interchange_inj C D Sets H CE CF (SetsCoend CU) (SetsCoend CV) ParX TwoDY b). Qed.

Example fubini_recovery_on_generator (b : bool) :
  to (sets_fubini_recovered H) (ci H (ParY,TwoDX) b) ≈
  to (Category.Theory.Coend.Fubini.coend_fubini H) (ci H (ParY,TwoDX) b).
Proof. exact (sets_fubini_recovers_to H (ci H (ParY,TwoDX) b)). Qed.

Example fubini_separated_universes@{c d x h +| c < d, d < x +}
  {A : Category@{c h h}} {B : Category@{d h h}} {X : Category@{x h h}}
  (T : (A ∏ B)^op ∏ (A ∏ B) ⟶ X)
  (e : ∀ z, End (fibre (fubini_reindex T) z))
  (a : End T) (b : End (fubini_outer T e)) : a ≅[X] b := end_fubini T e a b.
