Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Structure.Thin.
Require Import Category.Structure.Monoidal.
Require Import Category.Structure.Monoidal.Symmetric.
Require Import Category.Structure.Monoidal.Internal.Product.
Require Import Category.Construction.Enriched.
Require Import Category.Instance.Cat.
Require Import Category.Instance.Ordinal.
Require Import Category.Instance.Proset.Order.
Require Import Category.Instance.Three.
Require Import Category.Instance.Three.Monoidal.
Require Import Category.Construction.Enriched.Three.
From Stdlib Require Import Lia List.
Import ListNotations.

(** Boundaries of #779: Seven Sketches Exercises 2.34 and 2.61. *)

Check (Three_Chain_thin : Thin Three_Chain).
Check (ArrowsOnly_Three_iso : ArrowsOnly_Three ≅[Cat] Three_Chain).
Check (Three_SymmetricMonoidal : @SymmetricMonoidal Three_Chain).

Example three_bridge : Three_SymmetricMonoidal =
  @CC_SymmetricMonoidal Three_Chain Three_Cartesian Three_Terminal := eq_refl.

Example three_table :
  map (fun x => map (fun y => ord_val (three_min x y))
    [three_no; three_maybe; three_yes]) [three_no; three_maybe; three_yes]
  = [[0; 0; 0]; [0; 1; 1]; [0; 1; 2]]%nat := eq_refl.

Example three_strict : thin_preorder (Ordinal 3) three_yes three_maybe -> False.
Proof. intro h; apply three_le_iff in h; cbn in h; lia. Qed.

(* A grading with an uncertain diagonal is no enriched category. *)
Example three_uncertain_diagonal (G : ThreeGraded) (x : tg_carrier G) :
  tg_grade G x x = three_maybe -> False.
Proof. rewrite (tg_refl G x); discriminate. Qed.

(* maybe-then-yes compels at least maybe. *)
Example three_chained (E : @Enriched Three_Chain Three_Monoidal) (x y z : E) :
  @ehom _ _ E x y = three_maybe -> @ehom _ _ E y z = three_yes ->
  thin_preorder (Ordinal 3) three_maybe (@ehom _ _ E x z).
Proof.
  intros p q; pose proof (tg_trans (ThreeGraded_of_Enriched E) x y z) as h.
  cbn in h; rewrite p, q in h; exact h.
Qed.

Example suspects_matrix :
  map (fun x => map (fun y => ord_val (@ehom _ _ Suspects_Enriched x y))
    [Ann; Bob; Cy]) [Ann; Bob; Cy]
  = [[2; 1; 1]; [0; 2; 2]; [0; 0; 2]]%nat := eq_refl.
