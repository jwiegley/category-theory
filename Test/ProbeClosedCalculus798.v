Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Adjunction.
Require Import Category.Instance.Proset.
Require Import Category.Instance.Proset.Order.
Require Import Category.Instance.Proset.Limit.
Require Import Category.Structure.Monoidal.Preorder.
Require Import Category.Structure.Monoidal.Preorder.Closed.
Require Import Category.Structure.Monoidal.StarAutonomous.
Require Import Category.Construction.Enriched.
Require Import Category.Test.ProbeClosedPreorder797.
Require Import Stdlib.Classes.RelationClasses.
Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.micromega.Lia.
Require Import Category.Structure.Monoidal.Preorder.Closed.Calculus.
Require Import Category.Structure.Monoidal.Closed.Composition.
Require Import Category.Construction.Enriched.Self.

Definition cost_pair (b : bool) : nat := if b then 3 else 8.
Definition cost_pair_join : IsLUB (fun x y : nat => (y <= x)%nat) cost_pair 3%nat.
Proof.
  split.
  - intros []; cbn [cost_pair]; unfold op_rel; lia.
  - intros n h. specialize (h true). cbn [cost_pair] in h. exact h.
Defined.

Example cost_join_transport :
  IsLUB (fun x y : nat => (y <= x)%nat)
    (fun b => (2 + cost_pair b)%nat) 5%nat :=
  tensor_left_preserves_join cost_addition cost_closed 2%nat cost_pair 3%nat cost_pair_join.

(** An infinite indexing type, not only a binary join. *)
Definition cost_infinite_join :
  IsLUB (fun x y : nat => (y <= x)%nat) (fun _ : nat => 3%nat) 3%nat.
Proof.
  split.
  - intros i. unfold op_rel. lia.
  - intros n h. exact (h 0%nat).
Defined.

Example cost_infinite_join_transport :
  IsLUB (fun x y : nat => (y <= x)%nat)
    (fun _ : nat => 5%nat) 5%nat :=
  tensor_left_preserves_join cost_addition cost_closed 2%nat
    (fun _ : nat => 3%nat) 3%nat cost_infinite_join.

Example cost_self_comp : (7 <= ((10-8) + (8-3)))%nat :=
  @ecompose _ _ (closed_preorder_self_enriched cost_addition cost_closed) 3%nat 8%nat 10%nat.

Example cost_eval_3_8 :
  (8 <= (3 + (8-3)))%nat := residual_eval cost_addition cost_closed 3%nat 8%nat.
Example cost_comp_3_8_10 :
  ((10-3) <= ((8-3) + (10-8)))%nat :=
  residual_compose cost_addition cost_closed 3%nat 8%nat 10%nat.
Example cost_book_monoidal_comp :
  ((10-3) <= ((8-3) + (10-8)))%nat :=
  @monoidal_internal_compose_book _ cost_SymMonClosed 3%nat 8%nat 10%nat.
Example cost_self_hom :
  @ehom _ _ (closed_preorder_self_enriched cost_addition cost_closed) 3%nat 8%nat = 5%nat := eq_refl.
Example cost_unit_iso : 7%nat ≅[Proset (flip_PreOrder Nat.le_preorder)] 7%nat :=
  unit_residual_iso cost_addition cost_closed 7%nat.
