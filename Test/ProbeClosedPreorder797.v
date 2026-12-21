Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Instance.Proset.
Require Import Category.Structure.Monoidal.Preorder.
Require Import Category.Structure.Monoidal.StarAutonomous.
Require Import Stdlib.Classes.RelationClasses.
Require Import Stdlib.Relations.Relation_Definitions.
Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.micromega.Lia.
Require Import Category.Structure.Monoidal.Preorder.Closed.

Section CheckData.
  Context {A : Type} {R : relation A} {P : PreOrder R}
          (D : SymmetricMonoidalPreorder P) (K : ClosedMonoidalPreorder P D).
  Example closed_same_symmetric :
    @smc_is_symmetric _ (closed_preorder_SymMonClosed D K) = smp_symmetric D := eq_refl.
  Example closed_same_hom :
    @exponent_obj _ (closed_preorder_SymMonClosed D K) = @cmp_hom A R P D K := eq_refl.
End CheckData.

(** Finite costs: the order is reversed, the tensor is addition and the
    residual is truncated subtraction.  This is the finite-natural part
    of the book's cost example, not the extended nonnegative reals. *)
Definition cost_addition : SymmetricMonoidalPreorder (flip_PreOrder Nat.le_preorder) :=
  symmetric_monoidal_preorder (flip_PreOrder Nat.le_preorder) 0%nat Nat.add
    (fun x y z w => Nat.add_le_mono y x w z) Nat.add_0_l Nat.add_0_r
    (fun x y z => eq_sym (Nat.add_assoc x y z)) Nat.add_comm.

Definition cost_closed : ClosedMonoidalPreorder (flip_PreOrder Nat.le_preorder) cost_addition :=
  closed_monoidal_preorder _ cost_addition (fun v w => (w - v)%nat)
    (fun a v w => iff_sym (Nat.le_sub_le_add_r w a v)).

Definition cost_SymMonClosed : @SymMonClosed (Proset (flip_PreOrder Nat.le_preorder)) :=
  closed_preorder_SymMonClosed cost_addition cost_closed.

Example cost_residual : @exponent_obj _ cost_SymMonClosed 3%nat 8%nat = 5%nat := eq_refl.
Example cost_truncated : @exponent_obj _ cost_SymMonClosed 8%nat 3%nat = 0%nat := eq_refl.


Example nat_addition_not_closed : ClosedMonoidalPreorder Nat.le_preorder nat_addition -> False.
Proof.
  intro H.
  pose proof (proj2 (@cmp_resid _ _ _ nat_addition H 0%nat 1%nat 0%nat) (Nat.le_0_l _)) as E.
  inversion E.
Qed.

Example cost_no_diagonal :
  (forall x : nat, x ~{Proset (flip_PreOrder Nat.le_preorder)}~> (x+x)%nat) -> False.
Proof.
  intro H. pose proof (H 1%nat) as E. change (2 <= 1)%nat in E. lia.
Qed.

Require Import Category.Theory.Functor.
Require Import Category.Theory.Adjunction.
Require Import Category.Adjunction.Choice.
Require Import Category.Instance.Proset.Galois.

Section Checks.
  Context {A : Type} {R : relation A} {P : PreOrder R}
          (D : SymmetricMonoidalPreorder P) (H : ClosedMonoidalPreorder P D).

  Example tensor_object (v a : A) :
    preorder_tensor_left D v a = smp_tensor a v := eq_refl.
  Example hom_object (v w : A) :
    preorder_hom_right D H v w = cmp_hom v w := eq_refl.
  Example hom_round_trip :
    @cmp_hom _ _ _ D (snd (closed_iff_tensor_has_right_adjoint D)
      (fst (closed_iff_tensor_has_right_adjoint D) H)) = @cmp_hom _ _ _ D H := eq_refl.
  Example chosen_right_object
      (U : forall v, HasRightAdjoint (preorder_tensor_left D v)) (v w : A) :
    @cmp_hom _ _ _ D (closed_of_tensor_right_adjoint D U) v w = projT1 (U v) w := eq_refl.

  Example forward (v : A) : preorder_tensor_left D v ⊣ preorder_hom_right D H v :=
    tensor_hom_adjunction D H v.
End Checks.
