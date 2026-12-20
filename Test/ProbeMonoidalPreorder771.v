Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Instance.Proset.
Require Import Category.Structure.Monoidal.Strict.
Require Import Category.Structure.Monoidal.Symmetric.
Require Import Stdlib.Classes.Equivalence.
Require Import Stdlib.Relations.Relation_Definitions.
Require Import Category.Structure.Monoidal.Preorder.Weak.
Require Import Category.Structure.Monoidal.Preorder.

Section Sharing.
  Context {A : Type} {R : relation A} {P : PreOrder R}
          (D : SymmetricMonoidalPreorder P).

  Example weakening_unit : weak_unit (strict_to_weak D) = @smp_unit _ _ _ D := eq_refl.
  Example weakening_tensor : weak_tensor (strict_to_weak D) = @smp_tensor _ _ _ D := eq_refl.
  Example weak_base : smp_monoidal D = weak_preorder_monoidal (strict_to_weak D) := eq_refl.
  Example weak_symmetry : smp_symmetric D = weak_preorder_symmetric (strict_to_weak D) := eq_refl.
  Example symmetric_base :
    @braided_is_monoidal _ (@symmetric_is_braided _ (smp_symmetric D)) =
    smp_monoidal D := eq_refl.
  Example strict_base :
    @strict_is_monoidal _ (smp_strict D) = smp_monoidal D := eq_refl.
  Example strict_commutative : StrictTensorCommutative (smp_strict D) := smp_commutative D.
  Example symmetric_commutative (x y : A) :
    (x ⨂[smp_symmetric D] y)%object = (y ⨂[smp_symmetric D] x)%object :=
    @strict_comm_obj _ (smp_strict D) (smp_commutative D) x y.
End Sharing.

Example add_monoidal : @Monoidal LessThanEqualTo_Category := smp_monoidal nat_addition.
Example add_symmetric : @SymmetricMonoidal LessThanEqualTo_Category := smp_symmetric nat_addition.
Example add_strict : @StrictMonoidal LessThanEqualTo_Category := smp_strict nat_addition.
Example add_commutative : StrictTensorCommutative add_strict := smp_commutative nat_addition.
Example add_unit_obj : @I _ add_monoidal = 0%nat := eq_refl.
Example add_tensor_obj (x y : nat) : (x ⨂[add_monoidal] y)%object = (x + y)%nat := eq_refl.


Require Import Category.Theory.Skeleton.
Require Import Category.Structure.Thin.
Require Import Category.Instance.Proset.Skeletal.
Require Import Stdlib.Arith.PeanoNat.

Section RoundTrips.
  Context {A : Type} {R : relation A} {P : PreOrder R} (Sk : Skeletal (Proset P)).
  Context (D : SymmetricMonoidalPreorder P) (S : @SymmetricMonoidal (Proset P)).
  Let maps := skeletal_smp_iff_symmetric Sk.
  Let D' := snd maps (fst maps D).
  Let S' := fst maps (snd maps S).

  Example strict_unit_back : @smp_unit _ _ _ D' = @smp_unit _ _ _ D := eq_refl.
  Example strict_tensor_back : @smp_tensor _ _ _ D' = @smp_tensor _ _ _ D := eq_refl.
  Example weak_unit_back : @I _ S' = @I _ S := eq_refl.
  Example weak_tensor_back (x y : A) : (x ⨂[S'] y)%object = (x ⨂[S] y)%object := eq_refl.
End RoundTrips.

Definition recovered_addition : SymmetricMonoidalPreorder Nat.le_preorder :=
  smp_of_symmetric Nat_le_Skeletal (smp_symmetric nat_addition).
Example recovered_zero : @smp_unit _ _ _ recovered_addition = 0%nat := eq_refl.
Example recovered_plus : @smp_tensor _ _ _ recovered_addition = Nat.add := eq_refl.

Section Reflection.
  Context {C : Category} (M : @Monoidal C) (S : @SymmetricMonoidal C).
  Example reflected_monoidal : @Monoidal (Proset (thin_PreOrder C)) := hom_preorder_monoidal M.
  Example reflected_symmetric : @SymmetricMonoidal (Proset (thin_PreOrder C)) := hom_preorder_symmetric S.
  Example reflected_unit : @I _ reflected_monoidal = @I _ M := eq_refl.
  Example reflected_tensor (x y : C) :
    (x ⨂[reflected_monoidal] y)%object = (x ⨂[M] y)%object := eq_refl.
  Example reflected_base :
    @braided_is_monoidal _ (@symmetric_is_braided _ reflected_symmetric) =
    hom_preorder_monoidal S := eq_refl.
End Reflection.


Require Import Stdlib.Classes.RelationClasses.

Definition chaotic (x y : bool) : Prop := True.
Definition chaotic_order : RelationClasses.PreOrder chaotic.
Proof. constructor; unfold chaotic; auto. Defined.
Definition weak_left : WeakSymmetricMonoidalPreorder chaotic_order.
Proof.
  refine {| weak_unit := false; weak_tensor := fun x y => x |};
    unfold mutual_order, chaotic; intros; auto.
Defined.
Example weak_left_unit_not_equal : weak_tensor weak_left (weak_unit weak_left) true <> true.
Proof. discriminate. Qed.
Example weak_left_not_skeletal : Skeletal (Proset chaotic_order) -> False.
Proof.
  intro H.
  pose proof (H false true (@thin_iso (Proset chaotic_order)
    (fun _ _ _ _ => Logic.I) false true Logic.I Logic.I)).
  discriminate.
Qed.

Require Import Stdlib.Lists.List.
Import ListNotations.
Require Import Category.Theory.Isomorphism.
Require Import Category.Structure.Monoidal.
Require Import Category.Structure.Monoidal.Braided.
Require Import Category.Structure.Monoidal.Preorder.Thin.

Definition words_rel := @eq (list bool).
Definition words_order : RelationClasses.PreOrder words_rel.
Proof. constructor; congruence. Defined.
Definition words_thin : Thin (Proset words_order).
Proof. unfold Thin; intros; exact Logic.I. Defined.
Definition words_data : ThinTensorData (Proset words_order).
Proof.
  refine (@Build_ThinTensorData (Proset words_order) [] (@app bool)
            (fun a b c d H K => f_equal2 (@app bool) H K) _ _ _ _ _ _).
  - intro x; reflexivity.
  - intro x; reflexivity.
  - intro x; apply app_nil_r.
  - intro x; symmetry; apply app_nil_r.
  - intros x y z; symmetry; apply app_assoc.
  - intros x y z; apply app_assoc.
Defined.
Definition words_monoidal := thin_monoidal_of_data words_thin words_data.
Lemma word_tensor_noncommutative : [true] ++ [false] <> [false] ++ [true].
Proof. discriminate. Qed.
Lemma words_no_symmetric_extension (S : @SymmetricMonoidal (Proset words_order)) :
  @braided_is_monoidal _ (@symmetric_is_braided _ S) = words_monoidal -> False.
Proof.
  intro H.
  pose proof (@braid (Proset words_order) (@symmetric_is_braided _ S) [true] [false]) as E.
  change (([true] ⨂[@braided_is_monoidal _ (@symmetric_is_braided _ S)] [false])%object
        ~{Proset words_order}~>
          ([false] ⨂[@braided_is_monoidal _ (@symmetric_is_braided _ S)] [true])%object) in E.
  rewrite H in E.
  exact (word_tensor_noncommutative E).
Qed.

Require Import Category.Structure.Terminal.

(** Addition is not the cartesian example: its unit is not terminal. *)
Example addition_unit_not_terminal :
  @IsTerminalObj LessThanEqualTo_Category 0%nat -> False.
Proof.
  intro H.
  pose proof (@is_terminal_one LessThanEqualTo_Category 0%nat H 1%nat) as E.
  inversion E.
Qed.

Section SkeletonBridge.
  Context {A : Type} {R : relation A} {P : PreOrder R}
    (Sk : Skeletal (Proset P)) (W : WeakSymmetricMonoidalPreorder P).
  Example skeletal_recovery_unit :
    @smp_unit _ _ _ (skeletal_weak_to_strict Sk W) = weak_unit W := eq_refl.
  Example skeletal_recovery_tensor :
    @smp_tensor _ _ _ (skeletal_weak_to_strict Sk W) = weak_tensor W := eq_refl.
End SkeletonBridge.

Section ThinReading.
  Context {C : Category} (T : Thin C) (x y : C).
  Example two_way_arrows : (x ≅ y) ↔ ((x ~> y) ∧ (y ~> x)) :=
    thin_iso_iff_homs T x y.
  Example two_way_inhabited :
    inhabited (x ≅ y) <-> thin_preorder C x y /\ thin_preorder C y x :=
    inhabited_iso_iff_thin_preorder T x y.
  Example hom_relation_means_arrow : thin_preorder C x y <-> inhabited (x ~> y) :=
    iff_refl _.
End ThinReading.
