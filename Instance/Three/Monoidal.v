Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Structure.Thin.
Require Import Category.Structure.Terminal.
Require Import Category.Structure.Cartesian.
Require Import Category.Structure.Monoidal.
Require Import Category.Structure.Monoidal.Symmetric.
Require Import Category.Structure.Monoidal.Internal.Product.
Require Import Category.Structure.Monoidal.Preorder.
Require Import Category.Instance.Ordinal.
Require Import Category.Instance.Proset.
Require Import Category.Instance.Proset.Order.
Require Import Category.Instance.Three.
From Stdlib Require Import Arith.PeanoNat Lia.

(** * The three-element chain under min

    Seven Sketches Exercise 2.34 (printed p. 54). [three_min] is the full
    3x3 table. It is the binary product of the chain and [three_yes] is
    terminal, so [Three_SymmetricMonoidal] is an instance of the general
    [CC_SymmetricMonoidal]. The clauses of Definition 2.2 are the lemmas
    [three_min_monotone], [three_min_unit_left] and [_right],
    [three_min_assoc] and [three_min_comm], collected in
    [Three_MonoidalPreorder]; unit and tensor of the two agree by
    conversion. *)

Definition three_min (x y : Ord_obj 3) : Ord_obj 3 :=
  match ord_val x, ord_val y with
  | 0, 0 => three_no    | 0, 1 => three_no    | 0, _ => three_no
  | 1, 0 => three_no    | 1, 1 => three_maybe | 1, _ => three_maybe
  | _, 0 => three_no    | _, 1 => three_maybe | _, _ => three_yes
  end%nat.

Lemma three_min_val (x y : Ord_obj 3) :
  ord_val (three_min x y) = Nat.min (ord_val x) (ord_val y).
Proof.
  destruct (three_cases x) as [[->| ->]| ->], (three_cases y) as [[->| ->]| ->];
    reflexivity.
Qed.

Ltac three_order :=
  repeat match goal with
  | [ H : thin_preorder (Ordinal 3) _ _ |- _ ] => apply three_le_iff in H
  end;
  first [ apply three_le_iff | apply ord_obj_eq ];
  rewrite ?three_min_val in *;
  unfold three_no, three_maybe, three_yes, ord3_0, ord3_1, ord3_2 in *;
  cbn [ord_val] in *; lia.

Lemma three_yes_top (x : Ord_obj 3) : thin_preorder (Ordinal 3) x three_yes.
Proof. pose proof (le_t_to_le (ord_bound x)); three_order. Qed.

#[export] Instance Three_Cartesian : @Cartesian Three_Chain.
Proof.
  unshelve refine (@Build_Cartesian Three_Chain three_min _ _ _ _ _).
  - intros x y z f g; simpl in *; three_order.
  - intros x y; simpl; three_order.
  - intros x y; simpl; three_order.
  - intros; intros ? ? ? ? ? ?; apply (proset_thin three_order).
  - intros; split; intros; try split; apply (proset_thin three_order).
Defined.

#[export] Instance Three_Terminal : @Terminal Three_Chain.
Proof.
  unshelve refine (@Build_Terminal Three_Chain three_yes three_yes_top _).
  intros; apply (proset_thin three_order).
Defined.

Definition Three_SymmetricMonoidal : @SymmetricMonoidal Three_Chain :=
  @CC_SymmetricMonoidal Three_Chain Three_Cartesian Three_Terminal.
Definition Three_Monoidal : @Monoidal Three_Chain :=
  @CC_Monoidal Three_Chain Three_Cartesian Three_Terminal.

Lemma three_min_monotone (x y z w : Ord_obj 3) :
  thin_preorder (Ordinal 3) x y -> thin_preorder (Ordinal 3) z w ->
  thin_preorder (Ordinal 3) (three_min x z) (three_min y w).
Proof. intros; three_order. Qed.
Lemma three_min_unit_left (x : Ord_obj 3) : three_min three_yes x = x.
Proof. pose proof (le_t_to_le (ord_bound x)); three_order. Qed.
Lemma three_min_unit_right (x : Ord_obj 3) : three_min x three_yes = x.
Proof. pose proof (le_t_to_le (ord_bound x)); three_order. Qed.
Lemma three_min_assoc (x y z : Ord_obj 3) :
  three_min (three_min x y) z = three_min x (three_min y z).
Proof. three_order. Qed.
Lemma three_min_comm (x y : Ord_obj 3) : three_min x y = three_min y x.
Proof. three_order. Qed.

Definition Three_MonoidalPreorder : SymmetricMonoidalPreorder three_order :=
  symmetric_monoidal_preorder three_order three_yes three_min
    three_min_monotone three_min_unit_left three_min_unit_right
    three_min_assoc three_min_comm.

Example three_bridge_unit :
  @I _ Three_Monoidal = @smp_unit _ _ _ Three_MonoidalPreorder := eq_refl.
Example three_bridge_tensor (x y : Three_Chain) :
  (x ⨂[Three_Monoidal] y)%object = @smp_tensor _ _ _ Three_MonoidalPreorder x y
  := eq_refl.
