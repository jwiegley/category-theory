Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Construction.Opposite.
Require Import Category.Structure.Terminal.
Require Import Category.Structure.Initial.
Require Import Category.Structure.Cartesian.
Require Import Category.Structure.Cocartesian.
Require Import Category.Structure.Limit.
Require Import Category.Structure.Limit.Preservation.
Require Import Category.Instance.Discrete.
Require Import Category.Instance.Proset.Order.
Require Import Category.Instance.Proset.Limit.
Require Import Category.Instance.Poset.Divisibility.
Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Lists.List.

(** * Regression checks for the divisibility order (#758) *)
Local Open Scope nat_scope.

(** Resolve the exported structures, not the witnesses by name. *)
Example divisibility_top : @terminal_obj Divisibility_Proset _ = 0 := eq_refl.
Example divisibility_bottom : @initial_obj Divisibility_Proset _ = 1 := eq_refl.

Example divides_zero (n : nat) : n ~{Divisibility_Proset}~> 0%nat :=
  @one Divisibility_Proset _ n.

Example zero_divides_only_zero (n : nat) :
  (0%nat ~{Divisibility_Proset}~> n) ↔ (n = 0).
Proof.
  split.
  - exact (Nat.divide_0_l n).
  - intros ->. exact (divides_zero 0).
Qed.

Example zero_divisor_test :
  (divisibilityb 0 0, divisibilityb 0 1, divisibilityb 1 0) =
  (true, false, true) := eq_refl.

(** The two arrow tests 2 → 4 and 2 → 0 distinguish all four orders. *)
Example usual_order_tests :
  (2%nat ~{Nat_TotalOrder_Category}~> 4%nat) ∧
  ¬ (2%nat ~{Nat_TotalOrder_Category}~> 0%nat).
Proof. split; [apply Nat.leb_le; reflexivity | exact (Nat.nle_succ_0 1)]. Qed.

Example discrete_order_tests :
  (¬ (2%nat ~{DiscreteCat nat}~> 4%nat)) ∧ ¬ (2%nat ~{DiscreteCat nat}~> 0%nat).
Proof. split; discriminate. Qed.

Example reverse_order_tests :
  (¬ (2%nat ~{Nat_TotalOrder_Category^op}~> 4%nat)) ∧
  (2%nat ~{Nat_TotalOrder_Category^op}~> 0%nat).
Proof.
  split.
  - intro h. discriminate (proj2 (Nat.leb_le 4 2) h).
  - exact (Nat.le_0_l 2).
Qed.

Example divisibility_order_tests :
  (2%nat ~{Divisibility_Proset}~> 4%nat) ∧ (2%nat ~{Divisibility_Proset}~> 0%nat) :=
  (two_divides_four, divides_zero 2).

(** Even the full arrow list on the interval, not just its Hasse edges,
    leaves 2 and 3 incomparable. *)
Example divisibility_interval_not_total :
  (forall a b, In a divisibility_vertices -> In b divisibility_vertices ->
     In (a,b) divisibility_arrows \/ In (b,a) divisibility_arrows) -> False.
Proof.
  intro H.
  assert (H2 : In 2 divisibility_vertices) by (cbn; auto).
  assert (H3 : In 3 divisibility_vertices) by (cbn; auto).
  specialize (H 2 3 H2 H3). rewrite !divisibility_arrows_spec in H.
  destruct H as [[_ h]|[_ h]].
  - exact (two_does_not_divide_three h).
  - exact (three_does_not_divide_two h).
Qed.

Example divisibility_product (a b : nat) :
  @product_obj Divisibility_Proset _ a b = Nat.gcd a b := eq_refl.

Example divisibility_coproduct (a b : nat) :
  @Coprod Divisibility_Proset _ a b = Nat.lcm a b := eq_refl.

Example divisibility_meet_zero (n : nat) :
  @product_obj Divisibility_Proset _ 0%nat n = n := eq_refl.

Example divisibility_join_zero (n : nat) :
  @product_obj (Divisibility_Proset^op) _ 0%nat n = 0 := eq_refl.

(** The arithmetic formulations are convertible to the #422 statements. *)
Example divisibility_glb {J : Category} (F : J ⟶ Divisibility_Proset) (m : nat) :
  IsALimit F m ↔ IsGLB Nat.divide (fobj[F]) m := divisibility_limit_iff_gcd F m.

Example divisibility_lub {J : Category} (F : J ⟶ Divisibility_Proset) (m : nat) :
  IsAColimit F m ↔ IsLUB Nat.divide (fobj[F]) m := divisibility_colimit_iff_lcm F m.

Definition empty_divisibility_diagram : DiscreteCat False ⟶ Divisibility_Proset :=
  DiscreteCat_Functor (C:=Divisibility_Proset) (@empty_family nat).

Example divisibility_empty_limit : IsALimit empty_divisibility_diagram 0%nat :=
  snd (divisibility_glb empty_divisibility_diagram 0)
    (fst (greatest_iff_empty_glb Nat.divide 0) divides_zero).

Example divisibility_empty_colimit : IsAColimit empty_divisibility_diagram 1%nat :=
  snd (divisibility_lub empty_divisibility_diagram 1)
    (fst (least_iff_empty_lub Nat.divide 1) Nat.divide_1_l).

(** Compare the binary structures with the arbitrary-diagram results.
    The legs alone do not suffice: 1 is a common divisor and 0 a common
    multiple of 6 and 10, but neither has the required universal property. *)
Definition six_and_ten : DiscreteCat bool ⟶ Divisibility_Proset :=
  DiscreteCat_Functor (C:=Divisibility_Proset) (pair_family 6 10).

Example six_and_ten_limit : IsALimit six_and_ten 2%nat :=
  snd (divisibility_limit_iff_gcd six_and_ten 2)
    (cartesian_product_IsGLB divisibility_preorder Divisibility_Cartesian 6 10).

Example six_and_ten_colimit : IsAColimit six_and_ten 30%nat :=
  snd (divisibility_colimit_iff_lcm six_and_ten 30)
    (cocartesian_coproduct_IsLUB divisibility_preorder Divisibility_Cocartesian 6 10).

Example six_and_ten_not_one : IsALimit six_and_ten 1%nat → False.
Proof.
  intro L.
  pose proof (fst (divisibility_limit_iff_gcd six_and_ten 1) L) as G.
  pose proof (fst (divisibility_limit_iff_gcd six_and_ten 2) six_and_ten_limit) as H.
  discriminate (proj2 (divisibilityb_spec 2 1) (snd G 2 (fst H))).
Qed.

Example six_and_ten_not_zero : IsAColimit six_and_ten 0%nat → False.
Proof.
  intro L.
  pose proof (fst (divisibility_colimit_iff_lcm six_and_ten 0) L) as G.
  pose proof (fst (divisibility_colimit_iff_lcm six_and_ten 30) six_and_ten_colimit) as H.
  discriminate (fst (zero_divides_only_zero 30) (snd G 30 (fst H))).
Qed.

(** Non-discrete shape: the identity diagram contains every divisibility
    arrow. Its gcd is one and its lcm is zero. *)
Example divisibility_id_limit : IsALimit (@Id Divisibility_Proset) 1%nat :=
  snd (divisibility_limit_iff_gcd (@Id Divisibility_Proset) 1)
    (Nat.divide_1_l, fun n H => H 1%nat).

Example divisibility_id_colimit : IsAColimit (@Id Divisibility_Proset) 0%nat :=
  snd (divisibility_colimit_iff_lcm (@Id Divisibility_Proset) 0)
    (Nat.divide_0_r, fun n H => H 0%nat).
