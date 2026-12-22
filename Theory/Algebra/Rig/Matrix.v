Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Propositional.
Require Import Category.Structure.Preadditive.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Cartesian.
Require Import Category.Structure.Cocartesian.
Require Import Category.Structure.Semiadditive.
Require Import Category.Theory.Algebra.Rig.
Require Export Category.Instance.Matr.
Require Import Category.Instance.Matr.GL.

(** * Square matrices (Seven Sketches, Example 5.40 and Exercise 5.41)

    Make the existing rectangular matrix category preadditive by adding
    entries. Its endomorphism rig at n is then the required square matrix
    rig, also for n = 0. Composition in [Matr] uses [fin_sum_swap] for
    associativity and [fin_sum_delta_l] and [fin_sum_delta_r] for the
    unit laws. We re-export these general lemmas rather than repeating
    them for equal dimensions. Equality is pointwise throughout.
    The two column selectors below do not commute whenever there are
    two distinct indices and one differs from zero, even for commutative
    scalars. Neither size zero nor size one is covered by that claim.

    Only the binary comparison is bridged below, not a general theory
    of finite biproducts. *)

#[export] Instance fin_sum_Proper (R : RigObject) (n : nat) :
  Proper (pointwise_relation _ equiv ==> equiv) (@fin_sum R n) :=
  @fin_sum_respects R n.

#[local] Obligation Tactic := idtac.
Program Definition Matr_Preadditive (R : RigObject) : Preadditive (Matr R) := {|
  padd := fun _ _ A B i j => rig_add R (A i j) (B i j);
  pzero := fun _ _ i j => rig_zero R
|}.
Next Obligation.
  intros R x y A A' HA B B' HB i j. apply rig_add_respects; auto.
Qed.
Next Obligation. intros R x y A B C i j. apply rig_add_assoc. Qed.
Next Obligation. intros R x y A B i j. apply rig_add_comm. Qed.
Next Obligation. intros R x y A i j. apply rig_add_zero_l. Qed.
Next Obligation.
  intros R x y z H A B i j. simpl.
  etransitivity; [| apply fin_sum_add].
  apply fin_sum_respects. intro k. apply rig_distr_l.
Qed.
Next Obligation.
  intros R x y z A B H i j. simpl.
  etransitivity; [| apply fin_sum_add].
  apply fin_sum_respects. intro k. apply rig_distr_r.
Qed.
Next Obligation.
  intros R x y z A i j. simpl.
  etransitivity; [| apply (fin_sum_zero R (n:=y))].
  apply fin_sum_respects. intro k. apply rig_mul_zero_l.
Qed.
Next Obligation.
  intros R x y z A i j. simpl.
  etransitivity; [| apply (fin_sum_zero R (n:=y))].
  apply fin_sum_respects. intro k. apply rig_mul_zero_r.
Qed.

Definition SqMat (R : RigObject) (n : nat) := Matrix R n n.
#[export] Instance SqMat_Setoid (R : RigObject) (n : nat) : Setoid (SqMat R n) :=
  @homset (Matr R) n n.

Definition SqMat_Rig (R : RigObject) (n : nat) : RigObject :=
  @EndRig (Matr R) (Matr_LocallyPropositional R) (Matr_Preadditive R) n.

Section Entries.
  Context (R : RigObject) (n : nat).
  Local Abbreviation M := (SqMat_Rig R n).

  (** These are the existing rig instances, at the square matrix setoid. *)
  Example sqmat_add_proper : Proper (equiv ==> equiv ==> equiv) (rig_add M) :=
    rig_add_respects M.
  Example sqmat_mul_proper : Proper (equiv ==> equiv ==> equiv) (rig_mul M) :=
    rig_mul_respects M.

  Example sqmat_add_entry (A B : SqMat R n) (i j : Fin.t n) :
    rig_add M A B i j ≈ rig_add R (A i j) (B i j) := reflexivity _.
  Example sqmat_mul_entry (A B : SqMat R n) (i j : Fin.t n) :
    rig_mul M A B i j ≈ fin_sum R (fun k => rig_mul R (A i k) (B k j)) := reflexivity _.
  Example sqmat_zero_entry (i j : Fin.t n) : rig_zero M i j ≈ rig_zero R := reflexivity _.
  Example sqmat_one_entry (i j : Fin.t n) : rig_one M i j ≈ delta R i j := reflexivity _.

  Lemma sqmat_delta_left (A : SqMat R n) : rig_mul M (@delta R n) A ≈ A.
  Proof. exact (rig_mul_one_l M A). Qed.
  Lemma sqmat_delta_right (A : SqMat R n) : rig_mul M A (@delta R n) ≈ A.
  Proof. exact (rig_mul_one_r M A). Qed.
End Entries.

(** Each row selects the same input coordinate. Applying two such
    matrices in succession retains the selector applied first. *)
Definition select_column (R : RigObject) {n : nat} (k : Fin.t n) : SqMat R n :=
  fun _ j => delta R k j.

Lemma select_column_product (R : RigObject) {n : nat} (k l : Fin.t n) :
  rig_mul (SqMat_Rig R n) (select_column R k) (select_column R l) ≈ select_column R l.
Proof.
  intros i j. exact (fin_sum_delta_l R k (fun _ => delta R l j)).
Qed.

Theorem sqmat_noncommuting (R : RigObject) {n : nat} (k l : Fin.t n)
    (different : k ≠ l) (nontrivial : rig_one R ≈ rig_zero R → False) :
  rig_mul (SqMat_Rig R n) (select_column R k) (select_column R l) ≈
  rig_mul (SqMat_Rig R n) (select_column R l) (select_column R k) → False.
Proof.
  intro H. apply nontrivial.
  transitivity (delta R l l); [symmetry; apply delta_refl |].
  transitivity (delta R k l); [| apply delta_neq; assumption].
  etransitivity; [symmetry; exact (select_column_product R k l k l) |].
  etransitivity; [exact (H k l) | exact (select_column_product R l k k l)].
Qed.

Local Abbreviation first := (@Fin.F1 1).
Local Abbreviation second := (Fin.FS (@Fin.F1 0)).
Definition pick_first := select_column Nat_Rig first.
Definition pick_second := select_column Nat_Rig second.

Example first_second_entry :
  rig_mul (SqMat_Rig Nat_Rig 2) pick_first pick_second first first = 0%nat := eq_refl.
Example second_first_entry :
  rig_mul (SqMat_Rig Nat_Rig 2) pick_second pick_first first first = 1%nat := eq_refl.

Theorem SqMat_not_commutative :
  rig_mul (SqMat_Rig Nat_Rig 2) pick_first pick_second ≈
  rig_mul (SqMat_Rig Nat_Rig 2) pick_second pick_first → False.
Proof. intro H. specialize (H first first). discriminate. Qed.

(** Take the two summands to be the same object x. Entries then live
    in its endomorphism rig. Off the diagonal, [pzero_zero_mor] identifies
    the additive zero with the arrow through the zero object. *)
Section BinaryComparison.
  Context {C : Category} `{Z : @ZeroObject C} `{HC : @Cartesian C}
    `{HD : @Cocartesian C} `{LP : @LocallyPropositional C} `{P : @Preadditive C} (x : C).
  Local Abbreviation I2 := (rig_one (SqMat_Rig (EndRig P x) 2)).

  Lemma comparison_11 : exl ∘ can_comparison x x ∘ inl ≈ I2 first first.
  Proof. apply exl_can_inl. Qed.
  Lemma comparison_21 : exr ∘ can_comparison x x ∘ inl ≈ I2 second first.
  Proof. etransitivity; [apply exr_can_inl | symmetry; apply pzero_zero_mor]. Qed.
  Lemma comparison_12 : exl ∘ can_comparison x x ∘ inr ≈ I2 first second.
  Proof. etransitivity; [apply exl_can_inr | symmetry; apply pzero_zero_mor]. Qed.
  Lemma comparison_22 : exr ∘ can_comparison x x ∘ inr ≈ I2 second second.
  Proof. apply exr_can_inr. Qed.
End BinaryComparison.
