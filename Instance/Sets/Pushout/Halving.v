Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Structure.Terminal.
Require Import Category.Structure.Pushout.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Pushout.
Require Import Stdlib.Arith.PeanoNat.

(** Seven Sketches, Example 6.29. The two maps are floor(n/2) and
    floor((n+1)/2). Even inputs identify corresponding points; odd
    inputs connect each point on the left with its successor on the right. *)
Definition halving_nat : Sets := {| carrier := nat; is_setoid := eq_Setoid nat |}.

Definition half_down : halving_nat ~{Sets}~> halving_nat.
Proof. exact {| morphism := Nat.div2 |}. Defined.

Definition half_up : halving_nat ~{Sets}~> halving_nat.
Proof. exact {| morphism := fun n => Nat.div2 (S n) |}. Defined.

Lemma halving_formulas (n : nat) :
  half_down n = (n / 2)%nat ∧ half_up n = ((n + 1) / 2)%nat.
Proof. rewrite Nat.add_1_r. split; apply Nat.div2_div. Qed.

Lemma halving_even (n : nat) :
  pushout_eq half_down half_up (Datatypes.inl n) (Datatypes.inr n).
Proof.
  pose proof (po_glue half_down half_up (2 * n)%nat) as E.
  change (pushout_eq half_down half_up (Datatypes.inl (Nat.div2 (2 * n)))
    (Datatypes.inr (Nat.div2 (S (2 * n))))) in E.
  now rewrite Nat.div2_double, Nat.div2_succ_double in E.
Qed.

Lemma halving_odd (n : nat) :
  pushout_eq half_down half_up (Datatypes.inl n) (Datatypes.inr (S n)).
Proof.
  pose proof (po_glue half_down half_up (S (2 * n))) as E.
  change (pushout_eq half_down half_up (Datatypes.inl (Nat.div2 (S (2 * n))))
    (Datatypes.inr (S (Nat.div2 (2 * n))))) in E.
  now rewrite Nat.div2_double, Nat.div2_succ_double in E.
Qed.

Lemma halving_collapse (x : carrier (pushout_apex (pushout half_down half_up))) :
  pushout_eq half_down half_up (Datatypes.inl 0%nat) x.
Proof.
  assert (L : ∀ n : nat, pushout_eq half_down half_up (Datatypes.inl 0%nat) (Datatypes.inl n)).
  { induction n as [|n IH].
    - apply pushout_eq_refl.
    - eapply po_trans; [exact IH |].
      eapply po_trans; [apply halving_odd | apply po_sym, halving_even]. }
  destruct x as [n|n].
  - apply L.
  - eapply po_trans; [apply L | apply halving_even].
Qed.

Theorem halving_pushout_terminal :
  @IsTerminalObj Sets (pushout_apex (pushout half_down half_up)).
Proof.
  intro X. unshelve refine (Build_Unique _ _ _ {| morphism := fun _ => Datatypes.inl 0%nat |} _ _).
  - intros x y _. apply pushout_eq_refl.
  - exact I.
  - intros v _ x. apply halving_collapse.
Qed.
