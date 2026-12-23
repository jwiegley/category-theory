Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Algebra.Rig.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Matr.
Require Import Category.Instance.FinSet.
Require Import Category.Instance.Matr.PROP.
Require Import Category.Instance.SignalFlow.
Require Import Category.Instance.SignalFlow.Semantics.
Require Import Category.Instance.SignalFlow.Full.
Require Import Category.Instance.SignalFlow.Presentation.
Require Import Category.Construction.PROP.Term.
Require Import Category.Construction.PROP.TermEq.
Require Import Category.Construction.PROP.Presentation.
Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.micromega.Lia.
Require Import Category.Theory.Algebra.Rig.Zmod.
Local Open Scope nat_scope.

(** * Seven Sketches, Example 5.61 and Exercises 5.62–5.63

    On printed p. 171 the column (0,6) has two inputs and one output,
    not arity 0 → 2 as in #849. The first step is the counit part of
    the bimonoid law. Completeness could turn matrix checks into proofs
    of equality, but the first two exercises use explicit rewrites. *)
Local Notation "f ;; g" := (T_comp g f) (at level 60, right associativity).
Local Infix "+++" := T_tens (at level 50, left associativity).
Local Abbreviation T := (Term (SFSig Nat_Rig)).
Local Abbreviation E := (SFSMT Nat_Rig).
Local Abbreviation w := (@T_id (SFSig Nat_Rig) 1).
Local Abbreviation gain := (sf_amp Nat_Rig).
Local Abbreviation dup := (sf_copy Nat_Rig).
Local Abbreviation add := (sf_add Nat_Rig).
Local Abbreviation drop := (sf_discard Nat_Rig).
Local Abbreviation zero := (sf_zero Nat_Rig).

Definition original_561 : T 2 1 :=
  w +++ (gain 2 ;; dup) ;; (add ;; drop) +++ gain 3.
Definition distributed_561 : T 2 1 :=
  w +++ (gain 2 ;; dup) ;; (drop +++ drop) +++ gain 3.
Definition serial_561 : T 2 1 := drop +++ (gain 2 ;; gain 3).
Definition final_561 : T 2 1 := drop +++ gain 6.

Local Ltac same := apply TermEqW_refl.

Lemma distribute_discard : TermEqW E original_561 distributed_561.
Proof. apply TEW_comp; [apply TEW_tens; [apply TEW_ax; apply drop_add|same]|same]. Qed.

Lemma regroup_discard : TermEqW E ((drop +++ drop) +++ gain 3) (drop +++ (drop +++ gain 3)).
Proof.
  apply TEW_termeq. pose proof (TE_tens_assoc drop drop (gain 3)) as H.
  rewrite (Eqdep_dec.UIP_dec Nat.eq_dec (eq_sym (Nat.add_assoc 0 0 1)) eq_refl),
    (Eqdep_dec.UIP_dec Nat.eq_dec (Nat.add_assoc 1 1 1) eq_refl) in H. exact H.
Qed.

Lemma cancel_branch : TermEqW E (dup ;; drop +++ gain 3) (gain 3).
Proof.
  assert (H : TermEqW E (drop +++ gain 3) (drop +++ w ;; gain 3)).
  { eapply TEW_trans with (t := drop +++ w ;; T_id 0 +++ gain 3).
    - eapply TEW_trans; [|apply TEW_sym; apply TEW_termeq; apply TE_interchange].
      apply TEW_tens; apply TEW_sym; [apply TEW_termeq; apply TE_id_left|apply TEW_termeq; apply TE_id_right].
    - apply TEW_comp; [apply TEW_termeq; apply TE_tens_id0_left|same]. }
  eapply TEW_trans; [apply TEW_comp; [exact H|same]|].
  eapply TEW_trans; [apply TEW_termeq; apply TE_assoc|].
  eapply TEW_trans; [apply TEW_comp; [same|apply TEW_ax; apply copy_drop]|apply TEW_termeq; apply TE_id_right].
Qed.

Lemma cancel_copy : TermEqW E distributed_561 serial_561.
Proof.
  eapply TEW_trans; [apply TEW_comp; [apply regroup_discard|same]|].
  eapply TEW_trans; [apply TEW_termeq; exact (TE_interchange drop (drop +++ gain 3) w (gain 2 ;; dup))|].
  refine (TEW_tens E (w ;; drop) drop ((gain 2 ;; dup) ;; drop +++ gain 3)
    (gain 2 ;; gain 3) _ _); [apply TEW_termeq; apply TE_id_right|].
  eapply TEW_trans; [apply TEW_sym; apply TEW_termeq; apply TE_assoc|].
  apply TEW_comp; [apply cancel_branch|same].
Qed.

Lemma merge_gains : TermEqW E serial_561 final_561.
Proof.
  exact (TEW_tens E drop drop (gain 2 ;; gain 3) (gain 6)
    (TermEqW_refl E drop) (TEW_ax E _ _ (amp_mul Nat_Rig 2 3))).
Qed.

Theorem example_5_61_chain : TermEqW E original_561 final_561.
Proof.
  eapply TEW_trans; [exact distribute_discard|].
  eapply TEW_trans; [exact cancel_copy|exact merge_gains].
Qed.

Definition column_06 : Matrix Nat_Rig 2 1 := fun i _ => if Fin.eq_dec i Fin.F1 then 0 else 6.
Local Ltac cases_fin i :=
  match type of i with
  | Fin.t 0 => inversion i
  | Fin.t (S _) => let k := fresh in apply (Fin.caseS' i); [|intro k; cases_fin k]
  end.
Local Ltac entries := intros i j; cases_fin i; cases_fin j; lazy; reflexivity.

Example original_matrix : signal_matrix Nat_Rig original_561 ≈[Mat Nat_Rig] column_06.
Proof. entries. Qed.
Example final_matrix : signal_matrix Nat_Rig final_561 ≈[Mat Nat_Rig] column_06.
Proof. entries. Qed.

(** Exercise 5.62. Keep the fan-out, wiring and sums of Exercise 5.58,
    changing the internal gain layer, not merely the whole diagram by
    an identity. Include both orientations of the first display. *)
Definition alternative (m n : nat) (layer : T (m*n) (m*n)) : T m n :=
  fans Nat_Rig m n ;; layer ;; shuffle Nat_Rig m n ;; sums Nat_Rig m n.

Lemma change_gains {m n} (A : Matrix Nat_Rig m n) (layer : T (m*n) (m*n)) :
  TermEqW E (amplifiers Nat_Rig m n A) layer →
  TermEqW E (realize Nat_Rig A) (alternative m n layer).
Proof.
  intro H. apply TEW_comp; [apply TEW_comp; [same|exact H]|same].
Qed.

Local Abbreviation end0 := (@T_id (SFSig Nat_Rig) 0).
Local Abbreviation cut := (drop ;; zero).
Local Abbreviation twice := (dup ;; w +++ w ;; add).

Lemma two_wires : TermEqW E (gain 2) twice.
Proof.
  apply TEW_sym. eapply TEW_trans; [|apply TEW_ax; exact (amp_add Nat_Rig 1 1)].
  apply TEW_comp; [apply TEW_comp; [same|]|same].
  apply TEW_tens; apply TEW_sym; apply TEW_ax; apply amp_one.
Qed.

Definition row_alt := alternative 1 3 ((cut +++ (w +++ (twice +++ end0))) +++ end0).
Definition column_alt := alternative 3 1
  ((cut +++ end0) +++ ((w +++ end0) +++ ((twice +++ end0) +++ end0))).
Definition zero_alt := alternative 2 2
  ((cut +++ (cut +++ end0)) +++ ((cut +++ (cut +++ end0)) +++ end0)).
Definition rect_alt := alternative 2 3
  ((w +++ (twice +++ (gain 3 +++ end0))) +++
   ((gain 4 +++ (gain 5 +++ ((gain 2 ;; gain 3) +++ end0))) +++ end0)).

Local Ltac rewrite_gains :=
  apply change_gains; cbn [amplifiers gains];
  repeat first [apply TEW_tens | same | exact two_wires |
    exact (TEW_ax E _ _ (amp_zero Nat_Rig)) | exact (TEW_ax E _ _ (amp_one Nat_Rig)) |
    exact (TEW_sym E _ _ (TEW_ax E _ _ (amp_mul Nat_Rig 2 3)))].

Example exercise_5_62_row : TermEqW E (realize Nat_Rig row_012) row_alt.
Proof. rewrite_gains. Qed.
Example exercise_5_62_column : TermEqW E (realize Nat_Rig column_012) column_alt.
Proof. rewrite_gains. Qed.
Example exercise_5_62_zero : TermEqW E (realize Nat_Rig square_zero) zero_alt.
Proof. rewrite_gains. Qed.
Example exercise_5_62_rectangle : TermEqW E (realize Nat_Rig rectangle_123456) rect_alt.
Proof. rewrite_gains. Qed.

(** Exercise 5.63, equation (5.64). The lower input bypasses the
    amplifiers along its bottom branch. In the right half, the lower
    sum feeds both the final addition and the lower output. *)
Section Display.
Context (R : RigObject) `{L : RigCarrierLeibniz R}.
Variables three five : carrier (rig_setoid R).
Local Abbreviation line := (@T_id (SFSig R) 1).
Local Abbreviation split2 := (sf_copy R).
Local Abbreviation join2 := (sf_add R).
Local Abbreviation triple := (sf_amp R three).
Local Abbreviation fifteen := (sf_amp R five ;; triple).

Definition left_564 : Term (SFSig R) 2 2 :=
  (sf_discard R ;; sf_zero R) +++ (sf_discard R ;; sf_zero R).

Definition first_half : Term (SFSig R) 2 2 :=
  fifteen +++ (split2 ;; (triple ;; split2 ;; triple +++ triple) +++ line) ;;
  join2 +++ join2.

Definition last_half : Term (SFSig R) 2 2 :=
  split2 +++ line ;; fifteen +++ join2 ;; line +++ split2 ;; join2 +++ line.

Definition right_564 : Term (SFSig R) 2 2 := first_half ;; last_half.
Definition shortest_564 : Term (SFSig R) 2 2 := sf_discard R +++ split2.
End Display.

Local Abbreviation lo := (Fin.FS (@Fin.F1 0)).
Local Abbreviation hi := (@Fin.F1 1).
(** Read only the lower-to-lower entry. The bypass contributes one
    and the two amplified paths contribute nine each. *)
Example bypass_signal : signal_matrix Nat_Rig (right_564 Nat_Rig 3 5) lo lo = 19.
Proof. lazy. reflexivity. Qed.

Theorem exercise_5_63_not_derivable :
  ¬ TermEqW E (left_564 Nat_Rig) (right_564 Nat_Rig 3 5).
Proof.
  intro H. pose proof (SF_presentation_sound Nat_Rig _ _ H lo lo) as F.
  change (0 = signal_matrix Nat_Rig (right_564 Nat_Rig 3 5) lo lo) in F.
  rewrite bypass_signal in F. discriminate.
Qed.

#[export] Instance Zmod_labels n nz : RigCarrierLeibniz (Zmod_Rig n nz).
Proof. constructor. intros a b h. exact h. Qed.
Definition mod3 := Zmod_Rig 3 (Nat.neq_succ_0 2).
Definition r3 := residue 3 (Nat.neq_succ_0 2).
Definition modular_graph := right_564 mod3 (r3 3) (r3 5).
Definition reduced_graph := shortest_564 mod3.

(** Modulo three the amplified branches disappear. Only the bypass
    remains, copied to both outputs. Here we use completeness. *)
Lemma exercise_5_63_modular :
  TermEqW (SFSMT mod3) modular_graph reduced_graph.
Proof. apply (@SF_presentation_complete mod3 (Zmod_labels _ _)). entries. Qed.

(** Count occurrences of signature generators. Identities, block
    braids and the two composition operations cost nothing. *)
Fixpoint nodes {R m n} (f : Term (SFSig R) m n) : nat :=
  match f with
  | T_gen _ => 1
  | T_comp g h => nodes g + nodes h
  | T_tens g h => nodes g + nodes h
  | _ => 0
  end.

Fixpoint copies_used {R m n} (f : Term (SFSig R) m n) : nat :=
  match f with
  | T_gen (SF_copy _) => 1
  | T_comp g h => copies_used g + copies_used h
  | T_tens g h => copies_used g + copies_used h
  | _ => 0
  end.

(** At equal arities every copy must be balanced by a generator
    that decreases the number of wires. *)
Lemma copy_budget {R m n} (f : Term (SFSig R) m n) :
  2 * copies_used f + m <= nodes f + n.
Proof.
  induction f; cbn; try lia. destruct s; cbn; lia.
Qed.

(** Without a copy, an input contributes to at most one output.
    We only need the forward implication for nonzero sums: nothing
    here assumes that two nonzero contributions cannot cancel. *)
Local Abbreviation z := (rig_zero mod3).
Local Abbreviation den := (signal_matrix mod3).
Definition sparse {m n} (A : Matrix mod3 m n) :=
  forall i j k, A i j <> z → A i k <> z → j = k.

Lemma nonzero_sum {n} (f : Fin.t n → Fin.t 3) :
  fin_sum mod3 f <> z → exists i, f i <> z.
Proof.
  induction n as [|n IH]; intro H; [exfalso; apply H; reflexivity|].
  destruct (Fin.eq_dec (f Fin.F1) z) as [E0|N]; [|now exists Fin.F1].
  destruct (IH (fun i => f (Fin.FS i))) as [i N].
  - intro Q. apply H. change (rig_add mod3 (f Fin.F1)
      (fin_sum mod3 (fun i => f (Fin.FS i))) = z). rewrite E0, Q. reflexivity.
  - now exists (Fin.FS i).
Qed.

Lemma nonzero_path {a b c} (A : Matrix mod3 a b) (B : Matrix mod3 b c) i j :
  (@compose (Mat mod3) a b c B A) i j <> z →
  exists k, A i k <> z /\ B k j <> z.
Proof.
  intro H. destruct (nonzero_sum (fun k => rig_mul mod3 (A i k) (B k j)) H) as [k N].
  exists k. split; intro Q; apply N; rewrite Q.
  - exact (rig_mul_zero_l mod3 _).
  - exact (rig_mul_zero_r mod3 _).
Qed.

Lemma sparse_comp {a b c} (A : Matrix mod3 a b) (B : Matrix mod3 b c) :
  sparse A → sparse B → sparse (@compose (Mat mod3) a b c B A).
Proof.
  intros P Q i j k H G.
  destruct (nonzero_path A B i j H) as [u [U V]], (nonzero_path A B i k G) as [v [X Y]].
  rewrite (P i u v U X) in V. exact (Q v j k V Y).
Qed.

Lemma sparse_blocks {a b c d} (A : Matrix mod3 a b) (B : Matrix mod3 c d) :
  sparse A → sparse B → sparse (direct_sum mod3 A B).
Proof.
  intros P Q i j k. rewrite <- (fin_join_split i), <- (fin_join_split j), <- (fin_join_split k).
  destruct (fin_split i) as [x|x], (fin_split j) as [y|y], (fin_split k) as [u|u];
    cbn [fin_join]; intros H G.
  all: try (exfalso; apply H; exact (direct_sum_lr mod3 A B _ _)).
  all: try (exfalso; apply H; exact (direct_sum_rl mod3 A B _ _)).
  all: try (exfalso; apply G; exact (direct_sum_lr mod3 A B _ _)).
  all: try (exfalso; apply G; exact (direct_sum_rl mod3 A B _ _)).
  - f_equal. apply (P x y u); intro F; [apply H|apply G];
      rewrite <- F; exact (direct_sum_left mod3 A B _ _).
  - f_equal. apply (Q x y u); intro F; [apply H|apply G];
      rewrite <- F; exact (direct_sum_right mod3 A B _ _).
Qed.

Lemma sparse_equiv {m n} (A B : Matrix mod3 m n) :
  A ≈[Mat mod3] B → sparse B → sparse A.
Proof.
  intros F P i j k H G. apply (P i j k); intro Q; [apply H|apply G];
    rewrite <- Q; exact (F _ _).
Qed.

Lemma delta_support {n} (i j : Fin.t n) : delta mod3 i j <> z → i = j.
Proof.
  intros H. destruct (Fin.eq_dec i j); [assumption|].
  exfalso. apply H. exact (delta_neq mod3 i j n0).
Qed.

Theorem no_copy_sparse {m n} (f : Term (SFSig mod3) m n) :
  copies_used f = 0 → sparse (den f).
Proof.
  induction f as [k|a b|a b c g G f F|a b c d f F g G|a b s]; intro H.
  - intros i j l N Q. exact (eq_trans (eq_sym (delta_support i j N)) (delta_support i l Q)).
  - eapply sparse_equiv; [apply signal_braid|].
    intros i j k N Q. pose proof (Mat_braid_permutation mod3 a b i) as P.
    assert (A : forall l, Mat_braid mod3 a b i l <> z →
      (match fin_split i with Datatypes.inl x => Fin.R b x | Datatypes.inr y => Fin.L a y end) = l).
    { intros l U. apply delta_support. intro V. apply U. rewrite <- V. exact (P l). }
    exact (eq_trans (eq_sym (A j N)) (A k Q)).
  - cbn [copies_used] in H. apply (sparse_comp (den f) (den g)); [apply F|apply G]; lia.
  - cbn [copies_used] in H. eapply sparse_equiv; [apply signal_tensor|].
    apply sparse_blocks; [apply F|apply G]; lia.
  - destruct s; [| |discriminate| |]; intros i j k N Q;
      try solve [inversion i|inversion j]; revert N Q; cases_fin j; cases_fin k; reflexivity.
Qed.

Theorem exercise_5_63_minimal :
  nodes reduced_graph = 2 /\
  forall t : Term (SFSig mod3) 2 2, TermEqW (SFSMT mod3) modular_graph t →
    nodes reduced_graph <= nodes t.
Proof.
  split; [reflexivity|]. intros t H.
  pose proof (copy_budget t) as B.
  change (2 <= nodes t). destruct (Nat.eq_dec (copies_used t) 0) as [Q|Q]; [|lia].
  exfalso.
  assert (P : sparse (den reduced_graph)).
  { eapply sparse_equiv; [|exact (no_copy_sparse t Q)].
    apply SF_presentation_sound. eapply TEW_trans; [apply TEW_sym; exact exercise_5_63_modular|exact H]. }
  assert (F : hi = lo) by (apply (P lo hi lo); discriminate).
  discriminate.
Qed.
