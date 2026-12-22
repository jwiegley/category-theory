Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Algebra.Rig.
Require Import Category.Instance.Sets.
Require Import Category.Instance.FinSet.
Require Import Category.Instance.Matr.
Require Import Category.Instance.Matr.PROP.
Require Import Category.Instance.SignalFlow.
Require Import Category.Instance.SignalFlow.Semantics.
Require Import Category.Construction.PROP.
Require Import Category.Construction.PROP.Term.
Require Import Category.Construction.PROP.Cast.
Require Import Category.Construction.PROP.Functor.
Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.micromega.Lia.
Local Open Scope nat_scope.

(** * Fullness of signal-flow semantics (Seven Sketches §5.4.1)

    Exercise 5.59 asks for the four separate layers of (5.57). Rows
    travel together through the amplifiers; the shuffle changes to
    column order. We prove correctness backwards: given the matrix X
    of a continuation, [feeds t X Y] says that prefixing t gives Y.
    This avoids a commutativity assumption on scalar multiplication. *)
Section Realization.
Context (R : RigObject) `{L : RigCarrierLeibniz R}.
Local Abbreviation T := (Term (SFSig R)).
Local Abbreviation M := (Matrix R).
Local Abbreviation A := (carrier (rig_setoid R)).
Local Abbreviation stack := (row_stack R).
Local Abbreviation den := (signal_matrix R).
Local Notation "g ;; f" := (T_comp f g) (at level 60, right associativity).
Local Infix "+++" := T_tens (at level 50, left associativity).
Local Abbreviation wire := (@T_id (SFSig R) 1).

Definition feeds {a b p} (t : T a b) (X : M b p) (Y : M a p) : Type :=
  @compose (Mat R) a b p X (den t) ≈[Mat R] Y.

Lemma feed_id {a p} (X : M a p) : feeds (T_id a) X X.
Proof. unfold feeds. rewrite signal_id. apply id_right. Qed.

Lemma feed_seq {a b c p} (f : T a b) (g : T b c) (X : M c p) (Y : M b p) (Z : M a p) :
  feeds g X Y → feeds f Y Z → feeds (f ;; g) X Z.
Proof.
  unfold feeds. intros E F. rewrite signal_comp, comp_assoc, E. exact F.
Qed.

Lemma feed_par {a b c d p} (f : T a b) (g : T c d)
    (X : M b p) (Y : M d p) (U : M a p) (V : M c p) :
  feeds f X U → feeds g Y V → feeds (f +++ g) (stack X Y) (stack U V).
Proof.
  unfold feeds. intros E F. rewrite signal_tensor.
  assert (D : forall u v w (h : M u v) (s : Fin.t v → Fin.t w) (B : M w p)
    (C : M v p) (Z : M u p), (forall i j, B (s i) j ≈ C i j) →
    C ∘[Mat R] h ≈[Mat R] Z →
    B ∘[Mat R] (row_select R s ∘[Mat R] h) ≈[Mat R] Z).
  { intros u v w h s B C Z H K. rewrite comp_assoc.
    etransitivity; [|exact K]. apply compose_respects; [|reflexivity].
    intros i j. etransitivity; [apply select_row | apply H]. }
  intros i j. unfold direct_sum. cbn. unfold row_stack at 1 3.
  destruct (fin_split i) as [k|k].
  - refine (D a b _ (den f) (Fin.L d) (stack X Y) X U _ E k j).
    intros l r. unfold row_stack. rewrite fin_split_L. reflexivity.
  - refine (D c d _ (den g) (Fin.R b) (stack X Y) Y V _ F k j).
    intros l r. unfold row_stack. rewrite fin_split_R. reflexivity.
Qed.

Definition first {n p} (X : M (S n) p) : M 1 p := fun _ => X Fin.F1.
Definition rest {n p} (X : M (S n) p) : M n p := fun i => X (Fin.FS i).

Lemma split_first {n p} (X : M (S n) p) :
  X ≈[Mat R] stack (first X) (rest X).
Proof. intro i. apply (Fin.caseS' i); [|intro]; reflexivity. Qed.

Lemma feed_change {a b p} (t : T a b) (X X' : M b p) (Y Y' : M a p) :
  X ≈[Mat R] X' → Y ≈[Mat R] Y' → feeds t X' Y' → feeds t X Y.
Proof. unfold feeds. intros E F H. rewrite E, F. exact H. Qed.

Lemma feed_empty {b p} (t : T 0 b) (X : M b p) (Y : M 0 p) : feeds t X Y.
Proof. intros i. inversion i. Qed.

Lemma feed_swap {p} (X Y : M 1 p) :
  feeds (T_braid 1 1) (stack Y X) (stack X Y).
Proof.
  unfold feeds. rewrite signal_braid. intros i j.
  apply (Fin.caseS' i); [|intro k; apply (Fin.caseS' k); [|intro e; inversion e]].
  - exact (select_row R (@Fin.R 1 1) (stack Y X) Fin.F1 j).
  - exact (select_row R (@Fin.L 1 1) (stack Y X) Fin.F1 j).
Qed.

(** Move a single wire past a prefix by adjacent swaps, leaving the
    suffix p in place. All intermediate arities agree by reduction. *)
Fixpoint slide (n p : nat) : T (n + S p) (S (n+p)) :=
  match n with
  | 0 => T_id (S p)
  | S k => (wire +++ slide k p) ;; (T_braid 1 1 +++ T_id (k+p))
  end.

Lemma peel {n p q} (X : M (S n) q) (Z : M p q) :
  stack X Z ≈[Mat R] stack (first X) (stack (rest X) Z).
Proof.
  intros i j. apply (Fin.caseS' i); [reflexivity|intro k].
  cbn. unfold row_stack. cbn. destruct (@fin_split n p k); reflexivity.
Qed.

Lemma feed_slide {n p q} (X : M n q) (Y : M 1 q) (Z : M p q) :
  feeds (slide n p) (stack Y (stack X Z)) (stack X (stack Y Z)).
Proof.
  induction n as [|n IH].
  - apply feed_id.
  - cbn [slide]. eapply feed_change with
      (X' := stack (stack Y (first X)) (stack (rest X) Z)).
    + intros i j. apply (Fin.caseS' i); [reflexivity|intro k].
      apply (Fin.caseS' k); [reflexivity|intro l]. exact (peel X Z (Fin.FS l) j).
    + apply peel.
    + eapply feed_seq.
      * apply feed_par; [apply feed_swap | apply feed_id].
      * eapply feed_change with (X' := stack (first X) (stack Y (stack (rest X) Z))).
        -- intros i j. apply (Fin.caseS' i); [reflexivity|intro k].
           apply (Fin.caseS' k); reflexivity.
        -- reflexivity.
        -- exact (feed_par wire (slide n p) _ _ _ _ (feed_id (first X)) (IH (rest X))).
Qed.

Fixpoint pull (n m p : nat) : T (n + (m+p)) (m + (n+p)) :=
  match m with
  | 0 => T_id (n+p)
  | S k => slide n (k+p) ;; (wire +++ pull n k p)
  end.

Lemma feed_pull {n m p q} (X : M n q) (Y : M m q) (Z : M p q) :
  feeds (pull n m p) (stack Y (stack X Z)) (stack X (stack Y Z)).
Proof.
  induction m as [|m IH].
  - apply feed_id.
  - cbn [pull]. eapply feed_change with
      (Y' := stack X (stack (first Y) (stack (rest Y) Z))).
    + apply peel.
    + intros i j. change (stack X (stack Y Z) i j ≈ @row_stack R n (S m+p) q X
        (stack (first Y) (stack (rest Y) Z)) i j).
      unfold row_stack at 1 3. destruct (@fin_split n (S m+p) i) as [k|k]; [reflexivity|exact (peel Y Z k j)].
    + eapply feed_seq.
      * exact (feed_par wire (pull n m p) _ _ _ _ (feed_id (first Y)) (IH (rest Y))).
      * apply feed_slide.
Qed.

(** Insert the first row into the already transposed remaining rows. *)
Fixpoint weave (m n : nat) : T (n + n*m) (n*S m) :=
  match n with
  | 0 => T_id 0
  | S k => wire +++ (pull k m (k*m) ;; (T_id m +++ weave m k))
  end.

Fixpoint copies (m : nat) {p} (x : M 1 p) : M m p :=
  match m with 0 => fun _ _ => rig_zero R | S k => stack x (copies k x) end.

Fixpoint columns (m n : nat) {p} : M n p → M (n*m) p :=
  match n with
  | 0 => fun X => X
  | S k => fun X => stack (copies m (first X)) (columns m k (rest X))
  end.

Lemma feed_weave (m n : nat) {p} (X : M n p) :
  feeds (weave m n) (columns (S m) n X) (stack X (columns m n X)).
Proof.
  induction n as [|n IH].
  - apply feed_empty.
  - cbn [weave columns copies]. eapply feed_change.
    + apply peel.
    + apply peel.
    + refine (feed_par wire _ _ _ _ _ (feed_id (first X)) _). eapply feed_seq.
      * apply feed_par; [apply feed_id | apply IH].
      * apply feed_pull.
Qed.

(** The empty bundle still needs the target arity n·0, not
    definitionally zero for a variable n. *)
Fixpoint no_rows (n : nat) : T 0 (n*0) :=
  match n with 0 => T_id 0 | S k => no_rows k end.

Fixpoint shuffle (m n : nat) : T (m*n) (n*m) :=
  match m with
  | 0 => no_rows n
  | S k => (T_id n +++ shuffle k n) ;; weave k n
  end.

Fixpoint sum_positive (k : nat) : T (S k) 1 :=
  match k with 0 => wire | S l => (wire +++ sum_positive l) ;; sf_add R end.

Definition sum_block (m : nat) : T m 1 :=
  match m with 0 => sf_zero R | S k => sum_positive k end.

Fixpoint sums (m n : nat) : T (n*m) n :=
  match n with 0 => T_id 0 | S k => sum_block m +++ sums m k end.

Lemma feed_add {p} (X : M 1 p) : feeds (sf_add R) X (stack X X).
Proof.
  intros i j. apply (Fin.caseS' i); [|intro k; apply (Fin.caseS' k); [|intro e; inversion e]].
  all: cbn; rewrite rig_mul_one_l, rig_add_zero_r; reflexivity.
Qed.

Lemma feed_block (m : nat) {p} (X : M 1 p) :
  feeds (sum_block m) X (copies m X).
Proof.
  destruct m as [|k]; [apply feed_empty|]. unfold sum_block.
  induction k as [|k IH].
  - eapply feed_change; [reflexivity| |apply feed_id].
    intro i. apply (Fin.caseS' i); [reflexivity|intro e; inversion e].
  - cbn [sum_positive]. eapply feed_seq; [apply feed_add|].
    exact (feed_par wire _ _ _ _ _ (feed_id X) IH).
Qed.

Lemma feed_sums (m n : nat) {p} (X : M n p) :
  feeds (sums m n) X (columns m n X).
Proof.
  induction n as [|n IH]; [apply feed_empty|].
  eapply feed_change; [apply split_first|reflexivity|].
  exact (feed_par _ _ _ _ _ _ (feed_block m (first X)) (IH (rest X))).
Qed.

Fixpoint rows (m : nat) {n p} (X : M n p) : M (m*n) p :=
  match m with 0 => fun _ _ => rig_zero R | S k => stack X (rows k X) end.

Lemma feed_shuffle (m n : nat) {p} (X : M n p) :
  feeds (shuffle m n) (columns m n X) (rows m X).
Proof.
  induction m as [|m IH]; [apply feed_empty|].
  cbn [shuffle]. eapply feed_seq; [apply feed_weave|].
  exact (feed_par _ _ _ _ _ _ (feed_id X) IH).
Qed.

(** Balanced fan-out. Split at floor(n/2); the bound decreases even
    for odd widths. Re-decide the arity equality so closed diagrams
    compute without reducing any arithmetic proof. *)
Definition arity_path {a b : nat} (e : a = b) : a = b :=
  match Nat.eq_dec a b with left h => h | right h => False_rect _ (h e) end.

Definition fork {a b n} (e : a+b = n) (f : T 1 a) (g : T 1 b) : T 1 n :=
  sf_copy R ;; (f +++ g) ;; T_cast (arity_path e).

Lemma fork_ones {a b n} (e : a+b = n) (f : T 1 a) (g : T 1 b)
    (F : forall j, den f Fin.F1 j ≈ rig_one R)
    (G : forall j, den g Fin.F1 j ≈ rig_one R) :
  forall j, den (fork e f g) Fin.F1 j ≈ rig_one R.
Proof.
  unfold fork. generalize (arity_path e). intros h. destruct h. intro j.
  assert (E : den (sf_copy R ;; (f +++ g) ;; T_cast eq_refl) ≈[Mat R]
    direct_sum R (den f) (den g) ∘[Mat R] den (sf_copy R)).
  { rewrite !signal_comp. cbn [T_cast]. rewrite signal_id, id_left, signal_tensor.
    reflexivity. }
  etransitivity; [exact (E Fin.F1 j)|].
  rewrite <- (fin_join_split j). destruct (fin_split j) as [k|k].
  - change (rig_add R (rig_mul R (rig_one R) (direct_sum R (den f) (den g)
      (Fin.L 1 Fin.F1) (Fin.L b k))) (rig_add R (rig_mul R (rig_one R)
      (direct_sum R (den f) (den g) (Fin.R 1 Fin.F1) (Fin.L b k))) (rig_zero R)) ≈ rig_one R).
    rewrite direct_sum_left, direct_sum_rl, !rig_mul_one_l, !rig_add_zero_r. apply F.
  - change (rig_add R (rig_mul R (rig_one R) (direct_sum R (den f) (den g)
      (Fin.L 1 Fin.F1) (Fin.R a k))) (rig_add R (rig_mul R (rig_one R)
      (direct_sum R (den f) (den g) (Fin.R 1 Fin.F1) (Fin.R a k))) (rig_zero R)) ≈ rig_one R).
    rewrite direct_sum_lr, direct_sum_right, !rig_mul_one_l, rig_add_zero_r, rig_add_zero_l.
    apply G.
Qed.

Fixpoint balanced (fuel n : nat) (bound : n <= fuel) {struct fuel} :
  {t : T 1 n & forall j, den t Fin.F1 j ≈ rig_one R}.
Proof.
  destruct n as [|[|k]].
  - exists (sf_discard R). intro j. inversion j.
  - exists wire. intro j. apply (Fin.caseS' j); [reflexivity|intro e; inversion e].
  - destruct fuel as [|fuel]; [lia|].
    set (a := Nat.div2 (S (S k))). set (b := S (S k) - a).
    assert (Ha : 0 < a < S (S k)).
    { unfold a. split; [apply Nat.lt_0_succ|apply Nat.lt_div2; lia]. }
    assert (E : a+b = S (S k)) by (unfold b; lia).
    destruct (balanced fuel a ltac:(lia)) as [f F].
    destruct (balanced fuel b ltac:(lia)) as [g G].
    exists (fork E f g). exact (fork_ones E f g F G).
Defined.

Definition fan (n : nat) : T 1 n := projT1 (balanced n n (Nat.le_refl n)).

Fixpoint fans (m n : nat) : T m (m*n) :=
  match m with 0 => T_id 0 | S k => fan n +++ fans k n end.

Fixpoint gains (n : nat) : (Fin.t n → A) → T n n :=
  match n with
  | 0 => fun _ => T_id 0
  | S k => fun v => sf_amp R (v Fin.F1) +++ gains k (fun i => v (Fin.FS i))
  end.

Fixpoint amplifiers (m n : nat) : M m n → T (m*n) (m*n) :=
  match m with
  | 0 => fun _ => T_id 0
  | S k => fun B => gains n (B Fin.F1) +++ amplifiers k n (rest B)
  end.

Definition scaled {n p} (v : Fin.t n → A) (X : M n p) : M n p :=
  fun i j => rig_mul R (v i) (X i j).

Lemma feed_gains n {p} (v : Fin.t n → A) (X : M n p) :
  feeds (gains n v) X (scaled v X).
Proof.
  induction n as [|n IH]; [apply feed_empty|].
  eapply feed_change; [apply split_first|apply split_first|].
  refine (feed_par (sf_amp R (v Fin.F1)) _ _ _ _ _ _
    (IH (fun i => v (Fin.FS i)) (rest X))).
  intros i j. cbn. apply rig_add_zero_r.
Qed.

Lemma feed_fan n (v : Fin.t n → A) :
  feeds (fan n) (scaled v (@id (Mat R) n)) (fun _ => v).
Proof.
  intros i j. apply (Fin.caseS' i); [|intro e; inversion e].
  etransitivity; [|exact (fin_sum_delta_r R j v)].
  apply fin_sum_respects. intro k.
  etransitivity; [|apply rig_mul_one_l].
  apply rig_mul_respects; [exact (projT2 (balanced n n (Nat.le_refl n)) k)|reflexivity].
Qed.

Fixpoint weighted (m n : nat) : M m n → M (m*n) n :=
  match m with
  | 0 => fun _ _ _ => rig_zero R
  | S k => fun B => stack (scaled (B Fin.F1) (@id (Mat R) n)) (weighted k n (rest B))
  end.

Lemma feed_amplifiers m n (B : M m n) :
  feeds (amplifiers m n B) (rows m (@id (Mat R) n)) (weighted m n B).
Proof.
  induction m as [|m IH]; [apply feed_empty|].
  exact (feed_par _ _ _ _ _ _ (feed_gains n (B Fin.F1) (@id (Mat R) n)) (IH (rest B))).
Qed.

Lemma feed_fans m n (B : M m n) : feeds (fans m n) (weighted m n B) B.
Proof.
  induction m as [|m IH]; [apply feed_empty|].
  eapply feed_change; [reflexivity|apply split_first|].
  exact (feed_par _ _ _ _ _ _ (feed_fan n (B Fin.F1)) (IH (rest B))).
Qed.

(** Proposition 5.56, with [RigCarrierLeibniz] inherited from the
    named free PROP. No equality decision on the entries is needed. *)
Definition realize {m n} (B : M m n) : m ~{SFG R}~> n :=
  fans m n ;; amplifiers m n B ;; shuffle m n ;; sums m n.

Theorem realize_roundtrip {m n} (B : M m n) : den (realize B) ≈[Mat R] B.
Proof.
  etransitivity; [symmetry; apply id_left|].
  unfold realize. eapply feed_seq; [|apply feed_fans].
  eapply feed_seq; [|apply feed_amplifiers].
  eapply feed_seq; [apply feed_sums|apply feed_shuffle].
Qed.

#[export] Instance SFG_semantics_Full : @Full (SFG R) (Mat_PROP R) (SFG_semantics R) :=
  @Build_Full (SFG R) (Mat_PROP R) (SFG_semantics R)
    (fun m n B => realize B) (fun m n B => realize_roundtrip B).

Example no_inputs (n : nat) (B : M 0 n) : den (realize B) ≈[Mat R] B.
Proof. intro i. inversion i. Qed.
Example no_outputs (m : nat) (B : M m 0) : den (realize B) ≈[Mat R] B.
Proof. intros i j. inversion j. Qed.
End Realization.

(** Exercise 5.58. The first display is a column on printed p. 169;
    include the row requested by #846 as well. The square zero matrix
    uses zero gains, not an empty dimension. *)
Section Computations.
Local Abbreviation pos := (fun n (i : Fin.t n) => proj1_sig (Fin.to_nat i)).
Definition row_012 : Matrix Nat_Rig 1 3 := fun _ j => pos 3 j.
Definition column_012 : Matrix Nat_Rig 3 1 := fun i _ => pos 3 i.
Definition square_zero : Matrix Nat_Rig 2 2 := fun _ _ => 0.
Definition rectangle_123456 : Matrix Nat_Rig 2 3 :=
  fun i j => 1 + 3 * pos 2 i + pos 3 j.

Local Ltac cases_fin i :=
  match type of i with
  | Fin.t 0 => inversion i
  | Fin.t (S _) => let k := fresh in apply (Fin.caseS' i); [|intro k; cases_fin k]
  end.

Local Ltac compute_graph :=
  intros i j; cases_fin i; cases_fin j; lazy; reflexivity.

Example exercise_5_58_row :
  signal_matrix Nat_Rig (realize Nat_Rig row_012) ≈[Mat Nat_Rig] row_012.
Proof. compute_graph. Qed.
Example exercise_5_58_column :
  signal_matrix Nat_Rig (realize Nat_Rig column_012) ≈[Mat Nat_Rig] column_012.
Proof. compute_graph. Qed.
Example exercise_5_58_zero :
  signal_matrix Nat_Rig (realize Nat_Rig square_zero) ≈[Mat Nat_Rig] square_zero.
Proof. compute_graph. Qed.
(** Reduce a concrete tensor by indexing its blocks, rather than
    repeatedly multiplying by the two inclusion matrices. *)
Local Definition blocks {a b c d} (f : Matrix Nat_Rig a b) (g : Matrix Nat_Rig c d) :
    Matrix Nat_Rig (a+c) (b+d) :=
  fun i j => match fin_split i, fin_split j with
  | Datatypes.inl x, Datatypes.inl y => f x y
  | Datatypes.inr x, Datatypes.inr y => g x y
  | _, _ => 0
  end.

Local Lemma eval_tensor {a b c d} (f : Term (SFSig Nat_Rig) a b)
    (g : Term (SFSig Nat_Rig) c d) (F : Matrix Nat_Rig a b) (G : Matrix Nat_Rig c d) :
  signal_matrix Nat_Rig f ≈[Mat Nat_Rig] F →
  signal_matrix Nat_Rig g ≈[Mat Nat_Rig] G →
  signal_matrix Nat_Rig (T_tens f g) ≈[Mat Nat_Rig] blocks F G.
Proof.
  intros E H. rewrite signal_tensor. intros i j.
  rewrite <- (fin_join_split i), <- (fin_join_split j).
  unfold blocks. rewrite !fin_split_join.
  destruct (fin_split i), (fin_split j); cbn [fin_join].
  - etransitivity; [apply direct_sum_left|exact (E _ _)].
  - apply direct_sum_lr.
  - apply direct_sum_rl.
  - etransitivity; [apply direct_sum_right|exact (H _ _)].
Qed.

Local Lemma eval_comp {a b c} (f : Term (SFSig Nat_Rig) a b)
    (g : Term (SFSig Nat_Rig) b c) (F : Matrix Nat_Rig a b) (G : Matrix Nat_Rig b c) :
  signal_matrix Nat_Rig f ≈[Mat Nat_Rig] F →
  signal_matrix Nat_Rig g ≈[Mat Nat_Rig] G →
  signal_matrix Nat_Rig (T_comp g f) ≈[Mat Nat_Rig] G ∘[Mat Nat_Rig] F.
Proof. intros E H. rewrite signal_comp, E, H. reflexivity. Qed.

Example exercise_5_58_rectangle :
  signal_matrix Nat_Rig (realize Nat_Rig rectangle_123456) ≈[Mat Nat_Rig] rectangle_123456.
Proof.
  unfold realize. cbn [shuffle no_rows weave pull slide amplifiers gains fans sums sum_block sum_positive].
  etransitivity.
  - repeat lazymatch goal with
    | |- signal_matrix _ (T_tens ?f ?g) ≈ _ => refine (eval_tensor f g _ _ _ _)
    | |- signal_matrix _ (T_comp ?g ?f) ≈ _ => refine (eval_comp f g _ _ _ _)
    | _ => reflexivity
    end.
  - compute_graph.
Qed.
End Computations.
