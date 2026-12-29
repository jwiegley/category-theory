Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Instance.FinSet.Closed.
Require Import Category.Instance.FinSet.Classifier.
Require Import Category.Instance.FinSet.Powerset.
Require Import Category.Instance.FinSet.Subsets.
Require Import Category.Instance.Proset.
Require Import Category.Instance.Proset.Monotone.
Require Import Category.Instance.Ordinal.

From Stdlib Require Import Arith.PeanoNat Lists.List micromega.Lia.
Import ListNotations.

(** * Cardinality is monotone

    Fong and Spivak, Seven Sketches in Compositionality, §1.2.3,
    Example 1.62 and Exercise 1.63 (printed pp. 19–20, #769).
    The objects of [FinSubsets n] are the actual power-object codes;
    the implication needed by the count is precisely their hom type.
    No decision procedure for arbitrary Prop-valued subsets is assumed. *)

Lemma fin_countP_monotone {n : nat} (P Q : Fin.t n → bool) :
  (∀ i, P i = true → Q i = true) → (fin_countP P <= fin_countP Q)%nat.
Proof.
  induction n as [|n IH]; intro H.
  - exact (le_n 0).
  - simpl; apply Nat.add_le_mono.
    + destruct (P Fin.F1) eqn:E.
      * rewrite (H _ E); reflexivity.
      * apply Nat.le_0_l.
    + exact (IH (fun i => P (Fin.FS i)) (fun i => Q (Fin.FS i))
                (fun i => H (Fin.FS i))).
Qed.

Definition cardinality_MonotoneFun (n : nat) :
  @MonotoneFun _ (@finpow_le n) nat Nat.le :=
  {| mono_map := fun x => fin_countP (finpow_mem x);
     mono_pres := fun x y => fin_countP_monotone (finpow_mem x) (finpow_mem y) |}.

Definition cardinality_monotone_map (n : nat) :
  FinSubsets n ⟶ LessThanEqualTo_Category :=
  Functor_of_monotone (finpow_le_preorder n) Nat.le_preorder
    (cardinality_MonotoneFun n).

(** The dashed arrows in the exercise land in the finite chain, not
    just in the naturals. Restrict the codomain using the count bound. *)
Lemma fin_countP_bound {n : nat} (P : Fin.t n → bool) :
  (fin_countP P <= n)%nat.
Proof.
  induction n as [|n IH].
  - exact (le_n 0).
  - specialize (IH (fun i => P (Fin.FS i))).
    simpl; destruct (P Fin.F1); simpl; lia.
Qed.

Definition cardinality_to_ordinal (n : nat) : FinSubsets n ⟶ Ordinal (S n).
Proof.
  refine (@Build_Functor (FinSubsets n) (Ordinal (S n))
    (fun x => ord_at (cardinality_monotone_map n x)
      (le_t_of_le (le_n_S _ _ (fin_countP_bound (finpow_mem x)))))
    (fun x y h => le_t_of_le (fmap[cardinality_monotone_map n] h)) _ _ _).
  - intros x y f g _; apply ord_thin.
  - intro x; apply ord_thin.
  - intros x y z f g; apply ord_thin.
Defined.

Example cardinality_to_ordinal_val (n : nat) (x : FinSubsets n) :
  ord_val (cardinality_to_ordinal n x) = cardinality_monotone_map n x := eq_refl.

(** ** Exercise 1.63(1): the cube

    Bits, from left to right, record membership of 0, 1 and 2, as in
    [sub2_10]. List the vertices by rank, reusing the four named codes
    from [FinSet.Powerset] and [FinSet.Subsets]. *)
Definition sub3_bits (a b c : bool) : Fin.t (finpow 3) :=
  fin_tabulate (fun i => fin_of_bool
    (match i with Fin.F1 => a | Fin.FS Fin.F1 => b | _ => c end)).

Definition sub3_000 := finpow_empty.
Definition sub3_100 := apple0.
Definition sub3_010 := sub3_bits false true false.
Definition sub3_001 := sub3_bits false false true.
Definition sub3_110 := apple01.
Definition sub3_101 := finpow_sub02.
Definition sub3_011 := sub3_bits false true true.
Definition sub3_111 := sub3_bits true true true.

Definition cube3 : list (Fin.t (finpow 3)) :=
  [sub3_000; sub3_100; sub3_010; sub3_001;
   sub3_110; sub3_101; sub3_011; sub3_111].

Lemma cube3_complete (x : FinSubsets 3) : In x cube3.
Proof.
  change (Fin.t 8) in x.
  do 8 (pattern x; apply Fin.caseS';
        [ unfold cube3; simpl; repeat (first [left; reflexivity | right])
        | clear x; intro x ]).
  inversion x.
Qed.

Lemma cube3_nodup : NoDup cube3.
Proof.
  unfold cube3; repeat constructor; simpl; intuition discriminate.
Qed.

(** For each pair, produce either the inclusion itself or a refutation.
    Branch on the test before using its opaque specification so that the
    decision still computes. *)
Definition cube3_hom_dec (x y : FinSubsets 3) :
  (x ~> y) + ((x ~> y) → False).
Proof.
  destruct (finpow_subseteq x y) eqn:E.
  - left; exact (fst (finpow_subseteq_iff 3 x y) E).
  - right; intro h; rewrite (snd (finpow_subseteq_iff 3 x y) h) in E; discriminate.
Defined.

(** One row per source in [cube3] order. The row lists every target
    of an arrow; an absent entry therefore refutes inclusion. *)
Definition cube3_supersets (x : FinSubsets 3) :=
  filter (finpow_subseteq x) cube3.

Lemma cube3_supersets_iff (x y : FinSubsets 3) :
  In y (cube3_supersets x) ↔ (x ~{FinSubsets 3}~> y).
Proof.
  unfold cube3_supersets.
  destruct (finpow_subseteq_iff 3 x y) as [sound complete].
  split.
  - intro H; apply filter_In in H; exact (sound (proj2 H)).
  - intro h; apply filter_In; exact (conj (cube3_complete y) (complete h)).
Qed.

Example cube3_inclusion_table : map cube3_supersets cube3 =
  [cube3;
   [sub3_100; sub3_110; sub3_101; sub3_111];
   [sub3_010; sub3_110; sub3_011; sub3_111];
   [sub3_001; sub3_101; sub3_011; sub3_111];
   [sub3_110; sub3_111];
   [sub3_101; sub3_111];
   [sub3_011; sub3_111];
   [sub3_111]] := eq_refl.

(** The Hasse diagram keeps only strict inclusions with no intermediate
    vertex. Search the entire carrier, not just the proposed edges. *)
Definition cube3_strict (x y : FinSubsets 3) : bool :=
  andb (finpow_subseteq x y) (negb (finpow_subseteq y x)).

Lemma cube3_strict_iff (x y : FinSubsets 3) :
  cube3_strict x y = true <-> finpow_le x y /\ ~ finpow_le y x.
Proof.
  unfold cube3_strict.
  rewrite Bool.andb_true_iff, Bool.negb_true_iff, <- Bool.not_true_iff_false.
  destruct (finpow_subseteq_iff 3 x y), (finpow_subseteq_iff 3 y x); tauto.
Qed.

Definition cube3_covers (x : FinSubsets 3) :=
  filter (fun y => andb (cube3_strict x y)
    (fin_allb (finpow 3) (fun z =>
      negb (andb (cube3_strict x z) (cube3_strict z y))))) cube3.

Lemma cube3_covers_iff (x y : FinSubsets 3) :
  In y (cube3_covers x) <->
  (finpow_le x y /\ ~ finpow_le y x) /\
  (∀ z, (finpow_le x z /\ ~ finpow_le z x) →
        (finpow_le z y /\ ~ finpow_le y z) → False).
Proof.
  unfold cube3_covers; rewrite filter_In, Bool.andb_true_iff, cube3_strict_iff.
  split.
  - intros [_ [H K]]; split; [exact H |].
    intros z Hxz Hzy.
    pose proof (fin_allb_forall _ _ K z) as Hz; cbv beta in Hz.
    rewrite (proj2 (cube3_strict_iff x z) Hxz),
            (proj2 (cube3_strict_iff z y) Hzy) in Hz; discriminate.
  - intros [H K]; split; [apply cube3_complete |].
    split; [exact H |]; apply fin_forall_allb; intro z.
    destruct (cube3_strict x z) eqn:Hxz, (cube3_strict z y) eqn:Hzy;
      try reflexivity.
    exact (False_rect _ (K z (proj1 (cube3_strict_iff x z) Hxz)
                              (proj1 (cube3_strict_iff z y) Hzy))).
Qed.

Example cube3_hasse : map cube3_covers cube3 =
  [[sub3_100; sub3_010; sub3_001];
   [sub3_110; sub3_101];
   [sub3_110; sub3_011];
   [sub3_101; sub3_011];
   [sub3_111]; [sub3_111]; [sub3_111]; []] := eq_refl.

(** ** Exercise 1.63(2): the chain [Ordinal 4]

    [ord_pairs] enumerates all arrows by source and target values,
    in descending target order. Keep exactly the adjacent values. *)
Example chain4_order : ord_pairs 4 =
  [(3,3); (2,3); (1,3); (0,3); (2,2); (1,2); (0,2);
   (1,1); (0,1); (0,0)]%nat := eq_refl.

Definition chain4_covers :=
  filter (fun p => Nat.eqb (S (fst p)) (snd p)) (ord_pairs 4).

Lemma chain4_covers_iff (i j : nat) :
  In (i,j) chain4_covers <->
  ((i < j)%nat /\ (j < 4)%nat /\ (∀ k, (i < k)%nat → (k < j)%nat → False)).
Proof.
  unfold chain4_covers; rewrite filter_In, Nat.eqb_eq; simpl fst; simpl snd.
  split.
  - intros [H E]; destruct (ord_pairs_sound 4 i j H); repeat split; intros; lia.
  - intros [H [K N]]; specialize (N (S i)).
    split; [apply ord_pairs_complete |]; lia.
Qed.

Example chain4_hasse : chain4_covers = [(2,3); (1,2); (0,1)]%nat := eq_refl.

(** ** Exercise 1.63(3): the dashed lines *)
Example cardinality_000 : cardinality_monotone_map 3 sub3_000 = 0%nat := eq_refl.
Example cardinality_100 : cardinality_monotone_map 3 sub3_100 = 1%nat := eq_refl.
Example cardinality_010 : cardinality_monotone_map 3 sub3_010 = 1%nat := eq_refl.
Example cardinality_001 : cardinality_monotone_map 3 sub3_001 = 1%nat := eq_refl.
Example cardinality_110 : cardinality_monotone_map 3 sub3_110 = 2%nat := eq_refl.
Example cardinality_101 : cardinality_monotone_map 3 sub3_101 = 2%nat := eq_refl.
Example cardinality_011 : cardinality_monotone_map 3 sub3_011 = 2%nat := eq_refl.
Example cardinality_111 : cardinality_monotone_map 3 sub3_111 = 3%nat := eq_refl.

Example cube3_to_chain4 :
  map (fun x => ord_val (cardinality_to_ordinal 3 x)) cube3 =
  [0; 1; 1; 1; 2; 2; 2; 3]%nat := eq_refl.
