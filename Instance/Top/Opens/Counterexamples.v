Require Import Stdlib.QArith.QArith.
Require Import Stdlib.Reals.Cauchy.ConstructiveCauchyReals.
Require Import Category.Lib.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Powerset.
Require Import Category.Instance.Top.Prop.
Require Import Category.Instance.Top.Circle.
Require Import Category.Instance.Top.Components.Paths.
Require Import Category.Instance.Top.Subspace.
Require Import Category.Instance.Top.Opens.
Require Import Category.Instance.Top.Opens.RealLine.
Require Import Category.Structure.Lattice.
Require Import Category.Structure.HeytingAlgebra.
Require Import Category.Structure.BooleanAlgebra.

(** * Two dense proper opens

    Seven Sketches, Exercise 7.59, removes the origin from the whole real
    line. Awodey, §6.3, removes both endpoints of the subspace [0,1]. In
    each case the negation is empty, not the set of omitted points: no
    open neighbourhood of one of those points can avoid the given open.
    These computations also refute excluded middle and double-negation
    elimination without postulating classical logic in the ambient theory. *)
Definition punctured_line := real_exterior 0 0.
Local Abbreviation H := (Opens_Heyting PRLine).

Lemma punctured_misses_zero : ~ open_members punctured_line (inject_Q 0).
Proof.
  intro h; apply real_exterior_at in h as [k|k]; exact (CRealLt_irrefl _ (CRealLtEpsilon _ _ k)).
Qed.

Lemma punctured_neg : hey_not H punctured_line ≈ open_bot.
Proof.
  apply opens_neg_of_dense. intros W disjoint x wx.
  assert (avoid : ∀ z, open_members W z → CRealLtProp z (inject_Q 0) → False).
  { intros z w z0. apply (disjoint z w), real_exterior_at. now left. }
  apply (disjoint x wx), real_exterior_at. right.
  exact (above_of_avoids_lower _ (open_is_open W) 0 avoid x wx).
Qed.

Lemma punctured_double_neg : hey_not H (hey_not H punctured_line) ≈ open_top.
Proof. apply opens_dense_double_neg, punctured_neg. Qed.

Lemma punctured_in_double_neg : subset_le (open_members punctured_line)
  (open_members (hey_not H (hey_not H punctured_line))).
Proof. exact (fst (opens_order _ _) (hey_not_not H punctured_line)). Qed.

Lemma punctured_double_neg_not_le :
  ~ subset_le (open_members (hey_not H (hey_not H punctured_line))) (open_members punctured_line).
Proof.
  intro k. apply punctured_misses_zero, k, (proj2 (punctured_double_neg _)), open_top_at; exact Logic.I.
Qed.

Lemma punctured_join_neg_not_top : (open_join punctured_line (hey_not H punctured_line) ≈ open_top) → False.
Proof.
  intro k. specialize (k (inject_Q 0)).
  destruct (proj1 (open_join_at _ _ _) (proj2 k (proj2 (@open_top_at PRLine _) Logic.I))) as [u|n].
  - exact (punctured_misses_zero u).
  - exact (proj1 (@open_bot_at PRLine _) (proj1 (punctured_neg _) n)).
Qed.

(** No open is a lattice complement for the punctured line. Thus the
    construction [Boolean_Heyting] of [Structure/BooleanAlgebra/Closed.v]
    has no converse on bounded lattices. *)
Lemma punctured_no_complement (C : POpenSets PRLine) :
  (open_meet punctured_line C ≈ open_bot) → (open_join punctured_line C ≈ open_top) → False.
Proof.
  intros disjoint cover.
  destruct (proj1 (open_join_at _ _ _) (proj2 (cover (inject_Q 0))
              (proj2 (@open_top_at PRLine _) Logic.I))) as [u|c].
  - exact (punctured_misses_zero u).
  - apply (proj1 (@open_bot_at PRLine (inject_Q 0))), (proj1 (punctured_neg _)).
    apply opens_impl_at. exists C; split; [exact c|].
    intros y cy uy. apply (proj1 (disjoint y)), open_meet_at; now split.
Qed.

Theorem opens_not_boolean (B : BooleanAlgebra) : ba_lattice B = opens_lattice PRLine → False.
Proof.
  destruct B as [L compl distrib meet_compl join_compl]; cbn. intro e; subst L.
  exact (punctured_no_complement (compl punctured_line) (meet_compl punctured_line) (join_compl punctured_line)).
Qed.

(** Awodey's example is relative to [PInterval], the existing subspace
    of [PRLine] on [0,1], not the same interval as an open of all ℝ. *)
Definition unit_interval_open : carrier (POpenSets PInterval).
Proof.
  refine (@open_of_predicate PInterval (fun s => open_members (real_interval 0 1) (ival_incl s)) _).
  exact (psub_incl_cont PRLine IvalSetoid ival_incl _ (open_is_open (real_interval 0 1))).
Defined.

Lemma unit_interval_neg : hey_not (Opens_Heyting PInterval) unit_interval_open ≈ open_bot.
Proof.
  apply opens_neg_of_dense. intros W disjoint s ws.
  destruct (open_is_open W) as [N [onN restrictN]].
  assert (avoid : ∀ z, N z → CRealLtProp (inject_Q 0) z → CRealLtProp z (inject_Q 1) → False).
  { intros z nz l r. pose (t := exist ival_pred z
      (conj (CRealLt_asym _ _ (CRealLtEpsilon _ _ l)) (CRealLt_asym _ _ (CRealLtEpsilon _ _ r)))).
    apply (disjoint t (proj2 (restrictN t) nz)), real_interval_at. now split. }
  destruct (outside_of_avoids_interval _ onN 0 1 eq_refl avoid _ (proj1 (restrictN s) ws)) as [l|r];
    destruct s as [z [lo hi]]; [exact (lo (CRealLtEpsilon _ _ l))|exact (hi (CRealLtEpsilon _ _ r))].
Qed.

Lemma unit_interval_double_neg :
  let K := Opens_Heyting PInterval in hey_not K (hey_not K unit_interval_open) ≈ open_top.
Proof. apply opens_dense_double_neg, unit_interval_neg. Qed.

Lemma unit_interval_missing_endpoints :
  ~ open_members unit_interval_open ival_zero /\ ~ open_members unit_interval_open ival_one.
Proof.
  split; intro h; apply real_interval_at in h as [l r];
    [exact (CRealLt_irrefl _ (CRealLtEpsilon _ _ l))|exact (CRealLt_irrefl _ (CRealLtEpsilon _ _ r))].
Qed.
