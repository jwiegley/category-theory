Require Import Category.Lib.
Require Import Category.Instance.Met.Extended.
Require Import Category.Instance.Proset.
Require Import Category.Instance.Proset.Limit.
Require Import Category.Instance.Proset.Skeletal.
Require Import Category.Theory.Skeleton.
Require Import Category.Structure.Monoidal.Preorder.
Require Import Category.Structure.Monoidal.Preorder.OrderedMonoid.
Require Import Category.Structure.Monoidal.Preorder.Closed.
Require Import Category.Structure.Quantale.
Require Import Stdlib.Classes.RelationClasses.
Require Import Stdlib.Reals.Reals.
Require Import Stdlib.micromega.Lra.
Require Import Stdlib.Logic.ProofIrrelevance.
Require Import Stdlib.ZArith.ZArith.

Local Open Scope R_scope.

(** * The extended-real Cost quantale

    Seven Sketches, Definition 2.90 and Example 2.91 (printed pp. 71–72,
    PDF pp. 83–84): nonnegative extended reals in the reversed order,
    addition with infinity, and truncated subtraction. Infinity is
    bottom; zero is the tensor unit and top. This uses the existing
    [Rinf] from [Instance/Met/Extended.v], restricted to nonnegative
    values. Real completeness constructs arbitrary joins as infima.
    The empty and all-infinite cases yield infinity; no choice on the
    index type is introduced.

    AXIOMS: this concrete model is not axiom-free. [Print Assumptions
    cost_quantale] reports [ClassicalDedekindReals.sig_forall_dec],
    [ClassicalDedekindReals.sig_not_dec],
    [functional_extensionality_dep], and [proof_irrelevance]. The first
    three are inherited from the standard library real construction and
    completeness; the last identifies nonnegativity proofs in [cost_ext].
    The general [Quantale] theory does not inherit these assumptions. *)
Definition Cost := {r : Rinf | Rinf_le Rinf_zero r}.
Definition cost_order (a b : Cost) : Prop := Rinf_le (proj1_sig b) (proj1_sig a).

Definition cost_preorder : PreOrder cost_order := {|
  PreOrder_Reflexive := fun a => Rinf_le_refl (proj1_sig a);
  PreOrder_Transitive := fun a b c Hab Hbc =>
    Rinf_le_trans (proj1_sig c) (proj1_sig b) (proj1_sig a) Hbc Hab
|}.

Lemma cost_ext (a b : Cost) : proj1_sig a = proj1_sig b -> a = b.
Proof.
  destruct a as [x Hx], b as [y Hy]. cbn. intros ->.
  f_equal. apply proof_irrelevance.
Qed.

Lemma cost_antisymmetric (a b : Cost) : cost_order a b -> cost_order b a -> a = b.
Proof.
  unfold cost_order. intros Hab Hba. apply cost_ext.
  destruct (proj1_sig a), (proj1_sig b); cbn in *; try contradiction; try reflexivity.
  f_equal. now apply Rle_antisym.
Qed.

Definition cost_zero : Cost := exist _ Rinf_zero (Rinf_le_refl Rinf_zero).
Definition cost_infinity : Cost := exist _ RInf (Rinf_le_RInf Rinf_zero).

Lemma cost_plus_nonnegative (a b : Cost) :
  Rinf_le Rinf_zero (Rinf_plus (proj1_sig a) (proj1_sig b)).
Proof.
  destruct a as [[x|] Hx], b as [[y|] Hy]; cbn in *; try exact I.
  now apply Rplus_le_le_0_compat.
Qed.

Definition cost_plus (a b : Cost) : Cost :=
  exist _ (Rinf_plus (proj1_sig a) (proj1_sig b)) (cost_plus_nonnegative a b).

Definition Cost_OrderedMonoid : OrderedCommutativeMonoid cost_preorder.
Proof.
  refine {| ocm_unit := cost_zero; ocm_op := cost_plus |}.
  - intros [[a|] Ha] [[b|] Hb] [[c|] Hc]; unfold cost_order; cbn;
      intros; solve [exact I | contradiction | now apply Rplus_le_compat_r].
  - intros [[a|] Ha]; apply cost_ext; cbn; [now rewrite Rplus_0_l|reflexivity].
  - intros [[a|] Ha] [[b|] Hb] [[c|] Hc]; apply cost_ext; cbn; try reflexivity.
    now rewrite Rplus_assoc.
  - intros [[a|] Ha] [[b|] Hb]; apply cost_ext; cbn; try reflexivity.
    now rewrite Rplus_comm.
Defined.

Definition cost_monoidal : SymmetricMonoidalPreorder cost_preorder :=
  OrderedMonoid_SymmetricMonoidalPreorder Cost_OrderedMonoid.

(** [v,w] = max(0,w-v) for finite v and w. An infinite v pays any cost,
    even infinity, so [∞,∞] = 0. A finite v cannot pay infinity. *)
Definition cost_residual (v w : Cost) : Cost :=
  match proj1_sig v, proj1_sig w with
  | RInf, _ => cost_zero
  | RFin _, RInf => cost_infinity
  | RFin x, RFin y => exist _ (RFin (Rmax 0 (y - x))) (Rmax_l _ _)
  end.

Lemma cost_residuation (a v w : Cost) :
  cost_order (cost_plus a v) w <-> cost_order a (cost_residual v w).
Proof.
  destruct a as [[r|] Hr], v as [[x|] Hx], w as [[y|] Hy];
    unfold cost_order; cbn in *; try tauto.
  split.
  - intro H. apply Rmax_lub; [exact Hr|lra].
  - intro H. pose proof (Rmax_r 0 (y - x)). lra.
Qed.

Definition cost_closed : ClosedMonoidalPreorder cost_preorder cost_monoidal :=
  closed_monoidal_preorder cost_preorder cost_monoidal cost_residual cost_residuation.

(** The two decisions already used by stdlib real completeness suffice:
    search the natural numbers for an upper bound. Double negation
    gives a bound since each real inequality is stable. This avoids any
    informative choice or excluded middle on the index type. *)
Local Definition cost_bound_dec (E : R -> Prop) : {bound E} + {~ bound E}.
Proof.
  pose (B := fun n : nat => is_upper_bound E (INR n)).
  assert (dec : forall n, {~ B n} + {~ ~ B n}).
  { intro n. destruct (ClassicalDedekindReals.sig_not_dec (B n)); [now right|now left]. }
  destruct (ClassicalDedekindReals.sig_forall_dec (fun n => ~ B n) dec)
    as [[n Hn]|H].
  - left. exists (INR n). intros x Hx. apply Rnot_lt_le.
    intros Hlt. apply Hn. intros Hb. exact (Rle_not_lt _ _ (Hb x Hx) Hlt).
  - right. intros [x Hx].
    pose (z := Z.max 0 (up x)). apply (H (Z.to_nat z)).
    intros y Hy. eapply Rle_trans; [exact (Hx y Hy)|].
    rewrite INR_IZR_INZ, Z2Nat.id by apply Z.le_max_l.
    eapply Rle_trans; [exact (Rlt_le _ _ (proj1 (archimed x)))|].
    apply IZR_le, Z.le_max_r.
Defined.

(** Joins in Cost are ordinary infima. The finite lower bounds contain
    zero, and each finite entry bounds them above. The unbounded case
    covers both empty and entirely infinite families. *)
Definition cost_joins : HasAllJoins cost_order.
Proof.
  intros Ix d.
  pose (E := fun x : R => forall i : Ix, Rinf_le (RFin x) (proj1_sig (d i))).
  assert (H0 : E 0) by exact (fun i => proj2_sig (d i)).
  assert (entry_bound : forall i r, proj1_sig (d i) = RFin r -> is_upper_bound E r).
  { intros i r Hi x Hx. specialize (Hx i). now rewrite Hi in Hx. }
  destruct (cost_bound_dec E) as [Hb|Hu].
  - destruct (completeness E Hb (ex_intro _ 0 H0)) as [m [Hupper Hleast]].
    exists (exist _ (RFin m) (Hupper 0 H0)). split.
    + intro i. change (Rinf_le (RFin m) (proj1_sig (d i))).
      destruct (proj1_sig (d i)) as [r|] eqn:Hi; [|exact I].
      exact (Hleast r (entry_bound i r Hi)).
    + intros [[r|] Hr] Hlower.
      * exact (Hupper r Hlower).
      * exfalso. assert (H : E (m + 1)).
        { intro i. specialize (Hlower i).
          change (Rinf_le RInf (proj1_sig (d i))) in Hlower.
          destruct (proj1_sig (d i)); [contradiction|exact I]. }
        pose proof (Hupper _ H). lra.
  - exists cost_infinity. split.
    + intro i. change (Rinf_le RInf (proj1_sig (d i))).
      destruct (proj1_sig (d i)) as [r|] eqn:Hi; [|exact I].
      exfalso. apply Hu. exists r. exact (entry_bound i r Hi).
    + intros a _. exact (Rinf_le_RInf (proj1_sig a)).
Defined.

Definition cost_quantale : Quantale cost_preorder := {|
  q_monoidal := cost_monoidal;
  q_closed := cost_closed;
  q_joins := cost_joins
|}.

Definition cost_skeletal : QuantaleSkeletal cost_quantale :=
  snd (Proset_Skeletal_iff_Antisymmetric cost_preorder) cost_antisymmetric.
