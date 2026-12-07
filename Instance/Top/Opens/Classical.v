Require Import Stdlib.QArith.QArith.
Require Import Stdlib.Reals.Cauchy.ConstructiveCauchyReals.
Require Stdlib.Reals.ClassicalDedekindReals.
Require Import Category.Lib.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Top.Opens.
Require Import Category.Instance.Top.Opens.RealLine.
Require Import Category.Instance.Top.Opens.Counterexamples.

(** * The punctured open as a negative complement

    [punctured_line] is defined by positive apartness. To read it as
    the set-theoretic complement of equality to zero, it suffices to
    decide the two strict comparisons. Keep this one use of the standard
    library's limited principle of omniscience out of the constructive
    computations on [PRLine] and [PInterval]. *)
Lemma punctured_is_complement (x : CReal) :
  open_members punctured_line x <-> ~ CRealEq x (inject_Q 0).
Proof.
  unfold punctured_line. rewrite real_exterior_at. split.
  - intros [l|r] [lo hi]; [exact (lo (CRealLtEpsilon _ _ l))|exact (hi (CRealLtEpsilon _ _ r))].
  - intro ne. destruct (CRealLt_lpo_dec x (inject_Q 0) ClassicalDedekindReals.sig_forall_dec) as [l|nl].
    + left; now apply CRealLtForget.
    + destruct (CRealLt_lpo_dec (inject_Q 0) x ClassicalDedekindReals.sig_forall_dec) as [r|nr].
      * right; now apply CRealLtForget.
      * contradiction (ne (conj nl nr)).
Qed.
