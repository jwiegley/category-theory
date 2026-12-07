Require Import Stdlib.QArith.QArith Stdlib.micromega.Lqa.
Require Import Stdlib.Reals.Cauchy.ConstructiveCauchyReals.
Require Import Stdlib.Reals.Cauchy.ConstructiveCauchyRealsMult.
Require Import Stdlib.Reals.Cauchy.ConstructiveCauchyAbs.
Require Import Category.Lib.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Top.Prop.
Require Import Category.Instance.Top.Circle.
Require Import Category.Instance.Top.Opens.
Require Import Category.Structure.HeytingAlgebra.

(** * Computing with the opens of the usual real line

    Use the positive-radius neighbourhoods of [PRLine], not the discrete
    topology on its points. A strict inequality on the Cauchy reals is
    witnessed at a finite precision. [CRealLtProp] expresses its truth
    in [Prop], as required for an open predicate. Locatedness between two
    separated bounds suffices throughout; there is no trichotomy of reals. *)
Local Open Scope CReal_scope.

(** The closed ball defining [PRLine] contains both of its endpoints. *)
Lemma rball_bounds (x y : CReal) (e : Q) :
  rball x y e <-> x - inject_Q e <= y <= x + inject_Q e.
Proof.
  unfold rball. split.
  - intro h. destruct (CReal_abs_def2 _ _ h) as [r l].
    pose proof (CReal_plus_le_compat_l x _ _ l) as hl.
    pose proof (CReal_plus_le_compat_l x _ _ r) as hr.
    assert (E : CRealEq (x + (y - x)) y) by ring. rewrite E in hl, hr.
    exact (conj hl hr).
  - intros [l r]. apply CReal_abs_le. split; apply (CReal_plus_le_reg_l x);
      setoid_replace (x + (y - x))%CReal with y by ring; assumption.
Qed.

Local Lemma side_points (x : CReal) (e : Q) (h : Qlt 0 e) :
  (CRealLt (x - inject_Q e) x * CRealLt x (x + inject_Q e))%type.
Proof.
  pose proof (inject_Q_lt _ _ h) as he.
  split.
  - apply (CReal_plus_lt_reg_r (inject_Q e)).
    setoid_replace (x - inject_Q e + inject_Q e)%CReal with (x + 0)%CReal by ring.
    apply CReal_plus_lt_compat_l; exact he.
  - rewrite <- (CReal_plus_0_r x) at 1. apply CReal_plus_lt_compat_l; exact he.
Qed.

Lemma propen_lower (a : Q) : propen (fun x => CRealLtProp x (inject_Q a)).
Proof.
  intros x h. destruct (CRealQ_dense _ _ (CRealLtEpsilon _ _ h)) as [q [xq qa]].
  pose proof (lt_inject_Q _ _ qa). exists (a-q)%Q. split; [lra|].
  intros y b. apply rball_bounds in b as [_ hi]. apply CRealLtForget.
  eapply CReal_le_lt_trans; [exact hi|].
  pose proof (CReal_plus_lt_compat_r (inject_Q (a-q)) _ _ xq) as k.
  rewrite <- inject_Q_plus in k. setoid_replace (q + (a-q))%Q with a in k by ring. exact k.
Qed.

Lemma propen_upper (a : Q) : propen (fun x => CRealLtProp (inject_Q a) x).
Proof.
  intros x h. destruct (CRealQ_dense _ _ (CRealLtEpsilon _ _ h)) as [q [aq qx]].
  pose proof (lt_inject_Q _ _ aq). exists (q-a)%Q. split; [lra|].
  intros y b. apply rball_bounds in b as [lo _]. apply CRealLtForget.
  eapply CReal_lt_le_trans; [|exact lo].
  pose proof (CReal_plus_lt_compat_r (CReal_opp (inject_Q (q-a))) _ _ qx) as k.
  rewrite <- opp_inject_Q, <- inject_Q_plus in k.
  setoid_replace (q + -(q-a))%Q with a in k by ring. exact k.
Qed.

(** An open disjoint from a lower ray lies strictly above the boundary:
    its ball extends to the left of each of its points. Dually for an
    upper ray. These are strict conclusions even at an endpoint. *)
Lemma above_of_avoids_lower (W : CReal → Prop) (hw : propen W) (a : Q)
  (avoid : ∀ z, W z → CRealLtProp z (inject_Q a) → False) :
  ∀ x, W x → CRealLtProp (inject_Q a) x.
Proof.
  intros x wx. destruct (hw x wx) as [e [pos ball]].
  destruct (side_points x e pos) as [l r].
  assert (ww : W (x - inject_Q e)).
  { apply ball, rball_bounds. split; [apply CRealLe_refl|].
    exact (CRealLt_asym _ _ (CReal_lt_trans _ _ _ l r)). }
  apply CRealLtForget. eapply CReal_le_lt_trans; [|exact l].
  intro k. exact (avoid _ ww (CRealLtForget _ _ k)).
Qed.

Lemma below_of_avoids_upper (W : CReal → Prop) (hw : propen W) (a : Q)
  (avoid : ∀ z, W z → CRealLtProp (inject_Q a) z → False) :
  ∀ x, W x → CRealLtProp x (inject_Q a).
Proof.
  intros x wx. destruct (hw x wx) as [e [pos ball]].
  destruct (side_points x e pos) as [l r].
  assert (ww : W (x + inject_Q e)).
  { apply ball, rball_bounds. split; [|apply CRealLe_refl].
    exact (CRealLt_asym _ _ (CReal_lt_trans _ _ _ l r)). }
  apply CRealLtForget. eapply CReal_lt_le_trans; [exact r|].
  intro k. exact (avoid _ ww (CRealLtForget _ _ k)).
Qed.

Lemma outside_of_avoids_interval (W : CReal → Prop) (hw : propen W) (a b : Q)
  (ab : Qlt a b) (avoid : ∀ z, W z → CRealLtProp (inject_Q a) z → CRealLtProp z (inject_Q b) → False) :
  ∀ x, W x → CRealLtProp x (inject_Q a) \/ CRealLtProp (inject_Q b) x.
Proof.
  intros x wx. destruct (CRealLt_dec _ _ x (inject_Q_lt _ _ ab)) as [ax|xb].
  - right. refine (above_of_avoids_lower _ (propen_inter W _ hw (propen_upper a)) b _ x
                      (conj wx (CRealLtForget _ _ ax))).
    intros z [w az] zb; exact (avoid z w az zb).
  - left. refine (below_of_avoids_upper _ (propen_inter W _ hw (propen_lower b)) a _ x
                     (conj wx (CRealLtForget _ _ xb))).
    intros z [w zb] az; exact (avoid z w az zb).
Qed.

Definition real_lower (a : Q) := @open_of_predicate PRLine _ (propen_lower a).
Definition real_upper (a : Q) := @open_of_predicate PRLine _ (propen_upper a).
Definition real_interval (a b : Q) := open_meet (real_upper a) (real_lower b).
Definition real_exterior (a b : Q) := open_join (real_lower a) (real_upper b).

Lemma real_interval_at (a b : Q) (x : CReal) :
  open_members (real_interval a b) x <-> CRealLtProp (inject_Q a) x /\ CRealLtProp x (inject_Q b).
Proof. apply open_meet_at. Qed.

Lemma real_exterior_at (a b : Q) (x : CReal) :
  open_members (real_exterior a b) x <-> CRealLtProp x (inject_Q a) \/ CRealLtProp (inject_Q b) x.
Proof. apply open_join_at. Qed.

Local Lemma lt_chain (x y z : CReal) : CRealLtProp x y → CRealLtProp y z → CRealLtProp x z.
Proof. intros h k. apply CRealLtForget. eapply CReal_lt_trans; apply CRealLtEpsilon; eassumption. Qed.

Local Lemma not_both (x y : CReal) : CRealLtProp x y → CRealLtProp y x → False.
Proof. intros h k; exact (CRealLt_asym _ _ (CRealLtEpsilon _ _ h) (CRealLtEpsilon _ _ k)). Qed.

Local Lemma qstrict (a b : Q) : Qlt a b → CRealLtProp (inject_Q a) (inject_Q b).
Proof. intro h; apply CRealLtForget, inject_Q_lt; exact h. Qed.

Lemma real_neg_lower (b : Q) : hey_not (Opens_Heyting PRLine) (real_lower b) ≈ real_upper b.
Proof.
  apply opens_impl_eq.
  - intros x bx xb; exact (False_rect _ (not_both _ _ bx xb)).
  - intros W k x wx. refine (above_of_avoids_lower _ (open_is_open W) b _ x wx).
    intros z w h. exact (proj1 (@open_bot_at PRLine z) (k z w h)).
Qed.

Lemma real_neg_interval (a c : Q) (ac : Qlt a c) :
  hey_not (Opens_Heyting PRLine) (real_interval a c) ≈ real_exterior a c.
Proof.
  apply opens_impl_eq.
  - intros x e v. apply real_interval_at in v as [ax xc]. exfalso.
    apply real_exterior_at in e as [xa|cx]; [exact (not_both _ _ xa ax)|exact (not_both _ _ cx xc)].
  - intros W k x wx. apply real_exterior_at.
    apply (outside_of_avoids_interval _ (open_is_open W) a c ac); [|exact wx].
    intros z wz az zc. apply (proj1 (@open_bot_at PRLine z)), (k z wz), real_interval_at; now split.
Qed.

(** Example 7.58. Work with ordered rational endpoints [a < b < c]; the
    book takes [-4 < 3 < 4], [U = (-∞,b)] and [V = (a,c)]. *)
Section Connectives.
Context (a b c : Q) (ab : Qlt a b) (bc : Qlt b c).
Local Abbreviation U := (real_lower b).
Local Abbreviation V := (real_interval a c).
Local Abbreviation H := (Opens_Heyting PRLine).

Lemma real_meet_ray_interval : open_meet U V ≈ real_interval a b.
Proof using bc.
  intro x. change (open_members (open_meet U V) x <-> open_members (real_interval a b) x).
  rewrite open_meet_at, !real_interval_at. split.
  - intros [xb [ax _]]; now split.
  - intros [ax xb]. split; [exact xb|]. split; [exact ax|].
    exact (lt_chain _ _ _ xb (qstrict _ _ bc)).
Qed.

Lemma real_join_ray_interval : open_join U V ≈ real_lower c.
Proof using ab bc.
  intro x. change (open_members (open_join U V) x <-> open_members (real_lower c) x).
  rewrite open_join_at, real_interval_at. split.
  - intros [xb|[_ xc]]; [exact (lt_chain _ _ _ xb (qstrict _ _ bc))|exact xc].
  - intro xc. destruct (CRealLt_dec _ _ x (inject_Q_lt _ _ ab)) as [ax|xb].
    + right; exact (conj (CRealLtForget _ _ ax) xc).
    + left; exact (CRealLtForget _ _ xb).
Qed.

Lemma real_ray_implies_interval : hey_impl H U V ≈ real_upper a.
Proof using ab bc.
  apply opens_impl_eq.
  - intros x ax xb. apply real_interval_at. exact (conj ax (lt_chain _ _ _ xb (qstrict _ _ bc))).
  - intros W k x wx. refine (above_of_avoids_lower _ (open_is_open W) a _ x wx).
    intros z wz za. specialize (k z wz (lt_chain _ _ _ za (qstrict _ _ ab))).
    apply real_interval_at in k as [az _]. exact (not_both _ _ za az).
Qed.

Lemma real_interval_implies_ray : hey_impl H V U ≈ real_exterior b c.
Proof using ab bc.
  apply opens_impl_eq.
  - intros x e v. apply real_exterior_at in e as [xb|cx]; [exact xb|].
    apply real_interval_at in v as [_ xc]. contradiction (not_both _ _ cx xc).
  - intros W k x wx. apply real_exterior_at.
    apply (outside_of_avoids_interval _ (open_is_open W) b c bc); [|exact wx].
    intros z wz bz zc. apply (not_both _ _ bz), (k z wz), real_interval_at.
    exact (conj (lt_chain _ _ _ (qstrict _ _ ab) bz) zc).
Qed.
End Connectives.

Definition example758_U := real_lower 3.
Definition example758_V := real_interval (-4) 4.

(** On the full real line the last displayed value in Seven Sketches,
    Example 7.58, omits (4,∞). That ray is disjoint from V: in particular
    5 belongs to V ⇒ U, but not to U. The open boundary at 4 matters. *)
Theorem example758_values :
  let H := Opens_Heyting PRLine in let U := example758_U in let V := example758_V in
  (open_meet U V ≈ real_interval (-4) 3) * (open_join U V ≈ real_lower 4) *
  (hey_not H U ≈ real_upper 3) * (hey_not H V ≈ real_exterior (-4) 4) *
  (hey_impl H U V ≈ real_upper (-4)) * (hey_impl H V U ≈ real_exterior 3 4).
Proof.
  intros H U V. repeat apply pair.
  - apply real_meet_ray_interval; reflexivity.
  - apply real_join_ray_interval; reflexivity.
  - apply real_neg_lower.
  - apply real_neg_interval; reflexivity.
  - apply real_ray_implies_interval; reflexivity.
  - apply real_interval_implies_ray; reflexivity.
Qed.

Lemma example758_five :
  open_members (hey_impl (Opens_Heyting PRLine) example758_V example758_U) (inject_Q 5) /\
  ~ open_members example758_U (inject_Q 5).
Proof.
  split.
  - apply (proj2 (snd example758_values (inject_Q 5))), real_exterior_at.
    right; apply qstrict; reflexivity.
  - intro h. exact (not_both _ _ h (qstrict 3 5 eq_refl)).
Qed.

Corollary example758_printed_value_false :
  (hey_impl (Opens_Heyting PRLine) example758_V example758_U ≈ example758_U) → False.
Proof. intro h; exact (proj2 example758_five (proj1 (h _) (proj1 example758_five))). Qed.
