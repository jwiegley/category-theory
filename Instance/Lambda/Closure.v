Require Import Category.Lib.
Require Import Category.Instance.Lambda.Ty.
Require Import Category.Instance.Lambda.Exp.
Require Import Category.Instance.Lambda.Value.
Require Import Category.Instance.Lambda.Sub.
Require Import Category.Instance.Lambda.Step.
Require Import Category.Instance.Lambda.Multi.
Require Import Category.Instance.Lambda.Norm.
Require Import Category.Instance.Proset.Monotone.
Require Import Category.Instance.Proset.Monad.

From Equations Require Import Equations.
Set Equations With UIP.

(** * Normalization as a closure operator (#766)

    Fong and Spivak, Seven Sketches in Compositionality, §1.4.4,
    Example 1.121 (printed p. 34, PDF p. 46; 7sketches:1.4.4:example121).
    Order expressions by rewritability [e --->* e']. Monotonicity says
    normalization respects rewritability; extensivity says it performs only
    permissible rewrites; idempotence says reducing the result again changes
    nothing. Here even [norm e = norm e'] holds along any reduction path.
    These equalities compare expressions, not morphisms.

    This is the weak, left-to-right call-by-value [Step] of Step.v. In an
    open context, reduction may stop at a non-value such as [VAR v]. Thus
    Norm.v's [strong_normalization], for closed terms only, does not supply
    the required map. We compute a witness of [normal_form_of] in every
    context by a logical predicate on values and blocked terms.

    The machine [run] of Eval.v is not the witness. Its pair continuations
    cycle without evaluating the components, and its function continuation
    cannot consume a pair argument. This construction is independent of
    [run]; no agreement is claimed while those defects stand. *)

Module NormReduction.

(* On Rocq 9.3, [Print Assumptions] reports [proof_irrelevance] for
   [Step_deterministic], [normal_forms_unique] and [multistep_AppR].
   Use dependent elimination on the decidable indices instead of [inv],
   and lift [ST_AppR] directly below. *)

Lemma step_unique {Γ τ} (e x y : Exp Γ τ) :
  e ---> x → e ---> y → x = y.
Proof.
  intros p. revert y.
  induction p; intros z q; dependent elimination q;
    try reflexivity; try solve [f_equal; auto].
  all: exfalso; eauto using Value_irreducible, PairP, LambdaP.
Qed.

Lemma normal_unique {Γ τ} (e x y : Exp Γ τ) :
  normal_form_of e x → normal_form_of e y → x = y.
Proof.
  intros [p nx] [q ny]. revert y q ny.
  induction p as [x | x y z step p ih]; intros v q nv; dependent elimination q.
  - reflexivity.
  - exfalso. eapply nx; eassumption.
  - exfalso. eapply nv; eassumption.
  - apply ih; [exact nx | | exact nv].
    erewrite (step_unique _ _ _ step); eassumption.
Qed.

(* A blocked term stops the enclosing evaluation context. The right-hand
   frames require a value on the left, just as in the rules for [Step]. *)
Definition blocked {Γ τ} (e : Exp Γ τ) := normal_form Step e ∧ ¬ ValueP e.

Local Ltac blocked_form :=
  intros; unfold blocked, normal_form in *;
  repeat match goal with H : _ ∧ _ |- _ => destruct H end;
  split; [intros z step; dependent elimination step
         |intro val; dependent elimination val];
  eauto using Value_irreducible, PairP, LambdaP.

Lemma blocked_var {Γ τ} (v : Var Γ τ) : blocked (VAR v).
Proof. blocked_form. Qed.

Lemma blocked_pair_l {Γ a b} (x : Exp Γ a) (y : Exp Γ b) :
  blocked x → blocked (Pair x y).
Proof. blocked_form. Qed.

Lemma blocked_pair_r {Γ a b} (x : Exp Γ a) (y : Exp Γ b) :
  ValueP x → blocked y → blocked (Pair x y).
Proof. blocked_form. Qed.

Lemma blocked_fst {Γ a b} (p : Exp Γ (TyPair a b)) :
  blocked p → blocked (Fst p).
Proof. blocked_form. Qed.

Lemma blocked_snd {Γ a b} (p : Exp Γ (TyPair a b)) :
  blocked p → blocked (Snd p).
Proof. blocked_form. Qed.

Lemma blocked_app_l {Γ a b} (f : Exp Γ (TyArrow a b)) (x : Exp Γ a) :
  blocked f → blocked (APP f x).
Proof. blocked_form. Qed.

Lemma blocked_app_r {Γ a b} (f : Exp Γ (TyArrow a b)) (x : Exp Γ a) :
  ValueP f → blocked x → blocked (APP f x).
Proof. blocked_form. Qed.

Lemma app_left {Γ a b} {f g : Exp Γ (TyArrow a b)} {x : Exp Γ a} :
  f --->* g → APP f x --->* APP g x.
Proof.
  intros p. induction p; [constructor |].
  eapply multi_step; [apply ST_AppL; eassumption | assumption].
Qed.

Lemma app_right {Γ a b} {f : Exp Γ (TyArrow a b)} {x y : Exp Γ a} :
  ValueP f → x --->* y → APP f x --->* APP f y.
Proof.
  intros v p. induction p; [constructor |].
  eapply multi_step; [apply ST_AppR; eassumption | assumption].
Qed.

(* An evaluation carries its path and either a blocked term or a value
   meeting the postcondition. At product type we can evaluate projections;
   at arrow type we can apply the value to any ready value. Each such
   elimination asks for readiness only at strictly smaller types. *)
Definition evaluates {Γ τ} (P : Exp Γ τ → Type) (e : Exp Γ τ) :=
  ∃ v, e --->* v ∧ (blocked v ∨ (ValueP v ∧ P v)).

Fixpoint ready {Γ} (τ : Ty) : Exp Γ τ → Type :=
  match τ with
  | TyUnit => fun _ => unit
  | TyPair a b => fun p =>
      evaluates (ready a) (Fst p) ∧ evaluates (ready b) (Snd p)
  | TyArrow a b => fun f =>
      ∀ x, ValueP x → ready a x → evaluates (ready b) (APP f x)
  end.

Definition reducible {Γ τ} (e : Exp Γ τ) := evaluates (ready τ) e.

Definition prepend {Γ τ} {e e' : Exp Γ τ} (p : e --->* e')
  (r : reducible e') : reducible e.
Proof.
  destruct r as [v [q h]].
  exists v. split; [exact (multi_trans Step _ _ _ p q) | exact h].
Defined.

(* Fundamental lemma, transparent so the first projection computes. In the
   lambda case, extending the substitution by the argument value gives the
   reduct by [SubExp_Push]; the body is a structural subterm. *)
Definition sub_reducible {Γ Δ τ} (e : Exp Δ τ) (σ : Sub Γ Δ) :
  (∀ a (v : Var Δ a), reducible (SubVar σ v)) → reducible (SubExp σ e).
Proof.
  revert σ. induction e; intros σ vars; cbn [SubExp].
  - exists EUnit. split; [constructor | right; split; constructor].
  - destruct (IHe1 σ vars) as [x [p [bx | [vx rx]]]].
    + exists (Pair x (SubExp σ e2)). split.
      * now apply multistep_Pair1.
      * left. now apply blocked_pair_l.
    + destruct (IHe2 σ vars) as [y [q hy]].
      exists (Pair x y). split; [now apply multistep_Pair |].
      destruct hy as [blocked_y | [vy ry]].
      * left. now apply blocked_pair_r.
      * right. split; [now constructor | split].
        -- exists x. split; [apply multi_R; now constructor | now right].
        -- exists y. split; [apply multi_R; now constructor | now right].
  - destruct (IHe σ vars) as [p [q [bp | [_ [r _]]]]].
    + exists (Fst p). split.
      * now apply multistep_Fst1.
      * left. now apply blocked_fst.
    + exact (prepend (multistep_Fst1 q) r).
  - destruct (IHe σ vars) as [p [q [bp | [_ [_ s]]]]].
    + exists (Snd p). split.
      * now apply multistep_Snd1.
      * left. now apply blocked_snd.
    + exact (prepend (multistep_Snd1 q) s).
  - apply vars.
  - eexists. split; [apply multi_refl | right]. split; [constructor |].
    intros x vx rx.
    apply (prepend (e':=SubExp (Push x σ) e)).
    + apply multi_R. rewrite SubExp_Push. now constructor.
    + apply IHe. intros a v. dependent elimination v.
      * exists x. split; [constructor | now right].
      * exact (vars _ v).
  - destruct (IHe1 σ vars) as [f [p [bf | [vf rf]]]].
    + exists (APP f (SubExp σ e2)). split.
      * now apply app_left.
      * left. now apply blocked_app_l.
    + apply (prepend (app_left (x:=SubExp σ e2) p)).
      destruct (IHe2 σ vars) as [x [q [bx | [vx rx]]]].
      * exists (APP f x). split.
        -- now apply app_right.
        -- left. now apply blocked_app_r.
      * exact (prepend (app_right vf q) (rf x vx rx)).
Defined.

Definition at_identity {Γ τ} (e : Exp Γ τ) : reducible (SubExp idSub e).
Proof.
  apply sub_reducible. intros a v. exists (VAR v). split.
  - rewrite SubVar_idSub. constructor.
  - left. apply blocked_var.
Defined.

End NormReduction.

(* Use [SubExp_idSub] in the proof only: transporting the whole witness
   along this opaque equality would prevent [norm] from computing. *)
Definition norm {Γ τ} (e : Exp Γ τ) : Exp Γ τ :=
  projT1 (NormReduction.at_identity e).

Lemma norm_spec {Γ τ} (e : Exp Γ τ) : normal_form_of e (norm e).
Proof.
  unfold norm. destruct (NormReduction.at_identity e) as [v [p h]]. cbn [projT1].
  split.
  - now rewrite SubExp_idSub in p.
  - destruct h as [[n _] | [val _]].
    + exact n.
    + intros y. now apply Value_irreducible.
Qed.

Definition norm_sound {Γ τ} (e : Exp Γ τ) : e --->* norm e := fst (norm_spec e).

Definition norm_extensive {Γ τ} (e : Exp Γ τ) : e --->* norm e := norm_sound e.

Lemma norm_invariant {Γ τ} (e e' : Exp Γ τ) :
  e --->* e' → norm e = norm e'.
Proof.
  intros p. apply (NormReduction.normal_unique e); [apply norm_spec |].
  split.
  - exact (multi_trans Step _ _ _ p (norm_sound e')).
  - exact (snd (norm_spec e')).
Qed.

Lemma norm_monotone {Γ τ} (e e' : Exp Γ τ) :
  e --->* e' → norm e --->* norm e'.
Proof. intros p. rewrite (norm_invariant _ _ p). constructor. Qed.

Lemma norm_idempotent {Γ τ} (e : Exp Γ τ) : norm (norm e) = norm e.
Proof. symmetry. apply norm_invariant, norm_sound. Qed.

(* [multi_PreOrder] is Type-valued. The [ClosureOperator] record of #463
   uses the standard library's Prop-valued [RelationClasses.PreOrder], so
   forget path data only here, not in the normalization laws above. *)
Definition rewritable {Γ τ} (e e' : Exp Γ τ) : Prop := inhabited (e --->* e').

Definition rewritable_PreOrder {Γ τ} :
  RelationClasses.PreOrder (@rewritable Γ τ).
Proof.
  split.
  - intros e. constructor. constructor.
  - intros x y z [p] [q]. constructor. exact (multi_trans Step _ _ _ p q).
Qed.

Definition Norm_ClosureOperator {Γ τ} : ClosureOperator (@rewritable_PreOrder Γ τ).
Proof.
  unshelve refine {| cl_fun := {| mono_map := norm; mono_pres := _ |} |}.
  - intros x y [p]. exact (inhabits (norm_monotone _ _ p)).
  - intros e. exact (inhabits (norm_extensive e)).
  - intros e. cbn [mono_map]. rewrite norm_idempotent. constructor. constructor.
Defined.
