Require Import Stdlib.Arith.PeanoNat.
Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Functor.Bifunctor.
Require Import Category.Structure.Monoidal.
Require Import Category.Construction.PROP.
Require Import Category.Construction.PROP.Signature.
Require Import Category.Construction.PROP.Term.
Require Import Category.Construction.PROP.TermEq.
Require Import Category.Construction.PROP.Free.
Require Import Category.Construction.PROP.Instance.
Require Import Category.Construction.PROP.Interp.
Require Import Category.Construction.PROP.Universal.
Require Import Category.Construction.PROP.StrictPROP.
Require Import Category.Construction.PROP.Functor.
Require Import Category.Construction.Quotient.
Require Import Category.Instance.FinSet.
Require Import Category.Instance.FinSet.Skeleton.
Require Import Category.Instance.FinSet.Bij.
Require Import Category.Construction.PROP.Instance.Empty.Adjacent.
Local Open Scope nat_scope.
Local Open Scope term_scope.

(** * The free PROP on no generators (Seven Sketches, Example 5.27)

    In the book a labelling into the empty set leaves only the boundary
    bijection. Here the syntax still contains all the structural maps.
    We interpret them as bijections, then use [EmptyWires.peel] to show
    that a term is determined modulo [TermEq] by this permutation. *)
Local Abbreviation T := (Term Empty_Sig).
Local Infix "≃" := (TermEq Empty_Sig) (at level 70).
Import EmptyWires.

Local Definition Bij_HomEqProp : HomEqProp Bij := @Build_HomEqProp Bij
  (fun _ _ f g => forall i, to f i = to g i)
  (fun _ _ _ _ H => fst H)
  (fun _ _ f g => to_equiv_implies_iso_equiv f g).
Definition empty_valuation : Valuation Bij_PROP Empty_Sig := fun _ _ g => match g with end.
Definition Empty_to_Bij : PROPFunctor (FreePROP Empty_Sig) Bij_PROP :=
  @PROPFunctor_of_InterpF Empty_Sig Bij_PROP Bij_HomEqProp Nat.eq_dec empty_valuation.
Definition empty_eval {m n} (t : T m n) : m ~{Bij}~> n :=
  interp Bij_PROP Empty_Sig empty_valuation t.

Module PermutationNormalForm.
Definition act {m n} (t : T m n) : Fin.t m -> Fin.t n := to (empty_eval t).
Lemma sound {m n} {s t : T m n} (H : s ≃ t) (i : Fin.t m) : act s i = act t i.
Proof. exact (fst (@fmap_respects _ _ Empty_to_Bij m n s t H) i). Qed.
Lemma act_comp {m n p} (g : T n p) (f : T m n) (i : Fin.t m) :
  act (g ⊙t f) i = act g (act f i).
Proof. reflexivity. Qed.
Lemma act_lift {m n} (t : T m n) (i : Fin.t m) :
  act (lift t) (Fin.FS i) = Fin.FS (act t i).
Proof. reflexivity. Qed.
Lemma act_insert {n} (i : Fin.t (S n)) : act (insert i) Fin.F1 = i.
Proof.
  induction n as [|n IH].
  - rewrite (fin1_unique i). reflexivity.
  - pattern i; apply (Fin.caseS' i); [reflexivity|].
    intro j. change (Fin.FS (act (insert j) Fin.F1) = Fin.FS j). now rewrite IH.
Qed.
Lemma cancel {m n} (t : T m n) (i j : Fin.t m) : act t i = act t j -> i = j.
Proof.
  intro E. exact (eq_trans (eq_sym (iso_from_to (empty_eval t) i))
    (eq_trans (f_equal (from (empty_eval t)) E) (iso_from_to (empty_eval t) j))).
Qed.

Lemma decompose {m n} (t : T (S m) (S n)) :
  exists u : T m n, t ≃ insert (act t Fin.F1) ⊙t lift u.
Proof.
  destruct (peel t Fin.F1) as [j [u H]].
  assert (E : t ≃ insert j ⊙t lift u).
  { eapply TE_trans; [apply TE_sym, TE_id_right|].
    eapply TE_trans; [|exact H]. apply TE_comp_cong; [apply TE_refl|apply TE_sym, insert_first]. }
  assert (K : act t Fin.F1 = j).
  { rewrite (sound E). exact (act_insert j). }
  exists u; now rewrite K.
Qed.

Theorem complete {m n} (s t : T m n) (H : forall i, act s i = act t i) : s ≃ t.
Proof.
  revert n s t H. induction m as [|m IH]; intros [|n] s t H.
  - exact (TE_trans _ _ _ (peel s) (TE_sym _ _ (peel t))).
  - exact (False_rect _ (peel s)).
  - exact (False_rect _ (peel s)).
  - destruct (decompose s) as [u U], (decompose t) as [v V].
    rewrite (H Fin.F1) in U.
    eapply TE_trans; [exact U|]. eapply TE_trans; [|apply TE_sym; exact V].
    apply TE_comp_cong; [apply TE_refl|].
    apply term_lift, IH. intro i. specialize (H (Fin.FS i)).
    rewrite (sound U), (sound V (Fin.FS i)), !act_comp, !act_lift in H.
    exact (FS_injective _ _ (cancel _ _ _ H)).
Qed.

(** Converse: choose the image of the head, undo its insertion, and
    recurse on the remaining injection. Only the inverse of the known
    insertion is used; no search or choice of preimages is needed.
    The head-fixing tail argument follows [RoutePermutation.tail_correct]
    in [Construction/PROP/Frobenius/Relabel.v], without importing the
    presented Frobenius PROP. *)
Local Definition injective {n} (f : Fin.t n -> Fin.t n) := forall i j, f i = f j -> i = j.
Local Definition tail {n} (f : Fin.t (S n) -> Fin.t (S n)) (i : Fin.t n) :=
  Fin.caseS' (f (Fin.FS i)) (fun _ => Fin.t n) i (fun j => j).
Local Lemma tail_correct {n} (f : Fin.t (S n) -> Fin.t (S n))
    (H : injective f) (K : f Fin.F1 = Fin.F1) i :
  Fin.FS (tail f i) = f (Fin.FS i).
Proof.
  assert (N : f (Fin.FS i) <> Fin.F1).
  { intro E. rewrite <- K in E. specialize (H _ _ E); discriminate. }
  unfold tail. revert N. pattern (f (Fin.FS i)); apply (Fin.caseS' (f (Fin.FS i))).
  - intro E; contradiction.
  - intros j _; reflexivity.
Qed.
Local Definition realize n (f : Fin.t n -> Fin.t n) (H : injective f) :
  { t : T n n & forall i, act t i = f i }.
Proof.
  induction n as [|n IH].
  - exists (T_id 0). intro i; pattern i; apply (Fin.case0 _ i).
  - set (s := insert (f Fin.F1)).
    set (g := fun i => from (empty_eval s) (f i)).
    assert (E : forall i, act s (g i) = f i) by (intro i; exact (iso_to_from (empty_eval s) (f i))).
    assert (K : g Fin.F1 = Fin.F1).
    { apply (cancel s). rewrite E. symmetry; apply act_insert. }
    assert (J : injective g).
    { intros i j e. apply H. rewrite <- !E. now rewrite e. }
    pose proof (tail_correct g J K) as L.
    assert (I : injective (tail g)).
    { intros i j e. apply FS_injective, J. rewrite <- !L. now rewrite e. }
    destruct (IH (tail g) I) as [u U].
    exists (s ⊙t lift u). intro i; pattern i; apply (Fin.caseS' i).
    + exact (act_insert (f Fin.F1)).
    + intro k. rewrite act_comp, act_lift, U, L. apply E.
Defined.

Definition quote {n} (p : Perm n) : T n n :=
  `1 (realize n (to p) (fun i j e => eq_trans (eq_sym (iso_from_to p i))
    (eq_trans (f_equal (from p) e) (iso_from_to p j)))).
Lemma quote_correct {n} (p : Perm n) : empty_eval (quote p) ≈[Bij] p.
Proof.
  apply to_equiv_implies_iso_equiv. unfold quote.
  destruct (realize _ _ _) as [t E]. exact E.
Qed.
End PermutationNormalForm.
Import PermutationNormalForm.

(** Decide the arities directly so quotation computes on closed
    permutations. The counting theorem is needed only in the impossible
    branch; transport along its opaque proof would block reduction. *)
Definition empty_quote {m n : nat} (p : m ~{Bij}~> n) : T m n.
Proof.
  destruct (Nat.eq_dec m n) as [E|N].
  - subst n. exact (quote p).
  - exact (False_rect _ (Bij_empty N p)).
Defined.
Lemma empty_eval_quote {m n : nat} (p : m ~{Bij}~> n) : empty_eval (empty_quote p) ≈[Bij] p.
Proof.
  unfold empty_quote. destruct (Nat.eq_dec m n) as [E|N].
  - destruct E. apply quote_correct.
  - exact (False_rect _ (Bij_empty N p)).
Qed.
Lemma empty_quote_eval {m n} (t : T m n) : empty_quote (empty_eval t) ≃ t.
Proof. apply complete. exact (fst (empty_eval_quote (empty_eval t))). Qed.

Lemma empty_eval_injective {m n} (s t : T m n) : empty_eval s ≈[Bij] empty_eval t -> s ≃ t.
Proof. intro H. apply complete. exact (fst H). Qed.

Definition Bij_to_Empty_Functor : Bij ⟶ FreeCat Empty_Sig.
Proof.
  refine (@Build_Functor Bij (FreeCat Empty_Sig) (fun n => n) (@empty_quote) _ _ _).
  - intros m n f g H. apply complete; intro i.
    unfold act. rewrite (fst (empty_eval_quote f) i), (fst (empty_eval_quote g) i).
    exact (fst H i).
  - intro m. apply complete. exact (fst (empty_eval_quote (@id Bij m))).
  - intros m n p g f. apply complete; intro i. rewrite act_comp.
    unfold act. rewrite (fst (empty_eval_quote f) i), (fst (empty_eval_quote g) (to f i)).
    exact (fst (empty_eval_quote (g ∘[Bij] f)) i).
Defined.

Definition Bij_to_Empty : PROPFunctor Bij_PROP (FreePROP Empty_Sig).
Proof.
  refine (@Build_PROPFunctor Bij_PROP (FreePROP Empty_Sig) Bij_to_Empty_Functor
    (fun _ => eq_refl) _).
  intros a b c d f g.
  change ((empty_quote (f ⨂[Bij_Monoidal] g) ⊙t T_id (a+c)) ≃
    (T_id (b+d) ⊙t (empty_quote f ⊕t empty_quote g))).
  eapply TE_trans; [apply TE_id_right|]. eapply TE_trans; [|apply TE_sym, TE_id_left].
  apply empty_eval_injective.
  etransitivity; [apply empty_eval_quote|]. symmetry.
  exact (@bimap_respects Bij Bij Bij (@tensor Bij Bij_Monoidal) a b c d
    _ _ (empty_eval_quote f) _ _ (empty_eval_quote g)).
Defined.

Definition Empty_NamedPROP := Build_NamedPROP (FreePROP Empty_Sig) (StrictPROP_of_FreePROP Empty_Sig).
Definition Bij_NamedPROP := Build_NamedPROP Bij_PROP Bij_StrictPROP.

(** These inverse equations are in [StrictCat] on the underlying functors,
    not merely natural isomorphisms. *)
Theorem FreePROP_Empty_iso_Bij : @Isomorphism PROPCat Empty_NamedPROP Bij_NamedPROP.
Proof.
  refine (@Build_Isomorphism PROPCat Empty_NamedPROP Bij_NamedPROP Empty_to_Bij Bij_to_Empty _ _).
  - exists (fun _ => eq_refl). intros m n f. exact (empty_eval_quote f).
  - exists (fun _ => eq_refl). intros m n t. exact (empty_quote_eval t).
Defined.
