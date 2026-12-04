Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Mon.Free.
Require Import Category.Instance.CMon.
Require Import Category.Instance.CMon.Free.
Require Import Category.Instance.CMon.Grothendieck.
Require Import Category.Instance.Ab.
Require Import Category.Instance.Ab.Free.

(** Doubling in a free abelian group is injective even without a decider
    for equality of generators. The group completion of bags separates the
    formal sums. Cancelling two equal bags needs only a matching occurrence,
    not an enumeration or an ordering of the basis. *)
Section Bags.
Universes o.
Context {X : SetoidObject@{o o}}.
Local Abbreviation cons := Datatypes.cons.
Local Abbreviation nil := Datatypes.nil.

(* [pick x l m] removes one occurrence equivalent to x from l. *)
Inductive pick (x : X) : list X -> list X -> Prop :=
  | pick_here y l : x ≈ y -> pick (cons y l) l
  | pick_later y l m : pick l m -> pick (cons y l) (cons y m).

Local Lemma pick_front x l m : pick x l m -> perm_eq l (cons x m).
Proof.
  intro H; induction H as [y l E|y l m H IH].
  - apply pe_skip; [symmetry; exact E | apply perm_eq_refl].
  - eapply pe_transitive; [apply pe_skip; [reflexivity | exact IH] | apply pe_swap].
Qed.

(* Transport a distinguished occurrence along each permutation generator.
    In the transitive case transport the same occurrence twice. *)
Local Lemma pick_permute x l m (E : @perm_eq X l m) :
  forall l', pick x l l' ->
    ex (fun m' => and (pick x m m') (perm_eq l' m')).
Proof.
  induction E as [|a b l m E P IH|a b l|l m n P IH Q J]; intros t T.
  - inversion T.
  - inversion T; subst.
    + exists m; split; [apply pick_here; etransitivity; eassumption | exact P].
    + match goal with H : pick x l _ |- _ => destruct (IH _ H) as [u [U V]] end.
      exists (cons b u); split; [now apply pick_later | now apply pe_skip].
  - inversion T; subst.
    + exists (cons b l); split; [apply pick_later; now apply pick_here | apply perm_eq_refl].
    + match goal with H : pick x (cons b l) _ |- _ => inversion H; subst end.
      * eexists; split; [now apply pick_here | apply perm_eq_refl].
      * eexists; split; [do 2 apply pick_later; eassumption | apply pe_swap].
  - destruct (IH _ T) as [u [U V]], (J _ U) as [v [R S]].
    exists v; split; [exact R | exact (pe_transitive _ _ _ V S)].
Qed.

Local Lemma cancel_head x (l m : list X) :
  perm_eq (cons x l) (cons x m) -> perm_eq l m.
Proof.
  intro E; destruct (pick_permute x _ _ E l (pick_here x x l (reflexivity x)))
    as [u [P Q]].
  eapply pe_transitive; [exact Q |].
  inversion P; subst; [apply perm_eq_refl | apply perm_eq_sym; now apply pick_front].
Qed.

Local Lemma cancel_bag (l m k : list X) :
  perm_eq (wapp l k) (wapp m k) -> perm_eq l m.
Proof.
  intro E; assert (H : perm_eq (wapp k l) (wapp k m)).
  { eapply pe_transitive; [apply perm_eq_app_comm |].
    eapply pe_transitive; [exact E | apply perm_eq_app_comm]. }
  clear E; induction k as [|x k IH]; [exact H | apply IH; exact (cancel_head x _ _ H)].
Qed.

Local Fixpoint twice (l : list X) : list X :=
  match l with
  | nil => nil
  | cons x l' => cons x (cons x (twice l'))
  end.

Local Lemma twice_append (l : list X) : perm_eq (twice l) (wapp l l).
Proof.
  induction l as [|x l IH]; [apply pe_nil |].
  simpl; apply pe_skip; [reflexivity |].
  eapply pe_transitive; [apply pe_skip; [reflexivity | exact IH] | apply perm_eq_middle].
Qed.

Local Lemma pick_twice x (m t : list X) : pick x (twice m) t ->
  ex (fun u => pick x m u).
Proof.
  revert t; induction m as [|a m IH]; simpl; intros t T; inversion T; subst.
  - eexists; now apply pick_here.
  - match goal with H : pick x (cons a (twice m)) _ |- _ => inversion H; subst end.
    + eexists; now apply pick_here.
    + match goal with H : pick x (twice m) _ |- _ => destruct (IH _ H) as [u U] end.
      exists (cons a u); apply pick_later; exact U.
Qed.

Local Lemma twice_respects (l m : list X) : perm_eq l m -> perm_eq (twice l) (twice m).
Proof.
  intro E; eapply pe_transitive; [apply twice_append |].
  eapply pe_transitive; [exact (perm_eq_app_l _ _ l E) |].
  eapply pe_transitive; [exact (perm_eq_app_r m _ _ E) | apply perm_eq_sym, twice_append].
Qed.


Local Lemma twice_cancel (l m : list X) : perm_eq (twice l) (twice m) -> perm_eq l m.
Proof.
  revert m; induction l as [|x l IH]; intros m E.
  - destruct m as [|y m]; [apply pe_nil |].
    destruct (pick_permute y _ _ (perm_eq_sym _ _ E) _
      (pick_here y y _ (reflexivity y))) as [u [U _]].
    inversion U.
  - destruct (pick_permute x _ _ E _ (pick_here x x _ (reflexivity x))) as [t [T _]].
    destruct (pick_twice x m t T) as [u U].
    pose proof (pick_front _ _ _ U) as F.
    pose proof (pe_transitive _ _ _ E (twice_respects _ _ F)) as D.
    eapply pe_transitive; [ | apply perm_eq_sym; exact F ].
    apply pe_skip; [reflexivity | apply IH; exact (cancel_head x _ _ (cancel_head x _ _ D))].
Qed.

Local Lemma twice_sum (l m : list X) :
  perm_eq (twice (wapp l m)) (wapp (wapp l l) (wapp m m)).
Proof.
  assert (H : twice (wapp l m) = wapp (twice l) (twice m)).
  { induction l; simpl; congruence. }
  rewrite H; eapply pe_transitive; [apply perm_eq_app_l, twice_append | apply perm_eq_app_r, twice_append].
Qed.
End Bags.

Section FreeDouble.
Context (X : SetoidObject).
Local Abbreviation M := (FreeCMonObject X).
Local Abbreviation G := (GrothendieckObject M).

(* For differences a-b and c-d, cancel the slack bag in the completion's
   relation, then halve the doubled positive bags a+d and c+b. *)
Local Lemma completion_double_cancel (p q : GrothPair M) :
  groth_rel (groth_plus p p) (groth_plus q q) -> groth_rel p q.
Proof.
  destruct p as [a b], q as [c d]; intros [k H].
  exists Datatypes.nil.
  change (perm_eq (wapp (wapp a d) Datatypes.nil) (wapp (wapp c b) Datatypes.nil)).
  rewrite !wapp_nil_r; apply twice_cancel.
  eapply pe_transitive; [apply twice_sum |].
  eapply pe_transitive; [exact (cancel_bag _ _ k H) | apply perm_eq_sym, twice_sum].
Qed.

Local Definition bag_letter : X ~{Sets}~> cmon_setoid G.
Proof.
  refine {| morphism := fun x => groth_insert M (bag_insert X x) |}.
  intros x y E; apply (proper_morphism (cmon_map (groth_insert M))).
  exact (proper_morphism (bag_insert X) x y E).
Defined.

Local Definition encode : FreeAbObject X ~{Ab}~> G := @free_ab_extend X G bag_letter.
Local Definition decode : G ~{Ab}~> FreeAbObject X :=
  @groth_extend M (FreeAbObject X) (@cfold_hom X (ab_cmon (FreeAbObject X)) (free_ab_insert X)).

Local Lemma decode_encode (t : FATerm X) : decode (encode t) ≈ t.
Proof.
  transitivity (@fa_eval X (FreeAbObject X) (free_ab_insert X) t).
  - apply (@free_ab_extend_unique X (FreeAbObject X) (free_ab_insert X) (decode ∘[Ab] encode)).
    intro x; etransitivity; [apply groth_extend_insert |].
    exact (cmon_plus_zero_r (FreeAbObject X) (fa_gen x)).
  - symmetry; exact (@free_ab_extend_unique X (FreeAbObject X) (free_ab_insert X)
        (@id Ab (FreeAbObject X)) (fun x => fa_refl (fa_gen x)) t).
Qed.

Theorem free_ab_double_cancel (s t : FATerm X) :
  fa_eq (fa_plus s s) (fa_plus t t) -> fa_eq s t.
Proof.
  intro H.
  assert (D : cmon_plus G (encode s) (encode s) ≈ cmon_plus G (encode t) (encode t)).
  { etransitivity; [symmetry; exact (cmon_map_plus encode s s) |].
    etransitivity; [exact (proper_morphism (cmon_map encode) _ _ H) | exact (cmon_map_plus encode t t)]. }
  exact (transitivity (symmetry (decode_encode s))
    (transitivity (proper_morphism (cmon_map decode) _ _ (completion_double_cancel _ _ D)) (decode_encode t))).
Qed.
End FreeDouble.
