Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Functor.Bifunctor.
Require Import Category.Structure.Monoidal.
Require Import Category.Structure.Monoidal.Braided.
Require Import Category.Structure.Monoidal.Symmetric.
Require Import Category.Theory.Algebra.Monoid.
Require Import Category.Theory.Algebra.Comonoid.
Require Import Category.Theory.Algebra.Frobenius.
Require Import Category.Theory.Algebra.CommutativeFrobenius.
Require Import Category.Theory.Algebra.SpecialCommutativeFrobenius.
Require Import Category.Structure.Monoidal.Hypergraph.
Require Import Category.Structure.Monoidal.Hypergraph.Spider.

Generalizable All Variables.

(** * Connected spider fusion

    The middle arity in [spider_compose_canonical] is positive: the two
    spiders share at least one wire.  At arity zero, composition puts
    disconnected diagrams side by side and the claimed fusion need not hold;
    [Test/ProbeSpider868.v] exhibits this in finite-set cospans. *)

(** The zero-inclusive fold and unfold expose unit/counit uniformly.
    Splitting a tensor power along [tpower_add_iso] requires only the
    monoid and comonoid laws, not specialness or a hypergraph supply.
    The existing [tpower_add_iso] itself is parameterized by symmetry. *)
Section TensorSplitting.
Context {C : Category} `{Sym : @SymmetricMonoidal C} {X : C}
        (F : @Frobenius C _ X).
Definition spider_fold (n : nat) : tpower X n ~> X :=
 match n with O => frob_eta F | S k => @fold_mu_of C _ X F k end.
Definition spider_unfold (n : nat) : X ~> tpower X n :=
 match n with O => frob_epsilon F | S k => @unfold_delta_of C _ X F k end.
Lemma spider_fold_step n : spider_fold (S n) ≈ frob_mu F ∘ bimap id[X] (spider_fold n).
Proof.
  destruct n; simpl.
  - unfold frob_mu, frob_eta. symmetry. apply mu_unit_right.
  - reflexivity.
Qed.
Lemma spider_unfold_step n : spider_unfold (S n) ≈ bimap id[X] (spider_unfold n) ∘ frob_delta F.
Proof.
  destruct n; simpl.
  - unfold frob_delta, frob_epsilon. symmetry. apply delta_counit_right.
  - reflexivity.
Qed.
Lemma spider_fold_add a b :
  spider_fold (a+b)%nat ∘ to (tpower_add_iso X a b)
  ≈ frob_mu F ∘ bimap (spider_fold a) (spider_fold b).
Proof.
  induction a as [|a IH].
  - cbn [Nat.add tpower_add_iso].
    change (spider_fold b ∘ to (@unit_left C _ (tpower X b))
      ≈ frob_mu F ∘ bimap (frob_eta F) (spider_fold b)).
    rewrite to_unit_left_natural.
    assert (U : frob_mu F ∘ bimap (frob_eta F) id[X] ≈ to (@unit_left C _ X)).
    { unfold frob_mu, frob_eta. apply mu_unit_left. }
    rewrite <- U.
    rewrite <- comp_assoc.
    rewrite <- bimap_comp.
    rewrite id_left, id_right.
    reflexivity.
  - cbn [Nat.add].
    setoid_rewrite (spider_fold_step (a+b)).
    setoid_rewrite (spider_fold_step a).
    change (frob_mu F ∘ bimap id[X] (spider_fold (a+b)) ∘
       (bimap id[X] (to (tpower_add_iso X a b)) ∘ to (@tensor_assoc C _ X (tpower X a) (tpower X b)))
       ≈ frob_mu F ∘ bimap (frob_mu F ∘ bimap id[X] (spider_fold a)) (spider_fold b)).
    rewrite <- !comp_assoc.
    setoid_rewrite (comp_assoc (bimap id[X] (spider_fold (a+b)))).
    rewrite <- bimap_comp.
    rewrite id_left.
    rewrite IH.
    rewrite bimap_comp_id_left.
    rewrite <- !comp_assoc.
    rewrite to_tensor_assoc_natural.
    assert (A : frob_mu F ∘ bimap (frob_mu F) id[X]
      ≈ frob_mu F ∘ bimap id[X] (frob_mu F) ∘ to (@tensor_assoc C _ X X X)).
    { unfold frob_mu. apply mu_assoc. }
    assert (R : bimap[(⨂)] (frob_mu F ∘ bimap[(⨂)] id[X] (spider_fold a)) (spider_fold b)
      ≈ bimap[(⨂)] (frob_mu F) id[X] ∘ bimap[(⨂)] (bimap[(⨂)] id[X] (spider_fold a)) (spider_fold b)).
    { symmetry. rewrite <- bimap_comp. rewrite id_left. reflexivity. }
    rewrite R.
    rewrite !comp_assoc.
    rewrite <- A.
    reflexivity.
Qed.
Lemma spider_unfold_add a b :
  from (tpower_add_iso X a b) ∘ spider_unfold (a+b)%nat
  ≈ bimap (spider_unfold a) (spider_unfold b) ∘ frob_delta F.
Proof.
  induction a as [|a IH].
  - cbn [Nat.add tpower_add_iso].
    change (from (@unit_left C _ (tpower X b)) ∘ spider_unfold b
      ≈ bimap (frob_epsilon F) (spider_unfold b) ∘ frob_delta F).
    rewrite <- from_unit_left_natural.
    assert (U : bimap (frob_epsilon F) id[X] ∘ frob_delta F ≈ from (@unit_left C _ X)).
    { unfold frob_delta, frob_epsilon. apply delta_counit_left. }
    rewrite <- U.
    rewrite !comp_assoc.
    rewrite <- bimap_comp.
    rewrite id_left, id_right.
    reflexivity.
  - cbn [Nat.add].
    setoid_rewrite (spider_unfold_step (a+b)).
    setoid_rewrite (spider_unfold_step a).
    change ((from (@tensor_assoc C _ X (tpower X a) (tpower X b)) ∘ bimap id[X] (from (tpower_add_iso X a b)))
      ∘ (bimap id[X] (spider_unfold (a+b)) ∘ frob_delta F)
      ≈ bimap (bimap id[X] (spider_unfold a) ∘ frob_delta F) (spider_unfold b) ∘ frob_delta F).
    rewrite <- !comp_assoc.
    setoid_rewrite (comp_assoc (bimap id[X] (from (tpower_add_iso X a b)))).
    rewrite <- bimap_comp.
    rewrite id_left.
    rewrite IH.
    rewrite bimap_comp_id_left.
    rewrite !comp_assoc.
    rewrite <- from_tensor_assoc_natural.
    assert (D : bimap (frob_delta F) id[X] ∘ frob_delta F
      ≈ from (@tensor_assoc C _ X X X) ∘ bimap id[X] (frob_delta F) ∘ frob_delta F).
    { unfold frob_delta. apply delta_coassoc. }
    assert (R : bimap[(⨂)] (bimap[(⨂)] id[X] (spider_unfold a) ∘ frob_delta F) (spider_unfold b)
      ≈ bimap[(⨂)] (bimap[(⨂)] id[X] (spider_unfold a)) (spider_unfold b) ∘ bimap[(⨂)] (frob_delta F) id[X]).
    { symmetry. rewrite <- bimap_comp. rewrite id_right. reflexivity. }
    rewrite R.
    rewrite <- !comp_assoc.
    setoid_rewrite (comp_assoc (from (@tensor_assoc C _ X X X))).
    rewrite <- D.
    reflexivity.
Qed.
Lemma canonical_spider_as_fold_unfold (m n : nat) :
  @canonical_spider_of C _ X F m n ≈ spider_unfold n ∘ spider_fold m.
Proof. destruct m, n; reflexivity. Qed.
End TensorSplitting.

Section SingleObjectFusion.
Context {C : Category} `{Sym : @SymmetricMonoidal C} {X : C}
        (F : @SpecialCommutativeFrobenius C Sym X).

(** Specialness at every positive arity, with only one SCFA supplied. *)
Lemma fold_mu_of_unfold_delta_of_id (k : nat) :
  @fold_mu_of C _ X F k ∘ @unfold_delta_of C _ X F k ≈ id[X].
Proof.
  induction k as [|k IH]; simpl.
  - apply iso_to_from.
  - rewrite <- comp_assoc.
    setoid_rewrite (comp_assoc (bimap id[X] (@fold_mu_of C _ X F k))).
    rewrite <- bimap_comp.
    rewrite id_left.
    rewrite IH.
    rewrite bimap_id_id.
    rewrite id_left.
    change (frob_mu F ∘ frob_delta F ≈ id[X]).
    apply (mu_delta_id (SpecialCommutativeFrobenius := F)).
Qed.

Lemma spider_compose_canonical_of (m k n : nat) :
  @canonical_spider_of C _ X F (S k) n ∘ @canonical_spider_of C _ X F m (S k)
  ≈ @canonical_spider_of C _ X F m n.
Proof.
  destruct m as [|m], n as [|n]; cbn [canonical_spider_of];
    rewrite <- !comp_assoc;
    setoid_rewrite (comp_assoc (@fold_mu_of C _ X F k));
    setoid_rewrite (fold_mu_of_unfold_delta_of_id k);
    rewrite id_left; reflexivity.
Qed.
End SingleObjectFusion.

Section ConnectedFusion.
Context {C : Category} `{Sym : @SymmetricMonoidal C} `{H : @Hypergraph C Sym}.
Lemma spider_compose_canonical (X : C) (m k n : nat) :
  canonical_spider X (S k) n ∘ canonical_spider X m (S k)
  ≈ canonical_spider X m n.
Proof. exact (@spider_compose_canonical_of C Sym X (scfa X) m k n). Qed.
End ConnectedFusion.

(** Fuse two spiders along [S k] consecutive wires, preserving [b]
    outputs of the first and [d] additional inputs of the second.  The
    join isomorphisms and associator expose the shared wires explicitly;
    no claim is made when the shared arity is zero. *)
Section PartialFusion.
Context {C : Category} `{Sym : @SymmetricMonoidal C} {X : C} (F : @SpecialCommutativeFrobenius C Sym X).
Let J := tpower_add_iso X.
Let spider := @canonical_spider_of C _ X F.
Lemma spider_tensor_factor a b d e :
 from (J b e) ∘ spider (a+d)%nat (b+e)%nat ∘ to (J a d)
 ≈ bimap (spider_unfold F b) (spider_unfold F e) ∘ frob_delta F ∘ frob_mu F ∘ bimap (spider_fold F a) (spider_fold F d).
Proof.
  unfold spider, J.
  rewrite canonical_spider_as_fold_unfold.
  rewrite <- !comp_assoc.
  setoid_rewrite (comp_assoc (from (tpower_add_iso X b e))).
  rewrite spider_unfold_add.
  rewrite <- !comp_assoc.
  rewrite spider_fold_add.
  reflexivity.
Qed.
Lemma spider_par_canonical_of a b k d e :
 bimap id[tpower X b] (spider (S k+d)%nat e)
 ∘ bimap id[tpower X b] (to (J (S k) d))
 ∘ to (@tensor_assoc C _ (tpower X b) (tpower X (S k)) (tpower X d))
 ∘ bimap (from (J b (S k))) id[tpower X d]
 ∘ bimap (spider a (b+S k)%nat) id[tpower X d]
 ≈ from (J b e) ∘ spider (a+d)%nat (b+e)%nat ∘ to (J a d).
Proof.
  rewrite spider_tensor_factor.
  unfold spider, J.
  rewrite canonical_spider_as_fold_unfold.
  rewrite canonical_spider_as_fold_unfold.
  rewrite bimap_comp_id_left.
  rewrite bimap_comp_id_right.
  rewrite <- !comp_assoc.
  setoid_rewrite (comp_assoc (bimap id[tpower X b] (spider_fold F (S k+d)))).
  setoid_rewrite <- bimap_comp_id_left.
  setoid_rewrite spider_fold_add.
  setoid_rewrite (comp_assoc (bimap (from (tpower_add_iso X b (S k))) id[tpower X d])).
  setoid_rewrite <- bimap_comp_id_right.
  setoid_rewrite spider_unfold_add.
  rewrite bimap_comp_id_left.
  rewrite bimap_comp_id_right.
  rewrite <- !comp_assoc.
  setoid_rewrite (comp_assoc (to (@tensor_assoc C _ (tpower X b) (tpower X (S k)) (tpower X d)))).
  rewrite <- to_tensor_assoc_natural.
  rewrite <- !comp_assoc.
  setoid_rewrite (comp_assoc (bimap id[tpower X b] (bimap (spider_fold F (S k)) (spider_fold F d)))).
  rewrite <- bimap_comp.
  rewrite id_left.
  rewrite <- bimap_comp.
  rewrite id_right.
  rewrite (fold_mu_of_unfold_delta_of_id F k).
  assert (T : bimap[(⨂)] id[tpower X b] (spider_unfold F e)
       ∘ bimap[(⨂)] id[tpower X b] (frob_mu F)
       ∘ bimap[(⨂)] (spider_unfold F b) (bimap[(⨂)] id[X] (spider_fold F d))
    ≈ bimap[(⨂)] (spider_unfold F b) (spider_unfold F e)
       ∘ bimap[(⨂)] id[X] (frob_mu F)
       ∘ bimap[(⨂)] id[X] (bimap[(⨂)] id[X] (spider_fold F d))).
  { rewrite <- !comp_assoc.
    rewrite <- !bimap_comp.
    rewrite !id_left, !id_right.
    reflexivity. }
  rewrite !comp_assoc.
  rewrite T.
  rewrite <- !comp_assoc.
  setoid_rewrite (comp_assoc (bimap id[X] (bimap id[X] (spider_fold F d)))).
  rewrite to_tensor_assoc_natural.
  rewrite bimap_id_id.
  assert (U : bimap[(⨂)] id[(X ⨂ X)%object] (spider_fold F d)
       ∘ bimap[(⨂)] (frob_delta F) id[tpower X d]
       ∘ bimap[(⨂)] (spider_fold F a) id[tpower X d]
    ≈ bimap[(⨂)] (frob_delta F) id[X]
       ∘ bimap[(⨂)] (spider_fold F a) (spider_fold F d)).
  { rewrite <- !comp_assoc.
    rewrite <- !bimap_comp.
    rewrite !id_left, !id_right.
    reflexivity. }
  rewrite <- !comp_assoc.
  setoid_rewrite (comp_assoc (bimap id[(X ⨂ X)%object] (spider_fold F d))).
  rewrite U.
  assert (Fr : bimap[(⨂)] id[X] (frob_mu F) ∘ to (@tensor_assoc C _ X X X)
                 ∘ bimap[(⨂)] (frob_delta F) id[X] ≈ frob_delta F ∘ frob_mu F).
  { unfold frob_mu, frob_delta. apply (frob_law_right (Frobenius := F)). }
  setoid_rewrite (comp_assoc (bimap id[X] (frob_mu F))).
  setoid_rewrite (comp_assoc (bimap id[X] (frob_mu F) ∘ to (@tensor_assoc C _ X X X))).
  rewrite Fr.
  rewrite <- comp_assoc.
  reflexivity.
Qed.
End PartialFusion.

Section HypergraphPartialFusion.
Context {C : Category} `{Sym : @SymmetricMonoidal C} `{H : @Hypergraph C Sym}.
Context (X : C).
Let J := tpower_add_iso X.
Lemma spider_par_canonical (a b k d e : nat) :
  bimap id[tpower X b] (canonical_spider X (S k+d)%nat e)
  ∘ bimap id[tpower X b] (to (J (S k) d))
  ∘ to (@tensor_assoc C _ (tpower X b) (tpower X (S k)) (tpower X d))
  ∘ bimap (from (J b (S k))) id[tpower X d]
  ∘ bimap (canonical_spider X a (b+S k)%nat) id[tpower X d]
  ≈ from (J b e) ∘ canonical_spider X (a+d)%nat (b+e)%nat ∘ to (J a d).
Proof. exact (@spider_par_canonical_of C Sym X (scfa X) a b k d e). Qed.
End HypergraphPartialFusion.

(** Wire permutations generated by adjacent swaps and prefixing.  The
    fold and unfold of one SCFA absorb them, including permutations on
    zero wires. *)
Inductive SpiderWirePerm : nat -> Type :=
 | SWP_id n : SpiderWirePerm n
 | SWP_swap n : SpiderWirePerm (S (S n))
 | SWP_shift {n} : SpiderWirePerm n -> SpiderWirePerm (S n)
 | SWP_seq {n} : SpiderWirePerm n -> SpiderWirePerm n -> SpiderWirePerm n.
Arguments SWP_shift {n} _.
Arguments SWP_seq {n} _ _.
Fixpoint spider_perm_inverse {n} (p : SpiderWirePerm n) : SpiderWirePerm n :=
 match p with
 | SWP_id n => SWP_id n
 | SWP_swap n => SWP_swap n
 | SWP_shift p => SWP_shift (spider_perm_inverse p)
 | SWP_seq p q => SWP_seq (spider_perm_inverse q) (spider_perm_inverse p)
 end.
Lemma spider_perm_inverse_involutive {n} (p : SpiderWirePerm n) : spider_perm_inverse (spider_perm_inverse p) = p.
Proof. induction p; simpl; now rewrite ?IHp, ?IHp1, ?IHp2. Qed.
Section WirePermutations.
Context {C : Category} `{Sym : @SymmetricMonoidal C} {X : C} (F : @SpecialCommutativeFrobenius C Sym X).
Fixpoint denote_spider_perm {n} (p : SpiderWirePerm n) : tpower X n ~> tpower X n :=
 match p in SpiderWirePerm n return tpower X n ~> tpower X n with
 | SWP_id n => id[tpower X n]
 | SWP_swap n => to (@tensor_assoc C _ X X (tpower X n)) ∘ bimap (@braid C _ X X) id[tpower X n] ∘ from (@tensor_assoc C _ X X (tpower X n))
 | SWP_shift p => bimap id[X] (denote_spider_perm p)
 | SWP_seq p q => denote_spider_perm q ∘ denote_spider_perm p
 end.
Lemma spider_perm_inverse_left n (p : SpiderWirePerm n) : denote_spider_perm (spider_perm_inverse p) ∘ denote_spider_perm p ≈ id[tpower X n].
Proof.
 induction p as [n | n | n p IH | n p IH q IHq].
 - simpl; apply id_left.
 - cbn [spider_perm_inverse denote_spider_perm].
   rewrite <- !comp_assoc.
   setoid_rewrite (comp_assoc (from (@tensor_assoc C _ X X (tpower X n)))).
   rewrite iso_from_to.
   rewrite id_left.
   setoid_rewrite (comp_assoc (bimap (@braid C _ X X) id[tpower X n])).
   rewrite <- bimap_comp.
   rewrite id_left.
   rewrite braid_invol.
   rewrite bimap_id_id.
   rewrite id_left.
   apply iso_to_from.
 - cbn [spider_perm_inverse denote_spider_perm].
   transitivity (bimap[(⨂)] id[X] (denote_spider_perm (spider_perm_inverse p) ∘ denote_spider_perm p)).
   + symmetry. apply bimap_comp_id_left.
   + rewrite IH. apply bimap_id_id.
 - cbn [spider_perm_inverse denote_spider_perm].
   rewrite <- !comp_assoc.
   setoid_rewrite (comp_assoc (denote_spider_perm (spider_perm_inverse q))).
   rewrite IHq.
   rewrite id_left.
   apply IH.
Qed.
Lemma spider_perm_inverse_right n (p : SpiderWirePerm n) : denote_spider_perm p ∘ denote_spider_perm (spider_perm_inverse p) ≈ id[tpower X n].
Proof. pose proof (spider_perm_inverse_left n (spider_perm_inverse p)) as H; now rewrite spider_perm_inverse_involutive in H. Qed.
Lemma spider_fold_two_pre n :
  spider_fold F (S (S n)) ∘ to (@tensor_assoc C _ X X (tpower X n))
  ≈ frob_mu F ∘ bimap (frob_mu F) (spider_fold F n).
Proof.
  setoid_rewrite (spider_fold_step F (S n)).
  setoid_rewrite (spider_fold_step F n).
  rewrite bimap_comp_id_left.
  rewrite <- !comp_assoc.
  rewrite to_tensor_assoc_natural.
  rewrite bimap_id_id.
  assert (A : frob_mu F ∘ bimap (frob_mu F) id[X]
    ≈ frob_mu F ∘ bimap id[X] (frob_mu F) ∘ to (@tensor_assoc C _ X X X)).
  { unfold frob_mu. apply mu_assoc. }
  rewrite !comp_assoc.
  rewrite <- A.
  rewrite <- comp_assoc.
  rewrite bimap_id_right_left.
  reflexivity.
Qed.
Lemma spider_unfold_two_post n :
  from (@tensor_assoc C _ X X (tpower X n)) ∘ spider_unfold F (S (S n))
  ≈ bimap (frob_delta F) (spider_unfold F n) ∘ frob_delta F.
Proof.
  setoid_rewrite (spider_unfold_step F (S n)).
  setoid_rewrite (spider_unfold_step F n).
  rewrite bimap_comp_id_left.
  rewrite !comp_assoc.
  rewrite <- from_tensor_assoc_natural.
  rewrite bimap_id_id.
  assert (D : bimap (frob_delta F) id[X] ∘ frob_delta F
    ≈ from (@tensor_assoc C _ X X X) ∘ bimap id[X] (frob_delta F) ∘ frob_delta F).
  { unfold frob_delta. apply delta_coassoc. }
  rewrite <- !comp_assoc.
  setoid_rewrite (comp_assoc (from (@tensor_assoc C _ X X X))).
  rewrite <- D.
  rewrite comp_assoc.
  rewrite bimap_id_left_right.
  reflexivity.
Qed.
Lemma spider_fold_perm n (p : SpiderWirePerm n) : spider_fold F n ∘ denote_spider_perm p ≈ spider_fold F n.
Proof.
 induction p as [n | n | n p IH | n p IH q IHq].
 - simpl; apply id_right.
 - cbn [denote_spider_perm].
   assert (Hfold : spider_fold F (S (S n))
     ≈ (frob_mu F ∘ bimap (frob_mu F) (spider_fold F n)) ∘ from (@tensor_assoc C _ X X (tpower X n))).
   { transitivity ((spider_fold F (S (S n)) ∘ to (@tensor_assoc C _ X X (tpower X n))) ∘ from (@tensor_assoc C _ X X (tpower X n))).
     - symmetry. rewrite <- comp_assoc. rewrite iso_to_from. apply id_right.
     - rewrite spider_fold_two_pre. reflexivity. }
   setoid_rewrite Hfold.
   rewrite <- !comp_assoc.
   setoid_rewrite (comp_assoc (from (@tensor_assoc C _ X X (tpower X n)))).
   rewrite iso_from_to.
   rewrite id_left.
   setoid_rewrite (comp_assoc (bimap (frob_mu F) (spider_fold F n))).
   rewrite <- bimap_comp.
   rewrite id_right.
   assert (CM : frob_mu F ∘ braid ≈ frob_mu F).
   { unfold frob_mu. apply (mu_commutative (CommutativeFrobenius := F)). }
   rewrite CM. reflexivity.
 - cbn [denote_spider_perm].
   setoid_rewrite (spider_fold_step F n).
   rewrite <- comp_assoc.
   eapply (@compose_respects C _ _ _); [reflexivity |].
   transitivity (bimap[(⨂)] id[X] (spider_fold F n ∘ denote_spider_perm p)).
   + symmetry. apply bimap_comp_id_left.
   + apply bimap_respects; [reflexivity | exact IH].
 - cbn [denote_spider_perm].
   rewrite comp_assoc.
   rewrite IHq, IH.
   reflexivity.
Qed.
Lemma spider_unfold_perm n (p : SpiderWirePerm n) : denote_spider_perm p ∘ spider_unfold F n ≈ spider_unfold F n.
Proof.
 induction p as [n | n | n p IH | n p IH q IHq].
 - simpl; apply id_left.
 - cbn [denote_spider_perm].
   assert (Hunfold : spider_unfold F (S (S n))
     ≈ to (@tensor_assoc C _ X X (tpower X n)) ∘ (bimap (frob_delta F) (spider_unfold F n) ∘ frob_delta F)).
   { transitivity (to (@tensor_assoc C _ X X (tpower X n)) ∘ (from (@tensor_assoc C _ X X (tpower X n)) ∘ spider_unfold F (S (S n)))).
     - rewrite comp_assoc. rewrite iso_to_from. symmetry. apply id_left.
     - rewrite spider_unfold_two_post. reflexivity. }
   setoid_rewrite Hunfold.
   rewrite <- !comp_assoc.
   setoid_rewrite (comp_assoc (from (@tensor_assoc C _ X X (tpower X n)))).
   rewrite iso_from_to.
   rewrite id_left.
   setoid_rewrite (comp_assoc (bimap braid id[tpower X n])).
   rewrite <- bimap_comp.
   rewrite id_left.
   assert (CD : braid ∘ frob_delta F ≈ frob_delta F).
   { unfold frob_delta. apply (delta_cocommutative (CommutativeFrobenius := F)). }
   rewrite CD. reflexivity.
 - cbn [denote_spider_perm].
   setoid_rewrite (spider_unfold_step F n).
   rewrite !comp_assoc.
   eapply (@compose_respects C _ _ _); [|reflexivity].
   transitivity (bimap[(⨂)] id[X] (denote_spider_perm p ∘ spider_unfold F n)).
   + symmetry. apply bimap_comp_id_left.
   + apply bimap_respects; [reflexivity | exact IH].
 - cbn [denote_spider_perm].
   rewrite <- comp_assoc.
   rewrite IH, IHq.
   reflexivity.
Qed.
Lemma spider_perm_absorb m n (p : SpiderWirePerm m) (q : SpiderWirePerm n) :
 denote_spider_perm q ∘ @canonical_spider_of C _ X F m n ∘ denote_spider_perm p
 ≈ @canonical_spider_of C _ X F m n.
Proof.
  repeat rewrite canonical_spider_as_fold_unfold.
  rewrite <- !comp_assoc.
  rewrite spider_fold_perm.
  rewrite !comp_assoc.
  rewrite spider_unfold_perm.
  reflexivity.
Qed.
End WirePermutations.

(** Connected gluing expressions.  Each node is a spider.  Sequential
    and partial gluing join two connected expressions along at least one
    wire; boundary permutations do not join or split components.  The
    grammar therefore constructs connected diagrams.

    The intended decomposition of a finite connected string diagram is:
    remove a source spider from its directed acyclic wiring graph; each
    connected component of the remainder meets the source through a
    nonempty set of outgoing wires.  Recursively assemble those components
    and attach each to the source along its wires, using boundary
    permutations to put the shared wires consecutively.  A lone identity
    wire is represented by the 1-to-1 spider.  This is a mathematical
    rationale for the constructors, not a checked decomposition algorithm:
    no denotation-preserving translation of every graph-connected
    [SpiderExpr] into this grammar is proved here.  Accordingly
    [spider_normal_form] does not claim that unrestricted translation. *)
Inductive ConnectedSpiderExpr : nat -> nat -> Type :=
| CN_spider : forall m n, ConnectedSpiderExpr m n
| CN_perm : forall {m n}, SpiderWirePerm m -> ConnectedSpiderExpr m n -> SpiderWirePerm n -> ConnectedSpiderExpr m n
| CN_seq : forall {m k n}, ConnectedSpiderExpr m (S k) -> ConnectedSpiderExpr (S k) n -> ConnectedSpiderExpr m n
| CN_glue : forall {a b k d e}, ConnectedSpiderExpr a (b + S k)%nat -> ConnectedSpiderExpr (S k + d)%nat e -> ConnectedSpiderExpr (a+d)%nat (b+e)%nat.
Arguments CN_spider m n : assert.
Arguments CN_perm {m n} _ _ _.
Arguments CN_seq {m k n} _ _.
Arguments CN_glue {a b k d e} _ _.
Section ConnectedDenotation.
Context {C : Category} `{Sym : @SymmetricMonoidal C} {X : C} (F : @SpecialCommutativeFrobenius C Sym X).
Fixpoint denote_connected_net {m n} (net : ConnectedSpiderExpr m n) : tpower X m ~> tpower X n :=
 match net in ConnectedSpiderExpr m n return tpower X m ~> tpower X n with
 | CN_spider m n => @canonical_spider_of C _ X F m n
 | CN_perm p e q => denote_spider_perm q ∘ denote_connected_net e ∘ denote_spider_perm p
 | CN_seq e1 e2 => denote_connected_net e2 ∘ denote_connected_net e1
 | @CN_glue a b k d e e1 e2 =>
     to (tpower_add_iso X b e)
     ∘ bimap id[tpower X b] (denote_connected_net e2)
     ∘ bimap id[tpower X b] (to (tpower_add_iso X (S k) d))
     ∘ to (@tensor_assoc C _ (tpower X b) (tpower X (S k)) (tpower X d))
     ∘ bimap (from (tpower_add_iso X b (S k))) id[tpower X d]
     ∘ bimap (denote_connected_net e1) id[tpower X d]
     ∘ from (tpower_add_iso X a d)
 end.
Lemma spider_normal_form {m n} (net : ConnectedSpiderExpr m n) :
  denote_connected_net net ≈ @canonical_spider_of C _ X F m n.
Proof.
  induction net as [m n | m n p e IH q | m k n e1 IH1 e2 IH2 | a b k d e e1 IH1 e2 IH2].
  - reflexivity.
  - cbn [denote_connected_net]. rewrite IH. apply spider_perm_absorb.
  - simpl. rewrite IH1, IH2. apply spider_compose_canonical_of.
  - cbn [denote_connected_net]. rewrite IH1, IH2.
    rewrite <- !comp_assoc.
    setoid_rewrite (comp_assoc (bimap id[tpower X b] (@canonical_spider_of C _ X F (S k+d) e))).
    setoid_rewrite (comp_assoc (bimap id[tpower X b] (@canonical_spider_of C _ X F (S k+d) e) ∘ bimap id[tpower X b] (to (tpower_add_iso X (S k) d)))).
    setoid_rewrite (comp_assoc (bimap id[tpower X b] (@canonical_spider_of C _ X F (S k+d) e) ∘ bimap id[tpower X b] (to (tpower_add_iso X (S k) d)) ∘ to (@tensor_assoc C _ (tpower X b) (tpower X (S k)) (tpower X d)))).
    setoid_rewrite (comp_assoc (bimap id[tpower X b] (@canonical_spider_of C _ X F (S k+d) e) ∘ bimap id[tpower X b] (to (tpower_add_iso X (S k) d)) ∘ to (@tensor_assoc C _ (tpower X b) (tpower X (S k)) (tpower X d)) ∘ bimap (from (tpower_add_iso X b (S k))) id[tpower X d])).
    rewrite (spider_par_canonical_of F a b k d e).
    rewrite <- !comp_assoc.
    setoid_rewrite (comp_assoc (to (tpower_add_iso X b e))).
    rewrite iso_to_from.
    rewrite id_left.
    rewrite iso_to_from.
    apply id_right.
Qed.
Definition seven_sketches_656_left : ConnectedSpiderExpr 4 4 :=
 @CN_glue 3 2 1 1 2 (CN_spider 3 4) (CN_spider 3 2).
Example seven_sketches_656 : denote_connected_net seven_sketches_656_left ≈ @canonical_spider_of C _ X F 4 4 :=
  spider_normal_form seven_sketches_656_left.
Definition seven_sketches_657_four : ConnectedSpiderExpr 2 3 :=
 @CN_seq 2 1 3 (CN_spider 2 2) (CN_spider 2 3).
Example seven_sketches_657_four_equal_one : denote_connected_net seven_sketches_657_four ≈ @canonical_spider_of C _ X F 2 3 :=
  spider_normal_form seven_sketches_657_four.
Definition spider_swap2 : SpiderWirePerm 2 := SWP_swap 0.
Definition spider_rotate4 : SpiderWirePerm 4 :=
  SWP_seq (SWP_swap 2) (SWP_seq (SWP_shift (SWP_swap 1)) (SWP_shift (SWP_shift (SWP_swap 0)))).
Definition spider_rotate4_twice : SpiderWirePerm 4 := SWP_seq spider_rotate4 spider_rotate4.
Definition spider_rotate3_right : SpiderWirePerm 3 := SWP_seq (SWP_shift (SWP_swap 0)) (SWP_swap 1).
(** Diagram (6), assembled as genuine positive-wire gluings.  First
    connect A=(1,2) to B=(2,2) along A's lower output; then connect
    D=(1,2) to B's remaining input.  The boundary rotations put the
    remaining wires in order before C=(2,1) joins A's upper output to
    B's upper output.  The final rotation orders the three book outputs. *)
Definition seven_sketches_657_six_AB : ConnectedSpiderExpr 2 3 :=
 @CN_glue 1 1 0 1 2 (CN_spider 1 2) (CN_spider 2 2).
Definition seven_sketches_657_six_DAB : ConnectedSpiderExpr 2 4 :=
 @CN_glue 1 1 0 1 3
   (CN_perm (SWP_id 1) (CN_spider 1 2) spider_swap2)
   (CN_perm spider_swap2 seven_sketches_657_six_AB (SWP_id 3)).
Definition seven_sketches_657_six_layout : ConnectedSpiderExpr 2 4 :=
 CN_perm (SWP_id 2) (CN_perm spider_swap2 seven_sketches_657_six_DAB spider_rotate4) spider_rotate4_twice.
Definition seven_sketches_657_six : ConnectedSpiderExpr 2 3 :=
 CN_perm (SWP_id 2) (@CN_glue 2 2 1 0 1 seven_sketches_657_six_layout (CN_spider 2 1)) spider_rotate3_right.
Example seven_sketches_657_six_equal_one : denote_connected_net seven_sketches_657_six ≈ @canonical_spider_of C _ X F 2 3 :=
  spider_normal_form seven_sketches_657_six.
Example seven_sketches_657_four_equal_six :
  denote_connected_net seven_sketches_657_four ≈ denote_connected_net seven_sketches_657_six.
Proof. now rewrite (spider_normal_form seven_sketches_657_four), (spider_normal_form seven_sketches_657_six). Qed.
(** Exercise 6.57 diagrams (3) and (5) are disconnected, but their
    top components agree syntactically and the two bottom components both
    normalize to the 1-to-1 spider.  Tensor congruence supplies the
    equality without asserting that the entire diagram is connected. *)
Definition seven_sketches_657_top : ConnectedSpiderExpr 1 2 :=
 @CN_seq 1 1 2 (CN_spider 1 2) (CN_spider 2 2).
Definition seven_sketches_657_bottom_three : ConnectedSpiderExpr 1 1 :=
 @CN_seq 1 0 1 (CN_spider 1 1) (CN_spider 1 1).
Definition seven_sketches_657_bottom_five : ConnectedSpiderExpr 1 1 :=
 @CN_seq 1 1 1 (CN_spider 1 2) (CN_spider 2 1).
Definition spider_tensor_net {a b c d} (l : ConnectedSpiderExpr a b) (r : ConnectedSpiderExpr c d) :
 tpower X (a+c)%nat ~> tpower X (b+d)%nat :=
 to (tpower_add_iso X b d) ∘ bimap (denote_connected_net l) (denote_connected_net r) ∘ from (tpower_add_iso X a c).
Example seven_sketches_657_three_equal_five :
 spider_tensor_net seven_sketches_657_top seven_sketches_657_bottom_three ≈ spider_tensor_net seven_sketches_657_top seven_sketches_657_bottom_five.
Proof. unfold spider_tensor_net; now rewrite (spider_normal_form seven_sketches_657_bottom_three), (spider_normal_form seven_sketches_657_bottom_five). Qed.
End ConnectedDenotation.
