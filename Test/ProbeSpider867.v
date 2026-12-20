(** Regression probes for the single-object spider and its zero arities. *)
Require Import Stdlib.ZArith.ZArith.
Require Import Stdlib.micromega.Lia.
Require Import Stdlib.Vectors.Fin.
Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Functor.Bifunctor.
Require Import Category.Construction.Product.
Require Import Category.Construction.Deloop.
Require Import Category.Construction.Deloop.Functors.
Require Import Category.Structure.Monoidal.
Require Import Category.Structure.Monoidal.Symmetric.
Require Import Category.Structure.Monoidal.Hypergraph.
Require Import Category.Structure.Monoidal.Hypergraph.Spider.
Require Import Category.Theory.Algebra.Monoid.
Require Import Category.Theory.Algebra.Comonoid.
Require Import Category.Theory.Algebra.Frobenius.
Require Import Category.Theory.Algebra.CommutativeFrobenius.
Require Import Category.Theory.Algebra.SpecialCommutativeFrobenius.
Require Import Category.Structure.Pushout.
Require Import Category.Construction.Cospan.Category.
Require Import Category.Construction.Cospan.Hypergraph.
Require Import Category.Construction.Cospan.Symmetric.
Require Import Category.Construction.Cospan.HypergraphInstance.
Require Import Category.Instance.FinSet.
Require Import Category.Instance.FinSet.Pushout.

(** No global assignment of SCFAs, braiding, or specialness is in scope. *)
Section ArbitraryFrobenius.
Context {C : Category} `{M : @Monoidal C} {X : C} (F : @Frobenius C M X).
Definition single_object_spider (m n : nat) : tpower X m ~> tpower X n :=
  @canonical_spider_of C M X F m n.
Example zero_to_two : single_object_spider 0 2 ≈
  (bimap id[X] (from (@unit_right C M X)) ∘ frob_delta F) ∘ frob_eta F.
Proof. reflexivity. Qed.
Example two_to_zero : single_object_spider 2 0 ≈
  frob_epsilon F ∘ (frob_mu F ∘ bimap id[X] (to (@unit_right C M X))).
Proof. reflexivity. Qed.
End ArbitraryFrobenius.

Section IsolatedSCFA.
Context {C : Category} `{Sym : @SymmetricMonoidal C} {X : C}
        (F : @SpecialCommutativeFrobenius C Sym X).
Definition isolated_scfa_fold (n : nat) : tpower X (S n) ~> X :=
  @fold_mu_of C _ X F n.
Definition isolated_scfa_unfold (n : nat) : X ~> tpower X (S n) :=
  @unfold_delta_of C _ X F n.
Definition isolated_scfa_units (n : nat) : I ~> tpower X n :=
  @fold_eta_of C _ X F n.
Definition isolated_scfa_counits (n : nat) : tpower X n ~> I :=
  @fold_eps_of C _ X F n.
Definition isolated_scfa_spider (m n : nat) : tpower X m ~> tpower X n :=
  @canonical_spider_of C _ X F m n.
End IsolatedSCFA.

(** Compare the four preserved hypergraph folds with the original recursive
    definitions for every arity, not only the closed small cases. *)
Section LegacyFolds.
Context {C : Category} `{Sym : @SymmetricMonoidal C} `{H : @Hypergraph C Sym}
        (X : C).
Fixpoint old_fold_mu (n : nat) : tpower X (S n) ~> X :=
  match n with
  | O => to (@unit_right C _ X)
  | S k => scfa_mu (scfa X) ∘ bimap id[X] (old_fold_mu k)
  end.
Fixpoint old_unfold_delta (n : nat) : X ~> tpower X (S n) :=
  match n with
  | O => from (@unit_right C _ X)
  | S k => bimap id[X] (old_unfold_delta k) ∘ scfa_delta (scfa X)
  end.
Fixpoint old_fold_eta (n : nat) : I ~> tpower X n :=
  match n with
  | O => id[I]
  | S k => bimap (scfa_eta (scfa X)) (old_fold_eta k) ∘ from (@unit_left C _ I)
  end.
Fixpoint old_fold_eps (n : nat) : tpower X n ~> I :=
  match n with
  | O => id[I]
  | S k => to (@unit_left C _ I) ∘ bimap (scfa_epsilon (scfa X)) (old_fold_eps k)
  end.
Lemma old_fold_mu_agrees (n : nat) : old_fold_mu n ≈ fold_mu X n.
Proof.
  induction n as [|n IH]; simpl; [reflexivity |].
  eapply (@compose_respects C _ _ _); [reflexivity |].
  apply bimap_respects; [reflexivity | exact IH].
Qed.
Lemma old_unfold_delta_agrees (n : nat) : old_unfold_delta n ≈ unfold_delta X n.
Proof.
  induction n as [|n IH]; simpl; [reflexivity |].
  eapply (@compose_respects C _ _ _); [|reflexivity].
  apply bimap_respects; [reflexivity | exact IH].
Qed.
Lemma old_fold_eta_agrees (n : nat) : old_fold_eta n ≈ fold_eta X n.
Proof.
  induction n as [|n IH]; simpl; [reflexivity |].
  eapply (@compose_respects C _ _ _); [|reflexivity].
  apply bimap_respects; [reflexivity | exact IH].
Qed.
Lemma old_fold_eps_agrees (n : nat) : old_fold_eps n ≈ fold_eps X n.
Proof.
  induction n as [|n IH]; simpl; [reflexivity |].
  eapply (@compose_respects C _ _ _); [reflexivity |].
  apply bimap_respects; [reflexivity | exact IH].
Qed.
Lemma old_positive_spider_agrees (m n : nat) :
  old_unfold_delta n ∘ old_fold_mu m ≈ canonical_spider X (S m) (S n).
Proof.
  simpl. eapply (@compose_respects C _ _ _).
  - apply old_unfold_delta_agrees.
  - apply old_fold_mu_agrees.
Qed.
End LegacyFolds.

(** A genuinely non-special Frobenius object.  The delooping of (Z,+)
    has one object and arrows integers.  Tensor is addition; take mu=eta=0,
    delta=1, epsilon=-1.  Frobenius holds, but mu ∘ delta is not the
    identity.  No symmetric structure is supplied to the construction. *)
Definition SpiderZC := Deloop Int_Plus_Grp.
#[local] Obligation Tactic := idtac.
Program Definition SpiderZTensor : SpiderZC ∏ SpiderZC ⟶ SpiderZC := {|
  fobj := fun _ => ttt;
  fmap := fun _ _ fg => (fst fg + snd fg)%Z
|}.
Next Obligation. intros [] [] [f g] [f' g'] [H1 H2]; simpl in *; now subst. Qed.
Next Obligation. intros [[] []]; reflexivity. Qed.
Next Obligation. intros [[] []] [[] []] [[] []] [f g] [h k]; simpl; lia. Qed.
Definition SpiderZIso (x : SpiderZC) : @Isomorphism SpiderZC ttt x.
Proof. destruct x; exact (@iso_id SpiderZC ttt). Defined.
Definition SpiderZMonoidal : @Monoidal SpiderZC.
Proof.
  refine (@Build_Monoidal SpiderZC ttt SpiderZTensor (fun x => SpiderZIso x)
    (fun x => SpiderZIso x) (fun x y z => SpiderZIso ttt) _ _ _ _ _ _ _ _).
  all: intros; repeat match goal with x : obj[SpiderZC] |- _ => destruct x end;
       simpl in *; lia.
Defined.
#[local] Existing Instance SpiderZMonoidal.
Definition SpiderZMonoid : @Monoid SpiderZC SpiderZMonoidal ttt.
Proof. refine (@Build_Monoid SpiderZC SpiderZMonoidal ttt 0%Z 0%Z _ _ _); simpl; lia. Defined.
Definition SpiderZComonoid : @Comonoid SpiderZC SpiderZMonoidal ttt.
Proof. refine (@Build_Comonoid SpiderZC SpiderZMonoidal ttt 1%Z (-1)%Z _ _ _); simpl; lia. Defined.
Definition SpiderZFrobenius : @Frobenius SpiderZC SpiderZMonoidal ttt.
Proof.
  refine (@Build_Frobenius SpiderZC SpiderZMonoidal ttt SpiderZMonoid SpiderZComonoid _ _);
    simpl; lia.
Defined.
Example spider_z_not_special :
  (@frob_mu SpiderZC SpiderZMonoidal ttt SpiderZFrobenius
   ∘ @frob_delta SpiderZC SpiderZMonoidal ttt SpiderZFrobenius
   ≈ @Category.Theory.Category.id SpiderZC ttt) -> False.
Proof. cbn [frob_mu frob_delta SpiderZFrobenius SpiderZMonoid SpiderZComonoid]; discriminate. Qed.
Example spider_z_zero_scalar :
  @canonical_spider_of SpiderZC SpiderZMonoidal ttt SpiderZFrobenius 0 0 ≈ (-1)%Z.
Proof. reflexivity. Qed.
Example spider_z_zero_to_two_not_independent :
  (@canonical_spider_of SpiderZC SpiderZMonoidal ttt SpiderZFrobenius 0 2
   ≈ @fold_eta_of SpiderZC SpiderZMonoidal ttt SpiderZFrobenius 2) -> False.
Proof.
  cbn [canonical_spider_of unfold_delta_of fold_eta_of frob_delta frob_eta
       SpiderZFrobenius SpiderZMonoid SpiderZComonoid SpiderZTensor]; discriminate.
Qed.
Example spider_z_two_to_zero_not_independent :
  (@canonical_spider_of SpiderZC SpiderZMonoidal ttt SpiderZFrobenius 2 0
   ≈ @fold_eps_of SpiderZC SpiderZMonoidal ttt SpiderZFrobenius 2) -> False.
Proof.
  cbn [canonical_spider_of fold_mu_of fold_eps_of frob_mu frob_epsilon
       SpiderZFrobenius SpiderZMonoid SpiderZComonoid SpiderZTensor]; discriminate.
Qed.

(** Even for an SCFA, the connected 0-to-0 spider need not be id[I].
    In finite-set cospans, the identity scalar has empty apex while the
    unit followed by counit has an inhabited apex. *)
Definition SpiderCospans := @CospanCat FinSet FinSet_HasPushouts.
Definition SpiderCospanSym :=
  @Cospan_SymmetricMonoidal FinSet FinSet_Cocartesian FinSet_Initial FinSet_HasPushouts.
Definition SpiderCospanHyp :=
  @Cospan_Hypergraph FinSet FinSet_Cocartesian FinSet_Initial FinSet_HasPushouts.
Example connected_zero_not_identity :
  @canonical_spider SpiderCospans SpiderCospanSym SpiderCospanHyp 1%nat 0 0
    ≈[SpiderCospans] @Category.Theory.Category.id SpiderCospans 0%nat -> False.
Proof.
  intro E; symmetry in E.
  change (@cospan_equiv FinSet 0%nat 0%nat
    (@cospan_id FinSet 0%nat)
    (@cospan_compose FinSet FinSet_HasPushouts 0%nat 1%nat 0%nat
      (@cospan_scfa_epsilon FinSet FinSet_Initial 1%nat)
      (@cospan_scfa_eta FinSet FinSet_Initial 1%nat))) in E.
  destruct E as [iso _].
  pose (P := @pushout FinSet FinSet_HasPushouts 1%nat 1%nat 1%nat
    (@Category.Theory.Category.id FinSet 1%nat) (@Category.Theory.Category.id FinSet 1%nat)).
  change (@Isomorphism FinSet 0%nat (pushout_apex P)) in iso.
  pose (f := from iso ∘[FinSet] pushout_in1 P).
  exact (Fin.case0 (fun _ => False) (f Fin.F1)).
Qed.
