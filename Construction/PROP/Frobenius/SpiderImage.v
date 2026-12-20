Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Functor.Bifunctor.
Require Import Category.Structure.Monoidal.
Require Import Category.Structure.Cocartesian.
Require Category.Structure.Terminal.
Require Import Category.Structure.Monoidal.Hypergraph.Spider.
Require Import Category.Structure.Monoidal.Hypergraph.Spider.NormalForm.
Require Import Category.Construction.Quotient.
Require Import Category.Construction.Cospan.Category.
Require Import Category.Construction.Cospan.Hypergraph.
Require Import Category.Construction.Cospan.SCFA.
Require Import Category.Construction.PROP.Frobenius.Presentation.
Require Import Category.Construction.PROP.Frobenius.Interpretation.
Require Import Category.Construction.PROP.Frobenius.Algebra.
Require Import Category.Instance.FinSet.
Require Import Category.Instance.FinSet.Pushout.
Require Import Category.Instance.FinSet.Cospan.Operad.
Local Open Scope nat_scope.

(** * The image of one connected spider

    The fold is a forward cospan of the unique function to the singleton;
    the unfold is its backward counterpart. The tensor and composition
    lemmas for these two embeddings reduce the induction to terminality.
    Composing the halves collapses a pushout along identity, even when
    neither boundary is inhabited. No property of the chosen finite
    pushout algorithm is needed.

    Keep the actual tensor powers as arities throughout the induction.
    Only the final statement reindexes the presented term by [hom_cast]. *)

(** The connected cospan, including the isolated apex at arity 0 → 0. *)
Definition singleton_cospan (m n : nat) : m ~{FinSetCospan}~> n :=
  @Build_CospanArrow FinSet m n 1 (fun _ => Fin.F1) (fun _ => Fin.F1).

Lemma presented_power_arity (n : nat) : @tpower FP FPM 1%nat n = n.
Proof. induction n; [reflexivity|exact (f_equal S IHn)]. Qed.

Local Definition image {m n : nat} (f : m ~{FP}~> n) : @CospanArrow FinSet m n :=
  @fmap FP FinSetCospan FrobInterp m n f.

(* Interpretation of parallel composition inserts two identity casts. *)
Lemma FrobInterp_tensor {a b c d : nat} (f : a ~{FP}~> b) (g : c ~{FP}~> d) :
  image (bimap[@tensor FP FPM] f g) ≈[FinSetCospan]
  @cospan_tensor FinSet FinSet_Cocartesian a b c d (image f) (image g).
Proof.
  set (t := @cospan_tensor FinSet FinSet_Cocartesian a b c d (image f) (image g)).
  change (@id FinSetCospan (b+d)%nat ∘[FinSetCospan] t ∘[FinSetCospan]
            @id FinSetCospan (a+c)%nat ≈[FinSetCospan] t).
  now rewrite id_left, id_right.
Qed.

Local Definition point (m : nat) : m ~{FinSet}~> 1 := fun _ => Fin.F1.
Local Definition merge_point (m : nat) := @mor_as_cospan FinSet m 1 (point m).
Local Definition split_point (n : nat) := @mor_as_cospan_back FinSet 1 n (point n).

Local Lemma image_tensor_one {m n : nat} (f : m ~{FP}~> n)
  (g : m ~{FinSetCospan}~> n) (H : image f ≈[FinSetCospan] g) :
  image (bimap[@tensor FP FPM] (@id FP 1) f) ≈[FinSetCospan]
    @cospan_tensor FinSet FinSet_Cocartesian 1 1 m n (@cospan_id FinSet 1) g.
Proof.
  eapply cospan_equiv_trans; [apply FrobInterp_tensor|].
  apply (@cospan_tensor_respects FinSet FinSet_Cocartesian 1 1 m n);
    [apply cospan_equiv_refl|exact H].
Qed.

Local Lemma image_compose {a b c : nat} (g : b ~{FP}~> c) (f : a ~{FP}~> b)
    (g' : b ~{FinSetCospan}~> c) (f' : a ~{FinSetCospan}~> b)
    (Hg : image g ≈[FinSetCospan] g') (Hf : image f ≈[FinSetCospan] f') :
  image (g ∘[FP] f) ≈[FinSetCospan] g' ∘[FinSetCospan] f'.
Proof.
  exact (@cospan_compose_respects_aux FinSet FinSet_HasPushouts
           a b c (image g) g' (image f) f' Hf Hg).
Qed.

Local Definition double_point :=
  @cospan_in1 FinSet 2 1 (@cospan_scfa_mu FinSet FinSet_Cocartesian 1).

Local Lemma image_merge_step {m : nat} (f : m ~{FP}~> 1)
    (H : image f ≈[FinSetCospan] merge_point m) :
  image (tm_mu ∘[FP] bimap[@tensor FP FPM] (@id FP 1) f)
    ≈[FinSetCospan] merge_point (S m).
Proof.
  eapply cospan_equiv_trans.
  - eapply image_compose.
    + apply cospan_equiv_refl.
    + eapply cospan_equiv_trans; [exact (image_tensor_one f (merge_point m) H)|].
      exact (@cospan_tensor_mor_as_cospan FinSet FinSet_Cocartesian
               1 1 m 1 (@id FinSet 1) (point m)).
  - eapply cospan_equiv_trans.
    + exact (@mor_as_cospan_compose FinSet FinSet_HasPushouts (S m) 2 1
               double_point (@cover FinSet FinSet_Cocartesian _ _ _ _ (@id FinSet 1) (point m))).
    + apply mor_as_cospan_proper. apply (@Terminal.one_unique FinSet FinSet_Terminal).
Qed.

Local Lemma image_split_step {n : nat} (f : 1 ~{FP}~> n)
    (H : image f ≈[FinSetCospan] split_point n) :
  image (bimap[@tensor FP FPM] (@id FP 1) f ∘[FP] tm_delta)
    ≈[FinSetCospan] split_point (S n).
Proof.
  eapply cospan_equiv_trans.
  - eapply image_compose.
    + eapply cospan_equiv_trans; [exact (image_tensor_one f (split_point n) H)|].
      exact (@cospan_tensor_mor_as_cospan_back FinSet FinSet_Cocartesian
               1 1 1 n (@id FinSet 1) (point n)).
    + apply cospan_equiv_refl.
  - eapply cospan_equiv_trans.
    + exact (@mor_as_cospan_back_compose FinSet FinSet_HasPushouts 1 2 (S n)
               (@cover FinSet FinSet_Cocartesian _ _ _ _ (@id FinSet 1) (point n)) double_point).
    + apply mor_as_cospan_back_proper. apply (@Terminal.one_unique FinSet FinSet_Terminal).
Qed.

Local Lemma image_fold (m : nat) :
  image (@fold_mu_of FP FPM 1 Presented_Frobenius m)
    ≈[FinSetCospan] merge_point (@tpower FP FPM 1 (S m)).
Proof.
  induction m as [|m IH].
  - eapply cospan_equiv_trans.
    + exact (@fmap_respects FP FinSetCospan FrobInterp 1 1 _ _ fpr_id).
    + exact (@mor_as_cospan_proper FinSet 1 1 (@id FinSet 1) (point 1)
               (@Terminal.one_unique FinSet FinSet_Terminal 1 _ _)).
  - exact (image_merge_step _ IH).
Qed.

Local Lemma image_unfold (n : nat) :
  image (@unfold_delta_of FP FPM 1 Presented_Frobenius n)
    ≈[FinSetCospan] split_point (@tpower FP FPM 1 (S n)).
Proof.
  induction n as [|n IH].
  - eapply cospan_equiv_trans.
    + exact (@fmap_respects FP FinSetCospan FrobInterp 1 1 _ _ fpr_from_id).
    + exact (@mor_as_cospan_back_proper FinSet 1 1 (@id FinSet 1) (point 1)
               (@Terminal.one_unique FinSet FinSet_Terminal 1 _ _)).
  - exact (image_split_step _ IH).
Qed.

Local Lemma split_after_merge (m n : nat) :
  split_point n ∘[FinSetCospan] merge_point m ≈[FinSetCospan] singleton_cospan m n.
Proof.
  exact (@cospan_compose_mor_as_cospan_back_left FinSet FinSet_HasPushouts
           1 n m (point n) (merge_point m)).
Qed.

Local Lemma image_eta : image tm_eta ≈[FinSetCospan] merge_point 0.
Proof.
  apply (@mor_as_cospan_proper FinSet 0 1).
  apply (@Terminal.one_unique FinSet FinSet_Terminal).
Qed.

Local Lemma image_epsilon : image tm_epsilon ≈[FinSetCospan] split_point 0.
Proof.
  apply (@mor_as_cospan_back_proper FinSet 1 0).
  apply (@Terminal.one_unique FinSet FinSet_Terminal).
Qed.

Lemma FrobInterp_presented_spider_power (m n : nat) :
  fmap[FrobInterp] (presented_spider m n) ≈[FinSetCospan]
    singleton_cospan (@tpower FP FPM 1 m) (@tpower FP FPM 1 n).
Proof.
  eapply cospan_equiv_trans; [|apply split_after_merge].
  destruct m as [|m], n as [|n].
  - exact (image_compose _ _ _ _ image_epsilon image_eta).
  - exact (image_compose _ _ _ _ (image_unfold n) image_eta).
  - exact (image_compose _ _ _ _ image_epsilon (image_fold m)).
  - exact (image_compose _ _ _ _ (image_unfold n) (image_fold m)).
Qed.

Local Lemma singleton_cast {a b m n : nat} (p : a = m) (q : b = n)
  (f : a ~{FP}~> b) (H : image f ≈[FinSetCospan] singleton_cospan a b) :
  image (@hom_cast FP a b m n p q f) ≈[FinSetCospan] singleton_cospan m n.
Proof. destruct p, q; exact H. Qed.

Theorem FrobInterp_presented_spider (m n : nat) :
  fmap[FrobInterp] (@hom_cast FP _ _ m n (presented_power_arity m)
    (presented_power_arity n) (presented_spider m n))
    ≈[FinSetCospan] singleton_cospan m n.
Proof.
  apply singleton_cast. exact (FrobInterp_presented_spider_power m n).
Qed.

(** Every expression in the existing connected-network grammar has this
    same singleton-apex image.  This does not assert that arbitrary PROP
    terms have a translation into that grammar. *)
Lemma FrobInterp_connected_net (m n : nat) (net : ConnectedSpiderExpr m n) :
  fmap[FrobInterp] (@denote_connected_net FP FPS 1 Presented_SCFA m n net)
    ≈[FinSetCospan] singleton_cospan (@tpower FP FPM 1 m) (@tpower FP FPM 1 n).
Proof.
  eapply cospan_equiv_trans with (g := fmap[FrobInterp] (presented_spider m n)).
  - exact (@fmap_respects FP FinSetCospan FrobInterp _ _ _ _
      (@spider_normal_form FP FPS 1 Presented_SCFA m n net)).
  - exact (FrobInterp_presented_spider_power m n).
Qed.
