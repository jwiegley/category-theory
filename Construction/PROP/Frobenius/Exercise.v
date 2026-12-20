Require Import Stdlib.Vectors.Fin.
Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Logic.Eqdep_dec.
Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Functor.Bifunctor.
Require Import Category.Structure.Monoidal.
Require Import Category.Structure.Monoidal.Strict.
Require Import Category.Structure.Monoidal.Hypergraph.Spider.
Require Import Category.Structure.Monoidal.Hypergraph.Spider.NormalForm.
Require Import Category.Construction.Cospan.Category.
Require Import Category.Construction.Cospan.Hypergraph.
Require Import Category.Construction.PROP.Presentation.
Require Import Category.Construction.PROP.Frobenius.Presentation.
Require Import Category.Construction.PROP.Frobenius.Interpretation.
Require Import Category.Construction.PROP.Frobenius.Algebra.
Require Import Category.Construction.PROP.Frobenius.SpiderImage.
Require Import Category.Instance.FinSet.
Require Import Category.Instance.FinSet.Skeleton.
Require Import Category.Instance.FinSet.Pushout.
Require Import Category.Instance.FinSet.Cospan.Operad.
Local Open Scope nat_scope.

(** * Seven Sketches Exercise 6.57: all three connectivity classes *)

(* [ex657_one] through [ex657_six] follow the six displayed diagrams in
   Seven Sketches, Exercise 6.57 (printed pp. 199–200).  The landed #868
   connected-network formalization supplies diagrams (3)–(6) and their
   positive equalities.  Diagram (2) has two disconnected spiders: one
   terminates both inputs, the other creates all three outputs.

   Finite-cospan semantics separates the three classes {1,4,6}, {2}, and
   {3,5}.  The first class has one apex point, while the latter two have
   two; the second has both inputs incident to one apex point, while the
   third has them incident to different points.  This proves inequalities
   in the presented PROP without assuming interpretation is faithful. *)

Definition ex657_one : 2 ~{FP}~> 3 := presented_spider 2 3.
Definition ex657_two : 2 ~{FP}~> 3 := bimap[@tensor FP FPM] (presented_spider 2 0) (presented_spider 0 3).
Definition ex657_three : 2 ~{FP}~> 3 := @spider_tensor_net FP FPS 1 Presented_SCFA 1 2 1 1 seven_sketches_657_top seven_sketches_657_bottom_three.
Definition ex657_four : 2 ~{FP}~> 3 :=
  @denote_connected_net FP FPS 1 Presented_SCFA 2 3 seven_sketches_657_four.
Definition ex657_six : 2 ~{FP}~> 3 :=
  @denote_connected_net FP FPS 1 Presented_SCFA 2 3 seven_sketches_657_six.
Definition ex657_five : 2 ~{FP}~> 3 := @spider_tensor_net FP FPS 1 Presented_SCFA 1 2 1 1 seven_sketches_657_top seven_sketches_657_bottom_five.

Local Lemma assoc101 : to (@tensor_assoc FP FPM 1 0 1) ≈[FP] @id FP 2.
Proof.
  pose proof (@strict_assoc_to FP FPT 1 0 1) as H.
  cbn [strict_assoc_obj FPT Presented_Strict] in H.
  rewrite (UIP_dec Nat.eq_dec (eq_sym (Nat.add_assoc 1 0 1)) eq_refl) in H; exact H.
Qed.
Local Lemma assoc102 : to (@tensor_assoc FP FPM 1 0 2) ≈[FP] @id FP 3.
Proof.
  pose proof (@strict_assoc_to FP FPT 1 0 2) as H.
  cbn [strict_assoc_obj FPT Presented_Strict] in H.
  rewrite (UIP_dec Nat.eq_dec (eq_sym (Nat.add_assoc 1 0 2)) eq_refl) in H; exact H.
Qed.
Local Lemma unit_left2 : to (@unit_left FP FPM 2) ≈[FP] @id FP 2.
Proof.
  pose proof (@strict_unit_left_to FP FPT 2) as H.
  cbn [strict_unit_left_obj FPT Presented_Strict] in H.
  rewrite (UIP_dec Nat.eq_dec (Nat.add_0_l 2) eq_refl) in H; exact H.
Qed.
Local Lemma join11 : to (@tpower_add_iso FP FPS 1 1 1) ≈[FP] @id FP 2.
Proof.
  change (bimap[@tensor FP FPM] (@id FP 1) (to (@unit_left FP FPM 1))
    ∘[FP] to (@tensor_assoc FP FPM 1 0 1) ≈[FP] @id FP 2).
  rewrite fpl_id, bimap_id_id, assoc101, id_left; reflexivity.
Qed.
Local Lemma join21 : to (@tpower_add_iso FP FPS 1 2 1) ≈[FP] @id FP 3.
Proof.
  change (bimap[@tensor FP FPM] (@id FP 1) (to (@tpower_add_iso FP FPS 1 1 1))
    ∘[FP] to (@tensor_assoc FP FPM 1 1 1) ≈[FP] @id FP 3).
  rewrite join11, bimap_id_id, fpa_id, id_left; reflexivity.
Qed.
Local Lemma join11_from : from (@tpower_add_iso FP FPS 1 1 1) ≈[FP] @id FP 2.
Proof.
  pose proof (@iso_to_from FP 2 2 (@tpower_add_iso FP FPS 1 1 1)) as H.
  rewrite join11, id_left in H; exact H.
Qed.


Local Lemma ex3_normal : ex657_three ≈[FP]
  bimap[@tensor FP FPM] (presented_spider 1 2) (presented_spider 1 1).
Proof.
  unfold ex657_three, spider_tensor_net.
  rewrite join21, join11_from, id_left, id_right.
  rewrite (@spider_normal_form FP FPS 1 Presented_SCFA 1 2 seven_sketches_657_top).
  rewrite (@spider_normal_form FP FPS 1 Presented_SCFA 1 1 seven_sketches_657_bottom_three).
  reflexivity.
Qed.

Local Definition class1 : 2 ~{FinSetCospan}~> 3 := singleton_cospan 2 3.
Local Definition class2 : 2 ~{FinSetCospan}~> 3 :=
  @cospan_tensor FinSet FinSet_Cocartesian 2 0 0 3 (singleton_cospan 2 0) (singleton_cospan 0 3).
Local Definition class3 : 2 ~{FinSetCospan}~> 3 :=
  @cospan_tensor FinSet FinSet_Cocartesian 1 2 1 1 (singleton_cospan 1 2) (singleton_cospan 1 1).
Local Lemma ex1_image : fmap[FrobInterp] ex657_one ≈[FinSetCospan] class1.
Proof. exact (FrobInterp_presented_spider_power 2 3). Qed.
Local Lemma ex2_image : fmap[FrobInterp] ex657_two ≈[FinSetCospan] class2.
Proof.
  unfold ex657_two, class2.
  eapply cospan_equiv_trans with (g := @cospan_tensor FinSet FinSet_Cocartesian 2 0 0 3
    (fmap[FrobInterp] (presented_spider 2 0)) (fmap[FrobInterp] (presented_spider 0 3))).
  - change (@id FinSetCospan 3 ∘[FinSetCospan]
      @cospan_tensor FinSet FinSet_Cocartesian 2 0 0 3
        (fmap[FrobInterp] (presented_spider 2 0)) (fmap[FrobInterp] (presented_spider 0 3))
      ∘[FinSetCospan] @id FinSetCospan 2 ≈[FinSetCospan]
      @cospan_tensor FinSet FinSet_Cocartesian 2 0 0 3
        (fmap[FrobInterp] (presented_spider 2 0)) (fmap[FrobInterp] (presented_spider 0 3))).
    now rewrite id_left, id_right.
  - exact (@cospan_tensor_respects FinSet FinSet_Cocartesian 2 0 0 3 _ _ _ _
    (FrobInterp_presented_spider_power 2 0) (FrobInterp_presented_spider_power 0 3)).
Qed.
Local Lemma ex3_image : fmap[FrobInterp] ex657_three ≈[FinSetCospan] class3.
Proof.
  unfold class3.
  eapply cospan_equiv_trans with (g := fmap[FrobInterp]
    (bimap[@tensor FP FPM] (presented_spider 1 2) (presented_spider 1 1))).
  - exact (@fmap_respects FP FinSetCospan FrobInterp 2 3 _ _ ex3_normal).
  - eapply cospan_equiv_trans with (g := @cospan_tensor FinSet FinSet_Cocartesian 1 2 1 1
      (fmap[FrobInterp] (presented_spider 1 2)) (fmap[FrobInterp] (presented_spider 1 1))).
    + exact (@FrobInterp_tensor 1 2 1 1 (presented_spider 1 2) (presented_spider 1 1)).
    + exact (@cospan_tensor_respects FinSet FinSet_Cocartesian 1 2 1 1 _ _ _ _
      (FrobInterp_presented_spider_power 1 2) (FrobInterp_presented_spider_power 1 1)).
Qed.

Local Lemma class12 : class1 ≈[FinSetCospan] class2 -> False.
Proof.
  intros [p _]. change (@Isomorphism FinSet 1 2) in p.
  pose proof (@FinSet_skeletal 1 2 p); discriminate.
Qed.
Local Lemma class13 : class1 ≈[FinSetCospan] class3 -> False.
Proof.
  intros [p _]. change (@Isomorphism FinSet 1 2) in p.
  pose proof (@FinSet_skeletal 1 2 p); discriminate.
Qed.
Local Lemma class23 : class2 ≈[FinSetCospan] class3 -> False.
Proof.
  intros [p [H1 H2]].
  specialize (H1 (@Fin.F1 1)) as E1.
  specialize (H1 (Fin.FS (@Fin.F1 0))) as E2.
  cbn in E1, E2.
  rewrite E1 in E2; discriminate.
Qed.

Lemma ex657_one_not_two : ex657_one ≈[FP] ex657_two -> False.
Proof.
  intro H; apply class12.
  eapply cospan_equiv_trans; [exact (cospan_equiv_sym _ _ ex1_image)|].
  eapply cospan_equiv_trans; [exact (@fmap_respects FP FinSetCospan FrobInterp 2 3 _ _ H)|].
  exact ex2_image.
Qed.
Lemma ex657_one_not_three : ex657_one ≈[FP] ex657_three -> False.
Proof.
  intro H; apply class13.
  eapply cospan_equiv_trans; [exact (cospan_equiv_sym _ _ ex1_image)|].
  eapply cospan_equiv_trans; [exact (@fmap_respects FP FinSetCospan FrobInterp 2 3 _ _ H)|].
  exact ex3_image.
Qed.
Lemma ex657_two_not_three : ex657_two ≈[FP] ex657_three -> False.
Proof.
  intro H; apply class23.
  eapply cospan_equiv_trans; [exact (cospan_equiv_sym _ _ ex2_image)|].
  eapply cospan_equiv_trans; [exact (@fmap_respects FP FinSetCospan FrobInterp 2 3 _ _ H)|].
  exact ex3_image.
Qed.


Lemma ex657_four_is_one : ex657_four ≈[FP] ex657_one.
Proof. exact (@seven_sketches_657_four_equal_one FP FPS 1 Presented_SCFA). Qed.
Lemma ex657_six_is_one : ex657_six ≈[FP] ex657_one.
Proof. exact (@seven_sketches_657_six_equal_one FP FPS 1 Presented_SCFA). Qed.
Lemma ex657_three_is_five : ex657_three ≈[FP] ex657_five.
Proof. exact (@seven_sketches_657_three_equal_five FP FPS 1 Presented_SCFA). Qed.
