Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Logic.Eqdep_dec.
Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Functor.Bifunctor.
Require Import Category.Structure.Monoidal.
Require Import Category.Structure.Monoidal.Strict.
Require Import Category.Structure.Monoidal.Braided.
Require Import Category.Structure.Monoidal.Braided.Proofs.
Require Import Category.Structure.Monoidal.Symmetric.
Require Import Category.Theory.Algebra.Monoid.
Require Import Category.Theory.Algebra.Comonoid.
Require Import Category.Theory.Algebra.Frobenius.
Require Import Category.Theory.Algebra.CommutativeFrobenius.
Require Import Category.Theory.Algebra.SpecialCommutativeFrobenius.
Require Import Category.Structure.Monoidal.Hypergraph.Spider.
Require Import Category.Structure.Monoidal.Hypergraph.Spider.NormalForm.
Require Import Category.Construction.PROP.Term.
Require Import Category.Construction.PROP.TermEq.
Require Import Category.Construction.PROP.Presentation.
Require Import Category.Construction.PROP.Frobenius.Presentation.
Local Open Scope nat_scope.

(** * The presented generator is a special commutative Frobenius algebra *)

(* The presentation has the nine equations of Seven Sketches 6.58, not
   separate right-unit or right-counit equations.  The latter follow from
   commutativity and braid naturality: crossing a wire past the unit or
   counit is trivial.  This constructs the existing [SpecialCommutativeFrobenius]
   record on the generating object, so the general spider constructions can
   be applied to the presented PROP.  This alone does not establish their
   completeness for arbitrary presented terms. *)

Definition FP := PresentedCat FrobSMT.
Definition FPM := Presented_Monoidal FrobSMT.
Definition FPS := Presented_Symmetric FrobSMT.
Definition FPT := Presented_Strict FrobSMT.
#[local] Existing Instance FPM.
#[local] Existing Instance FPS.

Lemma fpa_id : to (@tensor_assoc FP FPM 1 1 1) ≈[FP] @id FP 3.
Proof.
  pose proof (@strict_assoc_to FP FPT 1 1 1) as H.
  cbn [strict_assoc_obj FPT Presented_Strict] in H.
  rewrite (UIP_dec Nat.eq_dec (eq_sym (Nat.add_assoc 1 1 1)) eq_refl) in H.
  exact H.
Qed.
Lemma fpl_id : to (@unit_left FP FPM 1) ≈[FP] @id FP 1.
Proof.
  pose proof (@strict_unit_left_to FP FPT 1) as H.
  cbn [strict_unit_left_obj FPT Presented_Strict] in H.
  rewrite (UIP_dec Nat.eq_dec (Nat.add_0_l 1) eq_refl) in H.
  exact H.
Qed.
Lemma fpr_id : to (@unit_right FP FPM 1) ≈[FP] @id FP 1.
Proof.
  pose proof (@strict_unit_right_to FP FPT 1) as H.
  cbn [strict_unit_right_obj FPT Presented_Strict] in H.
  rewrite (UIP_dec Nat.eq_dec (Nat.add_0_r 1) eq_refl) in H.
  exact H.
Qed.

Lemma fpa_from_id : from (@tensor_assoc FP FPM 1 1 1) ≈[FP] @id FP 3.
Proof.
  pose proof (@iso_to_from FP 3 3 (@tensor_assoc FP FPM 1 1 1)) as H.
  rewrite fpa_id, id_left in H; exact H.
Qed.
Lemma fpl_from_id : from (@unit_left FP FPM 1) ≈[FP] @id FP 1.
Proof.
  pose proof (@iso_to_from FP 1 1 (@unit_left FP FPM 1)) as H.
  rewrite fpl_id, id_left in H; exact H.
Qed.
Lemma fpr_from_id : from (@unit_right FP FPM 1) ≈[FP] @id FP 1.
Proof.
  pose proof (@iso_to_from FP 1 1 (@unit_right FP FPM 1)) as H.
  rewrite fpr_id, id_left in H; exact H.
Qed.

Lemma fp_braid01_id : @braid FP (@symmetric_is_braided FP FPS) 0 1 ≈[FP] @id FP 1.
Proof.
  pose proof (@braid_unit_right FP FPS 1) as H.
  rewrite fpr_id, fpl_id, id_left in H; exact H.
Qed.

Definition Presented_FrobMonoid : @Monoid FP FPM 1.
Proof.
  refine (@Build_Monoid FP FPM 1 tm_mu tm_eta _ _ _).
  - rewrite fpa_id, id_right. apply TEW_ax; constructor.
  - rewrite fpl_id. apply TEW_ax; constructor.
  - rewrite fpr_id.
    pose proof (@braid_natural FP (@symmetric_is_braided FP FPS) 0 1 tm_eta 1 1 (@id FP 1)) as N.
    rewrite fp_braid01_id, id_right in N.
    cbn [Naturality.map Naturality.Identity_Mapping Tensor_Left_Map Tensor_Right_Map] in N.
    rewrite <- !bimap_comp in N.
    try rewrite !id_left in N.
    try rewrite !id_right in N.
    rewrite bimap_id_id, id_right in N.
    rewrite N, comp_assoc.
    assert (C : tm_mu ∘[FP] (@braid FP (@symmetric_is_braided FP FPS) 1 1) ≈[FP] tm_mu).
    { apply TEW_ax; constructor. }
    rewrite C.
    apply TEW_ax; constructor.
Defined.


Definition Presented_FrobComonoid : @Comonoid FP FPM 1.
Proof.
  refine (@Build_Comonoid FP FPM 1 tm_delta tm_epsilon _ _ _).
  - rewrite fpa_from_id, id_left. apply TEW_ax; constructor.
  - rewrite fpl_from_id. apply TEW_ax; constructor.
  - rewrite fpr_from_id.
    pose proof (@braid_natural FP (@symmetric_is_braided FP FPS) 1 0 tm_epsilon 1 1 (@id FP 1)) as N.
    rewrite fp_braid01_id, id_left in N.
    cbn [Naturality.map Naturality.Identity_Mapping Tensor_Left_Map Tensor_Right_Map] in N.
    rewrite <- !bimap_comp in N.
    try rewrite !id_left in N.
    try rewrite !id_right in N.
    rewrite bimap_id_id, id_left in N.
    assert (C : (@braid FP (@symmetric_is_braided FP FPS) 1 1) ∘[FP] tm_delta ≈[FP] tm_delta).
    { apply TEW_ax; constructor. }
    rewrite <- C, !comp_assoc, N.
    apply TEW_ax; constructor.
Defined.


Definition Presented_Frobenius : @Frobenius FP FPM 1.
Proof.
  refine (@Build_Frobenius FP FPM 1 Presented_FrobMonoid Presented_FrobComonoid _ _).
  - rewrite fpa_from_id, id_right. symmetry; apply TEW_ax; constructor.
  - rewrite fpa_id, id_right. symmetry; apply TEW_ax; constructor.
Defined.

Definition Presented_CommFrob : @CommutativeFrobenius FP FPS 1.
Proof.
  refine (@Build_CommutativeFrobenius FP FPS 1 Presented_Frobenius _ _).
  - apply TEW_ax; constructor.
  - apply TEW_ax; constructor.
Defined.
Definition Presented_SCFA : @SpecialCommutativeFrobenius FP FPS 1.
Proof.
  refine (@Build_SpecialCommutativeFrobenius FP FPS 1 Presented_CommFrob _).
  apply TEW_ax; constructor.
Defined.

(** The existing single-object spider fusion theorem applies to the
    presented generator.  The intermediate arity is deliberately positive. *)
Definition presented_spider (m n : nat) :
  @hom FP (@tpower FP FPS 1 m) (@tpower FP FPS 1 n) :=
  @canonical_spider_of FP FPM 1 Presented_Frobenius m n.
Lemma presented_spider_compose (m k n : nat) :
  presented_spider (S k) n ∘[FP] presented_spider m (S k) ≈[FP] presented_spider m n.
Proof.
  exact (@spider_compose_canonical_of FP FPS 1 Presented_SCFA m k n).
Qed.
