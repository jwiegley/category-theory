Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Functor.Bifunctor.
Require Import Category.Structure.Monoidal.
Require Import Category.Structure.Monoidal.Strict.
Require Import Category.Structure.Monoidal.Symmetric.
Require Import Category.Functor.Structure.Monoidal.
Require Import Category.Functor.Structure.Monoidal.Braided.
Require Import Category.Construction.PROP.Term.
Require Import Category.Construction.PROP.Presentation.
Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Vectors.Fin.
Require Import Stdlib.Logic.Eqdep_dec.
Require Import Category.Structure.Cocartesian.
Require Import Category.Structure.Initial.
Require Import Category.Construction.Cospan.Category.
Require Import Category.Construction.Cospan.Hypergraph.
Require Import Category.Construction.Cospan.SCFA.
Require Import Category.Construction.Quotient.
Require Import Category.Construction.PROP.Interp.
Require Import Category.Construction.PROP.Term.
Require Import Category.Construction.PROP.Presentation.Universal.
Require Import Category.Construction.PROP.Frobenius.Presentation.
Require Import Category.Instance.FinSet.
Require Import Category.Instance.FinSet.Pushout.
Require Import Category.Instance.FinSet.Cospan.Operad.
Require Import Category.Instance.FinSet.Cospan.PROP.
Require Import Category.Instance.FinSet.Cospan.HomEqProp.
Local Open Scope nat_scope.

(** * Interpreting the Frobenius presentation in finite cospans *)

(* Seven Sketches, Theorem 6.58: send the four generators to the
   multiplication, unit, comultiplication and counit cospans at the
   singleton.  The nine equations are checked against the existing cospan
   SCFA laws.  Since the PROP is strict only up to its chosen object
   equalities, closed associator and unitor transports are first identified
   with identities using decidable equality on naturals.

   [FrobVal_sound] eliminates the Prop-valued equation witness into the
   Prop-reflection supplied by [FinSetCospan_HomEqProp], then returns to
   the Type-valued cospan equivalence.  [FrobInterp] is the existing
   [PresentedInterp] factorization, and [FrobInterp_Symmetric] supplies
   the actual strong symmetric monoidal functor structure.  These are
   soundness results only: fullness, faithfulness, quasi-inverse and the
   Theorem 6.58 equivalence need separate proofs. *)

Definition FrobVal : Valuation FinSetCospan_PROP FrobSig :=
  fun m n g => match g in FrobeniusGen a b return a ~{FinSetCospan}~> b with
  | FG_mu => @cospan_scfa_mu FinSet FinSet_Cocartesian 1
  | FG_eta => @cospan_scfa_eta FinSet FinSet_Initial 1
  | FG_delta => @cospan_scfa_delta FinSet FinSet_Cocartesian 1
  | FG_epsilon => @cospan_scfa_epsilon FinSet FinSet_Initial 1
  end.

Lemma cospan_assoc_111_id :
  to (@tensor_assoc FinSetCospan FinSetCospan_StrictMonoidal 1 1 1) ≈[FinSetCospan] @id FinSetCospan 3.
Proof.
  pose proof (@strict_assoc_to FinSetCospan FinSetCospan_StrictMonoidal 1 1 1) as H.
  cbn [strict_assoc_obj FinSetCospan_StrictMonoidal] in H.
  rewrite (UIP_dec Nat.eq_dec (eq_sym (Nat.add_assoc 1 1 1)) eq_refl) in H.
  exact H.
Qed.
Lemma cospan_assoc_111_from_id :
  from (@tensor_assoc FinSetCospan FinSetCospan_StrictMonoidal 1 1 1) ≈[FinSetCospan] @id FinSetCospan 3.
Proof.
  pose proof (@iso_to_from FinSetCospan 3 3 (@tensor_assoc FinSetCospan FinSetCospan_StrictMonoidal 1 1 1)) as H.
  rewrite cospan_assoc_111_id, id_left in H; exact H.
Qed.
Lemma cospan_left_1_from_id :
  from (@unit_left FinSetCospan FinSetCospan_StrictMonoidal 1) ≈[FinSetCospan] @id FinSetCospan 1.
Proof.
  pose proof (@strict_unit_left_to FinSetCospan FinSetCospan_StrictMonoidal 1) as H.
  cbn [strict_unit_left_obj FinSetCospan_StrictMonoidal] in H.
  pose proof (@iso_to_from FinSetCospan 1 1 (@unit_left FinSetCospan FinSetCospan_StrictMonoidal 1)) as K.
  rewrite H, id_left in K; exact K.
Qed.

Lemma cospan_left_1_id :
  to (@unit_left FinSetCospan FinSetCospan_StrictMonoidal 1) ≈[FinSetCospan] @id FinSetCospan 1.
Proof.
  exact (@strict_unit_left_to FinSetCospan FinSetCospan_StrictMonoidal 1).
Qed.
Lemma cospan_right_1_id :
  to (@unit_right FinSetCospan FinSetCospan_StrictMonoidal 1) ≈[FinSetCospan] @id FinSetCospan 1.
Proof.
  pose proof (@strict_unit_right_to FinSetCospan FinSetCospan_StrictMonoidal 1) as H.
  cbn [strict_unit_right_obj FinSetCospan_StrictMonoidal] in H.
  rewrite (UIP_dec Nat.eq_dec (Nat.add_0_r 1) eq_refl) in H.
  exact H.
Qed.

Lemma FrobVal_sound : @ESound FrobSMT FinSetCospan_PROP FrobVal.
Proof.
  intros m n s t H; apply heq_elim; destruct H; apply heq_intro;
    cbn [interp tm_mu tm_eta tm_delta tm_epsilon tm_one tm_swap FrobVal].
  all: unfold prop_tensor_hom, prop_braid.
  all: cbn [id_cast strict_braid MP MB transport_braid].
  all: try (rewrite !id_left, !id_right).
  - pose proof (@cospan_mu_assoc FinSet FinSet_Cocartesian FinSet_HasPushouts 1) as H.
    assert (A : @cospan_equiv FinSet 3 3
      (@mor_as_cospan FinSet 3 3 (to (@coprod_assoc FinSet FinSet_Cocartesian 1 1 1)))
      (@cospan_id FinSet 3)).
    { exact cospan_assoc_111_id. }
    setoid_rewrite A in H.
    eapply cospan_equiv_trans; [exact H|apply cospan_id_right].
  - eapply cospan_equiv_trans.
    + exact (@cospan_mu_unit_left FinSet FinSet_Cocartesian FinSet_Initial FinSet_HasPushouts 1).
    + exact cospan_left_1_id.
  - exact (@cospan_mu_commutative FinSet FinSet_Cocartesian FinSet_HasPushouts 1).
  - pose proof (@cospan_delta_coassoc FinSet FinSet_Cocartesian FinSet_HasPushouts 1) as H.
    assert (A : @cospan_equiv FinSet 3 3
      (@mor_as_cospan FinSet 3 3 (from (@coprod_assoc FinSet FinSet_Cocartesian 1 1 1)))
      (@cospan_id FinSet 3)).
    { exact cospan_assoc_111_from_id. }
    setoid_rewrite A in H.
    setoid_rewrite (@cospan_id_left FinSet FinSet_HasPushouts) in H.
    exact H.
  - eapply cospan_equiv_trans.
    + exact (@cospan_delta_counit_left FinSet FinSet_Cocartesian FinSet_Initial FinSet_HasPushouts 1).
    + exact cospan_left_1_from_id.
  - exact (@cospan_delta_cocommutative FinSet FinSet_Cocartesian FinSet_HasPushouts 1).
  - pose proof (@cospan_frob_law_left FinSet FinSet_Cocartesian FinSet_HasPushouts 1) as H.
    assert (A : @cospan_equiv FinSet 3 3
      (@mor_as_cospan FinSet 3 3 (from (@coprod_assoc FinSet FinSet_Cocartesian 1 1 1)))
      (@cospan_id FinSet 3)).
    { exact cospan_assoc_111_from_id. }
    setoid_rewrite A in H.
    setoid_rewrite (@cospan_id_left FinSet FinSet_HasPushouts) in H.
    symmetry; exact H.
  - pose proof (@cospan_frob_law_right FinSet FinSet_Cocartesian FinSet_HasPushouts 1) as H.
    assert (A : @cospan_equiv FinSet 3 3
      (@mor_as_cospan FinSet 3 3 (to (@coprod_assoc FinSet FinSet_Cocartesian 1 1 1)))
      (@cospan_id FinSet 3)).
    { exact cospan_assoc_111_id. }
    setoid_rewrite A in H.
    setoid_rewrite (@cospan_id_left FinSet FinSet_HasPushouts) in H.
    symmetry; exact H.
  - exact (@cospan_mu_delta_id FinSet FinSet_Cocartesian FinSet_HasPushouts 1).
Qed.


Definition FrobInterp :=
  @PresentedInterp FrobSMT FinSetCospan_PROP FinSetCospan_HomEqProp FinSetCospan_ObjDecEq FrobVal FrobVal_sound.
Definition FrobInterp_Strong :=
  @PresentedInterp_Monoidal FrobSMT FinSetCospan_PROP FinSetCospan_HomEqProp FinSetCospan_ObjDecEq FrobVal FrobVal_sound.
Definition FrobInterp_Symmetric : @SymmetricMonoidalFunctor
  (PresentedCat FrobSMT) FinSetCospan (Presented_Symmetric FrobSMT) FinSetCospan_Symmetric FrobInterp.
Proof.
  refine (@Build_BraidedMonoidalFunctor
    (PresentedCat FrobSMT) FinSetCospan
    (@symmetric_is_braided _ (Presented_Symmetric FrobSMT))
    (@symmetric_is_braided _ FinSetCospan_Symmetric)
    FrobInterp FrobInterp_Strong _).
  intros x y.
  exact (@PresentedInterp_SymmetricStrict FrobSMT FinSetCospan_PROP FinSetCospan_HomEqProp FinSetCospan_ObjDecEq FrobVal FrobVal_sound x y).
Defined.
