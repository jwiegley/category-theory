Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Equivalence.
Require Import Category.Theory.Equivalence.FullFaithful.
Require Import Category.Functor.Structure.Monoidal.Equivalence.
Require Import Category.Construction.PROP.Frobenius.Presentation.
Require Import Category.Construction.PROP.Frobenius.Interpretation.
Require Import Category.Construction.PROP.Frobenius.Algebra.
Require Import Category.Construction.PROP.Frobenius.Fullness.
Require Import Category.Instance.FinSet.Cospan.Operad.
Require Import Category.Instance.FinSet.Cospan.PROP.
Local Open Scope nat_scope.

(** * The equivalence reduces to fullness and faithfulness *)

(* The interpretation is literally identity on objects, so the split
   essential-surjectivity witness is canonical.  The remaining statement
   is explicitly conditional on fullness and faithfulness; its construction
   supplies the quasi-inverse and its symmetric monoidal structure using
   the general transfer theorem, without any extra coherence hypotheses.
   [FrobInterp_Full] supplies fullness constructively; only faithfulness
   remains as a hypothesis in [FrobInterp_equivalence_from_faithful]. *)

Definition FrobInterp_eso : @EssentiallySurjective FP FinSetCospan FrobInterp.
Proof.
  exact (@Build_EssentiallySurjective FP FinSetCospan FrobInterp (fun n => n)
     (fun n => @iso_id FinSetCospan n)).
Defined.
Definition FrobInterp_equivalence_from_full_faithful
  (Hfull : @Full FP FinSetCospan FrobInterp)
  (Hfaith : @Faithful FP FinSetCospan FrobInterp) :
  @SymmetricMonoidalEquivalence FP FinSetCospan FPS FinSetCospan_Symmetric FrobInterp :=
  {| sme_functor := FrobInterp_Symmetric;
     sme_equivalence := @FF_ESO_Equivalence FP FinSetCospan FrobInterp Hfull Hfaith FrobInterp_eso |}.

Definition FrobInterp_equivalence_from_faithful
  (Hfaith : @Faithful FP FinSetCospan FrobInterp) :
  @SymmetricMonoidalEquivalence FP FinSetCospan FPS FinSetCospan_Symmetric FrobInterp :=
  FrobInterp_equivalence_from_full_faithful FrobInterp_Full Hfaith.
