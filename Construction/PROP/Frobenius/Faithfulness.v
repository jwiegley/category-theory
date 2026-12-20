Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Functor.Bifunctor.
Require Import Category.Structure.Monoidal.
Require Import Category.Functor.Structure.Monoidal.Equivalence.
Require Import Category.Construction.PROP.Term.
Require Import Category.Construction.PROP.Frobenius.Presentation.
Require Import Category.Construction.PROP.Frobenius.Interpretation.
Require Import Category.Construction.PROP.Frobenius.Algebra.
Require Import Category.Construction.PROP.Frobenius.Fullness.
Require Import Category.Construction.PROP.Frobenius.SpiderImage.
Require Import Category.Construction.PROP.Frobenius.RoutingLaws.
Require Import Category.Construction.PROP.Frobenius.Equivalence.
Require Import Category.Instance.FinSet.Cospan.Operad.
Require Import Category.Construction.PROP.Frobenius.Relabel.
Require Import Category.Construction.PROP.Frobenius.Braid.
Require Import Category.Construction.PROP.Frobenius.Interchange.
Local Open Scope nat_scope.

(** * Seven Sketches, Theorem 6.58

    Every presented term is the routing of the two legs of its finite
    cospan. This uses the factorization of spans by successive attachment,
    not an identification of arbitrary terms with connected spiders. *)
Theorem presented_cospan_retraction {m n : nat} (t : Term FrobSig m n) :
  presented_cospan (fmap[FrobInterp] t) ≈[FP] t.
Proof.
  induction t as [m|m n|m n p g IHg f IHf|m n p q f IHf g IHg|m n g].
  - exact (presented_cospan_id m).
  - exact (presented_cospan_braid m n).
  - eapply transitivity.
    + exact (presented_cospan_compose (fmap[FrobInterp] g) (fmap[FrobInterp] f)).
    + exact (@compose_respects FP m n p _ _ IHg _ _ IHf).
  - eapply transitivity.
    + apply presented_cospan_respects; exact (FrobInterp_tensor f g).
    + eapply transitivity; [exact (presented_cospan_tensor (fmap[FrobInterp] f) (fmap[FrobInterp] g))|].
      exact (@bimap_respects _ _ _ (@tensor FP FPM) m n p q _ _ IHf _ _ IHg).
  - exact (presented_cospan_generator g).
Qed.

Theorem FrobInterp_Faithful : @Faithful FP FinSetCospan FrobInterp.
Proof.
  constructor; intros m n f g H.
  transitivity (presented_cospan (fmap[FrobInterp] f)).
  - symmetry; exact (presented_cospan_retraction f).
  - transitivity (presented_cospan (fmap[FrobInterp] g)).
    + exact (presented_cospan_respects _ _ H).
    + exact (presented_cospan_retraction g).
Qed.

Definition frobenius_prop_equiv_cospan_finset :
  @SymmetricMonoidalEquivalence FP FinSetCospan FPS FinSetCospan_Symmetric FrobInterp :=
  FrobInterp_equivalence_from_faithful FrobInterp_Faithful.
