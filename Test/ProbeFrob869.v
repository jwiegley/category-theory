Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Vectors.Fin.
Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Construction.Cospan.Category.
Require Import Category.Instance.FinSet.
Require Import Category.Instance.FinSet.Cospan.HomEqProp.
Local Open Scope nat_scope.
(** Two cospans whose boundary forces the non-identity swap on the apex.
    The chosen iso actually computes, rather than only existing abstractly. *)
Definition flip2 (i : Fin.t 2) : Fin.t 2 :=
  Fin.caseS' i (fun _ => Fin.t 2) (Fin.FS Fin.F1) (fun _ => Fin.F1).
Lemma flip2_invol (i : Fin.t 2) : flip2 (flip2 i) = i.
Proof.
  refine (Fin.caseS' i (fun i => flip2 (flip2 i) = i) eq_refl _).
  intro j; refine (Fin.caseS' j (fun j => flip2 (flip2 (Fin.FS j)) = Fin.FS j) eq_refl _).
  intro z; exact (Fin.case0 (fun z => flip2 (flip2 (Fin.FS (Fin.FS z))) = Fin.FS (Fin.FS z)) z).
Qed.
Definition flip2_iso : @Isomorphism FinSet 2 2 :=
  @Build_Isomorphism FinSet 2 2 flip2 flip2 flip2_invol flip2_invol.
Definition e02 : Fin.t 0 -> Fin.t 2 := fun z => Fin.case0 _ z.
Definition leg_id : @CospanArrow FinSet 2 0 := @Build_CospanArrow FinSet 2 0 2 (fun i => i) e02.
Definition leg_swap : @CospanArrow FinSet 2 0 := @Build_CospanArrow FinSet 2 0 2 flip2 e02.
Definition swap_witness : @cospan_equiv FinSet 2 0 leg_id leg_swap.
Proof.
  exists flip2_iso; split.
  - intro i; reflexivity.
  - intro z; exact (Fin.case0 (fun z => flip2 (e02 z) = e02 z) z).
Defined.
Definition swap_chosen : @cospan_equiv FinSet 2 0 leg_id leg_swap :=
  fscospan_prop_elim leg_id leg_swap (fscospan_prop_intro leg_id leg_swap swap_witness).
Lemma swap_chosen_f1 : to (projT1 swap_chosen) Fin.F1 = Fin.FS Fin.F1.
Proof. vm_compute; reflexivity. Qed.

(** An empty apex and a one-point apex are inequivalent even with empty
    boundaries.  The latter is the scalar contributed by an isolated point. *)
Definition fscospan_empty0 : @CospanArrow FinSet 0 0 := @cospan_id FinSet 0.
Definition fscospan_empty_map1 : Fin.t 0 -> Fin.t 1 := fun i => Fin.case0 _ i.
Definition fscospan_empty1 : @CospanArrow FinSet 0 0 :=
  @Build_CospanArrow FinSet 0 0 1 fscospan_empty_map1 fscospan_empty_map1.
Lemma fscospan_empty_distinct : fscospan_prop_eq fscospan_empty0 fscospan_empty1 -> False.
Proof.
  intros [p Hp]. destruct p as [f g].
  exact (Fin.case0 (fun _ => False) g).
Qed.

(** On the one-object additive integer category, both functors are Id and
    both forward comparisons are 0. The original unit is 0 but the counit
    is 1, so the two given cells cannot satisfy the triangle identities. *)
Require Import Stdlib.ZArith.ZArith.
Require Import Stdlib.micromega.Lia.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Equivalence.
Require Import Category.Structure.Monoidal.Braided.
Require Import Category.Structure.Monoidal.Symmetric.
Require Import Category.Functor.Structure.Monoidal.
Require Import Category.Functor.Structure.Monoidal.Braided.
Require Import Category.Test.ProbeSpider867.
Require Import Category.Functor.Structure.Monoidal.Equivalence.

Module AdditiveInverseProbe.

Definition ZBraided : @BraidedMonoidal SpiderZC.
Proof.
  refine (@Build_BraidedMonoidal SpiderZC SpiderZMonoidal (fun _ _ => 0%Z) _ _ _).
  - intros [] [] f [] [] g; simpl; lia.
  - intros [] [] []; reflexivity.
  - intros [] [] []; reflexivity.
Defined.

#[local] Instance ZSymmetric : @SymmetricMonoidal SpiderZC.
Proof.
  refine (@Build_SymmetricMonoidal SpiderZC ZBraided _); intros [] []; reflexivity.
Defined.

Definition one_iso (x : SpiderZC) : x ≅ x.
Proof.
  refine (@Build_Isomorphism SpiderZC x x 1%Z (-1)%Z _ _); reflexivity.
Defined.

Definition shifted : EquivalenceOfCategories (Id[SpiderZC]).
Proof.
  refine (@Build_EquivalenceOfCategories SpiderZC SpiderZC Id[SpiderZC] Id[SpiderZC] _ _).
  - exists one_iso; intros [] [] f; cbn -[Z.add] in *; lia.
  - exists (fun x => @iso_id SpiderZC x); intros [] [] f; simpl; lia.
Defined.

Definition forward : SymmetricMonoidalEquivalence (Id[SpiderZC]) :=
  {| sme_functor := Id_BraidedMonoidalFunctor; sme_equivalence := shifted |}.

Definition derived : SymmetricMonoidalFunctor (Id[SpiderZC]) :=
  sme_quasi_inverse forward.

Example original_cells :
  (to (@equivalence_unit_at _ _ _ shifted ttt) ≈ 0%Z) ∧
  (to (@equivalence_counit_at _ _ _ shifted ttt) ≈ 1%Z).
Proof. split; reflexivity. Qed.

Example forward_comparisons :
  (to (@pure_iso _ _ _ _ _ (sme_functor forward)) ≈ 0%Z) ∧
  (to (@ap_iso _ _ _ _ _ (sme_functor forward) ttt ttt) ≈ 0%Z).
Proof. split; reflexivity. Qed.

Example original_triangle_not_valid :
  (to (@equivalence_counit_at _ _ _ shifted ttt)
   ∘ fmap[Id[SpiderZC]] (to (@equivalence_unit_at _ _ _ shifted ttt))
   ≈ @id SpiderZC ttt) → False.
Proof. discriminate. Qed.

(* Monoidality of this counit reads 1 + pure = 0, 1 + ap = 1 + 1.
   Check the actual projected comparison maps, not only those equations. *)
Example inverse_pure_minus_one :
  to (@pure_iso _ _ _ _ _ derived) ≈ (-1)%Z.
Proof. reflexivity. Qed.

Example inverse_tensor_one :
  to (@ap_iso _ _ _ _ _ derived ttt ttt) ≈ 1%Z.
Proof. reflexivity. Qed.


End AdditiveInverseProbe.

Require Import Category.Construction.PROP.Term.
Require Import Category.Construction.PROP.Presentation.
Require Import Category.Construction.PROP.Frobenius.Presentation.
Require Import Category.Construction.PROP.Frobenius.Interpretation.
Local Open Scope nat_scope.
Definition loop_term : Term FrobSig 0 0 := T_comp tm_epsilon tm_eta.
Lemma loop_not_id : @TermEqW FrobSMT 0 0 loop_term (T_id 0) -> False.
Proof.
  intro H.
  pose proof (@fmap_respects _ _ FrobInterp 0 0 loop_term (T_id 0) H) as E.
  change (@cospan_equiv Category.Instance.FinSet.FinSet 0 0 (fmap[FrobInterp] loop_term) (fmap[FrobInterp] (T_id 0))) in E.
  destruct E as [phi Hphi].
  pose (bad := to phi).
  cbn in bad.
  exact (Fin.case0 (fun _ => False) (bad Fin.F1)).
Qed.



Require Import Category.Construction.Quotient.
Require Import Category.Construction.PROP.Frobenius.Algebra.
Require Import Category.Construction.PROP.Frobenius.SpiderImage.
Local Open Scope nat_scope.

(** Check the public theorem with no alias for the apex or either leg. *)
Example spider_image_explicit (m n : nat) :
  @cospan_equiv FinSet m n
    (fmap[FrobInterp] (@hom_cast FP _ _ m n (presented_power_arity m)
      (presented_power_arity n) (presented_spider m n)))
    (@Build_CospanArrow FinSet m n 1 (fun _ => Fin.F1) (fun _ => Fin.F1)).
Proof. exact (FrobInterp_presented_spider m n). Qed.


Require Import Category.Instance.FinSet.Cospan.Operad.
Require Import Category.Construction.PROP.Frobenius.Fullness.
Local Open Scope nat_scope.

Example forward_as_legs {m n} (f : Fin.t m -> Fin.t n) :
  @cospan_equiv FinSet m n (fmap[FrobInterp] (presented_forward f))
    (@Build_CospanArrow FinSet m n n f (fun i => i)).
Proof. exact (FrobInterp_forward f). Qed.

Example backward_as_legs {m n} (f : Fin.t m -> Fin.t n) :
  @cospan_equiv FinSet n m (fmap[FrobInterp] (presented_backward f))
    (@Build_CospanArrow FinSet n m n (fun i => i) f).
Proof. exact (FrobInterp_backward f). Qed.

Example chosen_section {m n a} (f : Fin.t m -> Fin.t a) (g : Fin.t n -> Fin.t a) :
  @cospan_equiv FinSet m n (fmap[FrobInterp]
    (presented_backward g ∘[FP] presented_forward f))
    (@Build_CospanArrow FinSet m n a f g).
Proof. exact (FrobInterp_presented_cospan (@Build_CospanArrow FinSet m n a f g)). Qed.

Example empty_boundary (a : nat) :
  @cospan_equiv FinSet 0 0
    (fmap[FrobInterp] (presented_cospan (@Build_CospanArrow FinSet 0 0 a
       (fun i => Fin.case0 (fun _ => Fin.t a) i) (fun i => Fin.case0 (fun _ => Fin.t a) i))))
    (@Build_CospanArrow FinSet 0 0 a
       (fun i => Fin.case0 (fun _ => Fin.t a) i) (fun i => Fin.case0 (fun _ => Fin.t a) i)).
Proof. apply FrobInterp_presented_cospan. Qed.


Require Import Category.Functor.Bifunctor.
Require Import Category.Structure.Monoidal.
Require Import Category.Construction.Cospan.Hypergraph.
Require Import Category.Construction.PROP.Frobenius.RoutingLaws.
Local Open Scope nat_scope.

Example retraction_id (n : nat) :
  presented_cospan (fmap[FrobInterp] (@id FP n)) ≈[FP] @id FP n.
Proof. exact (presented_cospan_id n). Qed.
Example retraction_mu : presented_cospan (fmap[FrobInterp] tm_mu) ≈[FP] tm_mu.
Proof. exact (presented_cospan_generator FG_mu). Qed.
Example retraction_delta : presented_cospan (fmap[FrobInterp] tm_delta) ≈[FP] tm_delta.
Proof. exact (presented_cospan_generator FG_delta). Qed.
Example retraction_eta : presented_cospan (fmap[FrobInterp] tm_eta) ≈[FP] tm_eta.
Proof. exact (presented_cospan_generator FG_eta). Qed.
Example retraction_epsilon : presented_cospan (fmap[FrobInterp] tm_epsilon) ≈[FP] tm_epsilon.
Proof. exact (presented_cospan_generator FG_epsilon). Qed.


Require Import Category.Construction.PROP.Frobenius.Exercise.

(** Cross-class witnesses mention actual displayed diagrams, not only
    precomputed connectivity lists. *)
Example diagram_four_not_two : ex657_four ≈[FP] ex657_two -> False.
Proof. intro H; rewrite ex657_four_is_one in H; exact (ex657_one_not_two H). Qed.
Example diagram_one_not_five : ex657_one ≈[FP] ex657_five -> False.
Proof. intro H; rewrite <- ex657_three_is_five in H; exact (ex657_one_not_three H). Qed.
Example diagram_two_not_five : ex657_two ≈[FP] ex657_five -> False.
Proof. intro H; rewrite <- ex657_three_is_five in H; exact (ex657_two_not_three H). Qed.

Require Import Category.Construction.PROP.Frobenius.Sequential.
Require Import Category.Construction.PROP.Frobenius.Relabel.
Require Import Category.Construction.PROP.Frobenius.Braid.
Local Open Scope nat_scope.

Example sequential_both {a b c : nat} (f : a ~{FinSet}~> b) (g : b ~{FinSet}~> c) :
  (presented_forward (g ∘[FinSet] f) ≈[FP] presented_forward g ∘[FP] presented_forward f) ∧
  (presented_backward (g ∘[FinSet] f) ≈[FP] presented_backward f ∘[FP] presented_backward g).
Proof. split; [exact (presented_forward_comp f g)|exact (presented_backward_comp f g)]. Qed.

Example section_proper {m n : nat} :
  Proper (equiv ==> equiv) (@presented_cospan m n).
Proof. exact (@presented_cospan_respects m n). Qed.

Example relabel_both_legs {m n a b : nat} (f : Fin.t m -> Fin.t a)
    (g : Fin.t n -> Fin.t a) (i : @Isomorphism FinSet a b) :
  presented_cospan (@Build_CospanArrow FinSet m n b (fun x => to i (f x)) (fun x => to i (g x)))
    ≈[FP] presented_cospan (@Build_CospanArrow FinSet m n a f g).
Proof. exact (presented_cospan_relabel f g i). Qed.

Example retract_braid (m n : nat) :
  presented_cospan (fmap[FrobInterp] (@T_braid FrobSig m n)) ≈[FP] @T_braid FrobSig m n.
Proof. exact (presented_cospan_braid m n). Qed.


Require Import Category.Structure.Pushout.
Require Import Category.Instance.FinSet.Pushout.
Require Import Category.Construction.PROP.Frobenius.Interchange.
Require Import Category.Construction.PROP.Frobenius.Faithfulness.
Local Open Scope nat_scope.

Example check_pushout {k a b : nat} (f : k ~{FinSet}~> a) (g : k ~{FinSet}~> b) :
  presented_forward g ∘[FP] presented_backward f ≈[FP]
  presented_backward (pushout_in2 (pushout f g)) ∘[FP]
  presented_forward (pushout_in1 (pushout f g)).
Proof. exact (presented_pushout_interchange f g). Qed.

Example check_retraction {m n : nat} (f : m ~{FP}~> n) :
  presented_cospan (fmap[FrobInterp] f) ≈[FP] f.
Proof. exact (presented_cospan_retraction f). Qed.

Example check_reflection {m n : nat} (f g : m ~{FP}~> n)
  (H : fmap[FrobInterp] f ≈[FinSetCospan] fmap[FrobInterp] g) : f ≈[FP] g.
Proof. exact (@fmap_inj FP FinSetCospan FrobInterp FrobInterp_Faithful m n f g H). Qed.

Definition check_inverse_symmetric :
  @SymmetricMonoidalFunctor FinSetCospan FP FinSetCospan_Symmetric FPS
    (@quasi_inverse FP FinSetCospan FrobInterp
       (sme_equivalence frobenius_prop_equiv_cospan_finset)) :=
  sme_quasi_inverse frobenius_prop_equiv_cospan_finset.
