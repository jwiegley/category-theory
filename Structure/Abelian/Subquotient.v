Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Morphisms.
Require Import Category.Theory.Subobject.
Require Import Category.Theory.Subobject.Quotient.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Equalizer.Fork.
Require Import Category.Structure.Coequalizer.
Require Import Category.Structure.Kernel.
Require Import Category.Structure.Additive.
Require Import Category.Structure.Abelian.
Require Import Category.Structure.Abelian.Image.
Require Import Category.Structure.Abelian.Exact.

(** * Subquotients (Mac Lane, CWM, VIII.3, Exercise 6)

    For subobjects U ≤ V of B, divide V by the inclusion of U in V.
    For quotient objects Q ≤ R of B the intervening arrow goes from
    R to Q; the dual construction takes its kernel. *)

Section Subquotients.
Context {C : Category} {Z : @ZeroObject C} {CK : @HasCokernels C Z}.
Context {b : C} {u v : SubObj b} (le : sub_le u v).

Definition subquotient : C := `1 (cokernel (`1 le)).
Definition subquotient_proj : sub_dom v ~> subquotient := `1 (`2 (cokernel (`1 le))).
Definition subquotient_is : IsCokernel (`1 le) subquotient_proj := `2 (`2 (cokernel (`1 le))).
Definition subquotient_quotient : QuotObj (sub_dom v) :=
  mk_quot subquotient_proj (cokernel_epic subquotient_is).

(** Any other cokernel of the intervening mono is the same quotient
    object of V: the comparison carries one projection to the other. *)
Definition subquotient_compare {q : C} (e : sub_dom v ~> q)
  (E : IsCokernel (`1 le) e) :
  { t : subquotient ≅ q & to t ∘ subquotient_proj ≈ e }.
Proof.
  pose (q' := mk_quot e (cokernel_epic E)).
  apply (fst (quot_equiv_iff_iso subquotient_quotient q')).
  apply (snd (quot_equiv_iff_mutual subquotient_quotient q')); split.
  - pose (D := cokernel_desc E _ (cokernel_comp_zero subquotient_is)).
    exists (unique_obj D); exact (unique_property D).
  - pose (D := cokernel_desc subquotient_is _ (cokernel_comp_zero E)).
    exists (unique_obj D); exact (unique_property D).
Defined.
End Subquotients.

Section DualSubquotients.
Context {C : Category} {Z : @ZeroObject C} {K : @HasKernels C Z}.
Context {b : C} {q r : QuotObj b} (le : quot_le q r).

Definition dual_subquotient : C := `1 (kernel ((`1 le) : quot_cod r ~{C}~> quot_cod q)).
Definition dual_subquotient_incl : dual_subquotient ~> quot_cod r :=
  `1 (`2 (kernel ((`1 le) : quot_cod r ~{C}~> quot_cod q))).
Definition dual_subquotient_is : IsKernel ((`1 le) : quot_cod r ~{C}~> quot_cod q)
    dual_subquotient_incl := `2 (`2 (kernel ((`1 le) : quot_cod r ~{C}~> quot_cod q))).
Definition dual_subquotient_subobject : SubObj (quot_cod r) :=
  {| sub_mono := dual_subquotient_incl; sub_is_monic := kernel_monic dual_subquotient_is |}.
End DualSubquotients.

Section Comparison.
Context {C : Category} `{A : @Abelian C}.

(** A kernel and a cokernel of the same map need not be the chosen
    representatives. Exactness supplies the comparisons with their legs. *)
Definition kernel_cokernel_comparison {u x y v : C} (i : u ~> x)
  (p : x ~> y) (e : y ~> v) (K : IsKernel p i) (Q : IsCokernel p e) :
  { t : abelian_coker_obj i ≅ abelian_kernel_obj e &
    (abelian_kernel e ∘ to t) ∘ abelian_coker i ≈ p }.
Proof.
  destruct (snd (short_left_exact_iff_kernel i p) K) as [_ L].
  destruct (snd (short_right_exact_iff_cokernel p e) Q) as [R _].
  destruct (fst (quot_equiv_iff_iso _ _) (fst (exact_at_quotients i p) L)) as [a Ha].
  destruct R as [b Hb].
  change (to a ∘ abelian_coker i ≈ abelian_coimage p) in Ha.
  change (abelian_kernel e ∘ to b ≈ abelian_image p) in Hb.
  exists (iso_compose b (iso_compose (abelian_coimage_image_iso p) a)).
  change ((abelian_kernel e ∘ (to b ∘ (to (abelian_coimage_image_iso p) ∘ to a))) ∘
    abelian_coker i ≈ p).
  rewrite (comp_assoc (abelian_kernel e) (to b) _), Hb.
  transitivity (((abelian_image p ∘ to (abelian_coimage_image_iso p)) ∘ to a) ∘ abelian_coker i).
  - apply compose_respects; [apply comp_assoc | reflexivity].
  - transitivity ((abelian_image p ∘ to (abelian_coimage_image_iso p)) ∘
                  (to a ∘ abelian_coker i)); [apply comp_assoc_sym |].
    etransitivity; [apply compose_respects; [reflexivity | exact Ha] |].
    apply abelian_coimage_image_factorization.
Defined.

Context {a b c : C} (f : a ~> b) (g : b ~> c) (H : g ∘ f ≈ zero_mor).
Local Abbreviation I := (image_le_kernel_of_zero f g H).
Local Abbreviation D := (coimage_le_coker_of_zero f g H).
Local Abbreviation p := (abelian_coker f ∘ abelian_kernel g).

(** Inside ker(g), the kernel of the composite to coker(f) is im(f). *)
Lemma subquotient_composite_kernel : IsKernel p (`1 I).
Proof.
  pose proof (`2 I) as T.
  change (abelian_kernel g ∘ `1 I ≈ abelian_image f) in T.
  pose proof (kernel_monic (abelian_kernel_is g)) as M.
  unshelve refine {| fork_eq := _ |}.
  - transitivity (abelian_coker f ∘ (abelian_kernel g ∘ `1 I)); [apply comp_assoc_sym |].
    transitivity (abelian_coker f ∘ abelian_image f).
    + apply compose_respects; [reflexivity | exact T].
    + etransitivity; [exact (kernel_comp_zero (abelian_image_is f)) |].
      symmetry; apply zero_mor_right.
  - intros z h E. rewrite zero_mor_right, <- comp_assoc in E.
    pose proof (kernel_desc (abelian_image_is f) (abelian_kernel g ∘ h) E) as F.
    refine {| unique_obj := unique_obj F |}.
    + apply (@monic C _ _ (abelian_kernel g) M).
      rewrite comp_assoc, T. exact (unique_property F).
    + intros v Hv. apply (uniqueness F).
      rewrite <- T, <- comp_assoc, Hv. reflexivity.
Defined.

(** Dually, the cokernel of that composite is the map from coker(f)
    to coim(g). *)
Lemma subquotient_composite_cokernel :
  IsCokernel p ((`1 D) : abelian_coker_obj f ~{C}~> abelian_coimage_obj g).
Proof.
  pose proof (`2 D) as T.
  change ((`1 D) ∘[C] abelian_coker f ≈[C] abelian_coimage g) in T.
  pose proof (cokernel_epic (abelian_coker_is f)) as Epi.
  unshelve refine {| cofork := _ |}.
  - transitivity (((`1 D) ∘[C] abelian_coker f) ∘ abelian_kernel g); [apply comp_assoc |].
    transitivity (abelian_coimage g ∘ abelian_kernel g).
    + apply compose_respects; [exact T | reflexivity].
    + etransitivity; [exact (cokernel_comp_zero (abelian_coimage_is g)) |].
      symmetry; apply zero_mor_left.
  - intros z h E. rewrite zero_mor_left, comp_assoc in E.
    pose proof (cokernel_desc (abelian_coimage_is g) (h ∘ abelian_coker f) E) as F.
    refine {| unique_obj := unique_obj F |}.
    + apply (@epic C _ _ (abelian_coker f) Epi).
      rewrite <- comp_assoc, T. exact (unique_property F).
    + intros v Hv. apply (uniqueness F).
      rewrite <- T, comp_assoc, Hv. reflexivity.
Defined.

Definition subquotient_iso : subquotient I ≅ dual_subquotient D :=
  `1 (kernel_cokernel_comparison (`1 I) p (`1 D)
    subquotient_composite_kernel subquotient_composite_cokernel).

Lemma subquotient_iso_comm :
  (dual_subquotient_incl D ∘ to subquotient_iso) ∘ subquotient_proj I ≈ p.
Proof.
  exact (`2 (kernel_cokernel_comparison (`1 I) p (`1 D)
    subquotient_composite_kernel subquotient_composite_cokernel)).
Qed.
End Comparison.
