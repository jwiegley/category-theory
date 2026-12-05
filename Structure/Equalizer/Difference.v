Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Structure.AbCategory.
Require Import Category.Structure.Preadditive.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Equalizer.Fork.
Require Import Category.Structure.Coequalizer.
Require Import Category.Structure.Kernel.

(** * Equalizers as kernels of differences (Mac Lane, CWM, VIII.1)

    A map into the common domain equalizes two arrows precisely when
    their difference kills it. Hence the fork for either universal
    property serves for the other, with the same leg and the same
    factorization. Postcomposition gives the dual statement.

    The subtraction uses only abelian hom-groups. The zero object
    enters when comparing with the library's [IsKernel]/[IsCokernel];
    no biproduct is needed. Under [Additive_AbEnriched] the difference
    below computes to [Structure.Additive.psub]. *)

Section Difference.
Context {C : Category} {A : AbEnriched C}.

Definition ab_difference {x y : C} (f g : x ~> y) : x ~> y :=
  padd f (abneg g).

#[export] Instance ab_difference_respects {x y : C} :
  Proper (equiv ==> equiv ==> equiv) (@ab_difference x y).
Proof. intros f f' Hf g g' Hg; unfold ab_difference; now rewrite Hf, Hg. Qed.

Lemma ab_difference_zero_iff {x y : C} (f g : x ~> y) :
  ab_difference f g ≈ pzero ↔ f ≈ g.
Proof.
  split.
  - intro H. transitivity (padd (ab_difference f g) g).
    + unfold ab_difference. rewrite padd_assoc, (padd_comm (abneg g) g).
      now rewrite padd_abneg, padd_zero_right.
    + rewrite H. apply padd_zero_left.
  - intro H. unfold ab_difference; rewrite H; apply padd_abneg.
Qed.

Lemma ab_difference_precompose {x y z : C} (f g : y ~> z) (h : x ~> y) :
  ab_difference f g ∘ h ≈ ab_difference (f ∘ h) (g ∘ h).
Proof. unfold ab_difference. now rewrite compose_padd_right, compose_abneg_right. Qed.

Lemma ab_difference_postcompose {x y z : C} (h : y ~> z) (f g : x ~> y) :
  h ∘ ab_difference f g ≈ ab_difference (h ∘ f) (h ∘ g).
Proof. unfold ab_difference. now rewrite compose_padd_left, compose_abneg_left. Qed.

Context {Z : @ZeroObject C}.

Lemma difference_fork_iff {x y z : C} (f g : x ~> y) (h : z ~> x) :
  ab_difference f g ∘ h ≈ zero_mor ∘ h ↔ f ∘ h ≈ g ∘ h.
Proof.
  pose proof (ab_difference_precompose f g h) as D.
  assert (O : zero_mor ∘ h ≈ @pzero C _ z y).
  { rewrite zero_mor_right. symmetry; apply pzero_zero_mor. }
  split; intro H.
  - apply (fst (ab_difference_zero_iff _ _)). now rewrite <- D, <- O.
  - rewrite D, O. exact (snd (ab_difference_zero_iff _ _) H).
Qed.

Lemma difference_cofork_iff {x y z : C} (f g : x ~> y) (h : y ~> z) :
  h ∘ ab_difference f g ≈ h ∘ zero_mor ↔ h ∘ f ≈ h ∘ g.
Proof.
  pose proof (ab_difference_postcompose h f g) as D.
  assert (O : h ∘ zero_mor ≈ @pzero C _ x z).
  { rewrite zero_mor_left. symmetry; apply pzero_zero_mor. }
  split; intro H.
  - apply (fst (ab_difference_zero_iff _ _)). now rewrite <- D, <- O.
  - rewrite D, O. exact (snd (ab_difference_zero_iff _ _) H).
Qed.

Definition equalizer_iff_kernel_sub {x y k : C} (f g : x ~> y) (i : k ~> x) :
  IsEqualizer f g k i ↔ IsKernel (ab_difference f g) i.
Proof.
  split; intro E; constructor.
  - exact (snd (difference_fork_iff f g i) (fork_eq E)).
  - intros z h H. exact (eq_desc E h (fst (difference_fork_iff f g h) H)).
  - exact (fst (difference_fork_iff f g i) (fork_eq E)).
  - intros z h H. exact (eq_desc E h (snd (difference_fork_iff f g h) H)).
Defined.

Definition coequalizer_iff_cokernel_sub {x y q : C} (f g : x ~> y) (e : y ~> q) :
  IsCoequalizer f g q e ↔ IsCokernel (ab_difference f g) e.
Proof.
  split; intro E; constructor.
  - exact (snd (difference_cofork_iff f g e) (cofork E)).
  - intros z h H. exact (coeq_desc E h (fst (difference_cofork_iff f g h) H)).
  - exact (fst (difference_cofork_iff f g e) (cofork E)).
  - intros z h H. exact (coeq_desc E h (snd (difference_cofork_iff f g h) H)).
Defined.

(** These named choices retain the vertex and leg of the supplied
    kernel or cokernel; they do not override other limit choices. *)
Definition equalizers_from_kernels (K : @HasKernels C Z) : HasEqualizers C.
Proof using A C Z.
  constructor; intros x y f g.
  destruct (@kernel C Z K x y (ab_difference f g)) as [k [i E]].
  exists k, i. exact (snd (equalizer_iff_kernel_sub f g i) E).
Defined.

Definition coequalizers_from_cokernels (K : @HasCokernels C Z) : HasCoequalizers C.
Proof using A C Z.
  constructor; intros x y f g.
  destruct (@cokernel C Z K x y (ab_difference f g)) as [q [e E]].
  exists q, e. exact (snd (coequalizer_iff_cokernel_sub f g e) E).
Defined.

End Difference.
