Require Import Category.Lib.
Require Import Category.Lib.Setoid.Propositional.
Require Import Category.Theory.Category.
Require Import Category.Theory.Morphisms.
Require Import Category.Instance.Sets.
Require Import Category.Instance.CMon.
Require Import Category.Instance.Ab.
Require Import Category.Instance.Ab.Subtract.
Require Import Category.Instance.Ab.Finite.Carrier.
Require Export Category.Instance.Ab.Finite.Structure.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Equalizer.Fork.
Require Import Category.Structure.Coequalizer.
Require Import Category.Structure.Kernel.
Require Import Category.Structure.Kernel.Universal.Examples.
Require Import Category.Structure.Abelian.

(** Mac Lane, CWM VIII.3, Exercise 4. The kernel subgroup and quotient
    by the image stay finite. They also test cancellation *within* FinAb:
    no appeal to an abelian structure on the ambient category is needed. *)

(** A map killing the image is well defined on the quotient. The carrier
    has not changed, only its equivalence relation. *)
Definition ab_quotient_desc {A B C : AbObject} (f : AbHom A B)
  (h : AbHom B C) (kill : forall a, h (f a) ≈ cmon_zero C) :
  AbHom (AbQuotient f) C.
Proof.
  unshelve notypeclasses refine (@Build_CMonHom (AbQuotient f) C
    (@Build_SetoidMorphism _ (is_setoid (cmon_setoid (AbQuotient f))) _ _
      (fun b => h b) _) _ _).
  - intros x y E; apply pequiv_to.
    destruct E as [a H]; apply pequiv_to in H; apply pequiv_from.
    rewrite H, cmon_map_plus, kill; apply cmon_plus_zero_r.
  - exact (cmon_map_zero h).
  - exact (cmon_map_plus h).
Defined.

Section FiniteKernels.
Context {X Y : FinAb} (f : X ~{FinAb}~> Y).

Definition finab_kernel_obj : FinAb :=
  (AbKernel (`1 f); ab_kernel_finite (`1 f) (`2 X) (`2 Y)).
Definition finab_kernel : finab_kernel_obj ~{FinAb}~> X :=
  @finab_arrow finab_kernel_obj X (ab_kernel_incl (`1 f)).

Definition finab_kernel_is : @IsKernel FinAb FinAb_Zero X Y finab_kernel_obj f finab_kernel.
Proof.
  constructor.
  - exact (fork_eq (ab_kernel_IsKernel (`1 f))).
  - intros Z h H; exact (@finab_unique Z finab_kernel_obj _
      (eq_desc (ab_kernel_IsKernel (`1 f)) (`1 h) H)).
Defined.

Definition finab_coker_obj : FinAb :=
  (AbQuotient (`1 f); ab_quotient_finite (`1 f) (`2 X) (`2 Y)).
Definition finab_coker : Y ~{FinAb}~> finab_coker_obj :=
  @finab_arrow Y finab_coker_obj (ab_quot_proj (`1 f)).

Definition finab_coker_is : @IsCokernel FinAb FinAb_Zero X Y finab_coker_obj f finab_coker.
Proof.
  constructor.
  - intro a; exists a; apply pequiv_from; symmetry; apply cmon_plus_zero_l.
  - intros Z h H.
    assert (kill : forall a, (`1 h) ((`1 f) a) ≈ cmon_zero (`1 Z)).
    { intro a; etransitivity; [ exact (H a) | apply cmon_map_zero ]. }
    refine {| unique_obj := @finab_arrow finab_coker_obj Z
        (ab_quotient_desc (`1 f) (`1 h) kill) |}.
    + intro b; reflexivity.
    + intros v Hv b; symmetry; exact (Hv b).
Defined.

(** A finite kernel is an available test object for monicity, even
    though the free group on one generator is not finite. *)
Lemma finab_monic_injective : Monic f -> AbInjective (`1 f).
Proof.
  intros M x y E.
  pose (i := finab_kernel).
  pose (z := @zero_mor FinAb FinAb_Zero finab_kernel_obj X).
  assert (H : f ∘ i ≈ f ∘ z).
  { etransitivity; [ exact (kernel_comp_zero finab_kernel_is) | symmetry; apply zero_mor_left ]. }
  pose proof (@monic FinAb X Y f M finab_kernel_obj i z H) as K.
  destruct (ab_sub_eq_zero_iff (`1 X) x y) as [equal _]; apply equal.
  assert (inK : (`1 f) (ab_sub (`1 X) x y) ≈ cmon_zero (`1 Y)).
  { rewrite ab_map_sub, E; apply ab_sub_self. }
  exact (K (ab_sub (`1 X) x y; inK)).
Qed.

(** The quotient projection vanishes when f is epic. Finite search
    extracts a preimage from equality to the zero coset, without choice. *)
Definition finab_epic_surjective (E : Epic f) : AbSurjective (`1 f).
Proof.
  pose (z := @zero_mor FinAb FinAb_Zero Y finab_coker_obj).
  assert (H : finab_coker ∘ f ≈ z ∘ f).
  { etransitivity; [ exact (cokernel_comp_zero finab_coker_is) | symmetry; apply zero_mor_right ]. }
  pose proof (@epic FinAb X Y f E finab_coker_obj finab_coker z H) as Q.
  intro b; destruct (finite_coset_witness (`1 f) (`2 X) (`2 Y)
    b (cmon_zero (`1 Y)) (Q b)) as [a Ha].
  exists a; symmetry; now rewrite cmon_plus_zero_l in Ha.
Defined.
End FiniteKernels.

(** Lifting through an injection and descending through a surjection.
    The chosen preimages need not preserve group operations: cancellation
    proves that the resulting maps do. *)
Section Lift.
Context {A B D : AbObject} (f : AbHom A B) (h : AbHom D B)
  (inj : AbInjective f)
  (pre : forall d : carrier (cmon_setoid D),
    { a : carrier (cmon_setoid A) & f a ≈ h d }).

Local Definition image_lift : AbHom D A.
Proof using f h inj pre.
  unshelve notypeclasses refine (@Build_CMonHom D A
    (@Build_SetoidMorphism _ _ _ _ (fun d => `1 (pre d)) _) _ _).
  - intros x y E; apply inj; rewrite (`2 (pre x)), (`2 (pre y)); now rewrite E.
  - apply inj; change (f (`1 (pre (cmon_zero D))) ≈ f (cmon_zero A)).
    rewrite (`2 (pre (cmon_zero D))), !cmon_map_zero; reflexivity.
  - intros x y; apply inj.
    change (f (`1 (pre (cmon_plus D x y))) ≈ f (cmon_plus A (`1 (pre x)) (`1 (pre y)))).
    rewrite (`2 (pre (cmon_plus D x y))), !cmon_map_plus.
    now rewrite (`2 (pre x)), (`2 (pre y)).
Defined.
End Lift.

Section Descent.
Context {A B D : AbObject} (f : AbHom A B) (h : AbHom A D)
  (pre : AbSurjective f)
  (resp : forall a a', f a ≈ f a' -> h a ≈ h a').

Local Definition fibre_desc : AbHom B D.
Proof using f h pre resp.
  unshelve notypeclasses refine (@Build_CMonHom B D
    (@Build_SetoidMorphism _ _ _ _ (fun b => h (`1 (pre b))) _) _ _).
  - intros x y E; apply resp; now rewrite (`2 (pre x)), (`2 (pre y)).
  - etransitivity; [ | exact (cmon_map_zero h) ].
    apply resp; now rewrite (`2 (pre _)), cmon_map_zero.
  - intros x y; etransitivity; [ | apply (cmon_map_plus h) ].
    apply resp; rewrite (`2 (pre _)), cmon_map_plus.
    now rewrite (`2 (pre x)), (`2 (pre y)).
Defined.
End Descent.

Section Normality.
Context {X Y : FinAb} (f : X ~{FinAb}~> Y).

Definition finab_monic_normal (M : Monic f) :
  @IsKernel FinAb FinAb_Zero Y (finab_coker_obj f) X (finab_coker f) f.
Proof.
  constructor.
  - etransitivity; [ exact (cokernel_comp_zero (finab_coker_is f)) | symmetry; apply zero_mor_right ].
  - intros D h H.
    assert (pre : forall d : carrier (cmon_setoid (`1 D)),
      { a : carrier (cmon_setoid (`1 X)) & (`1 f) a ≈ (`1 h) d }).
    { intro d; destruct (finite_coset_witness (`1 f) (`2 X) (`2 Y)
        ((`1 h) d) (cmon_zero (`1 Y)) (H d)) as [a Ha].
      exists a; symmetry; now rewrite cmon_plus_zero_l in Ha. }
    pose (u := @finab_arrow D X
      (image_lift (`1 f) (`1 h) (finab_monic_injective f M) pre)).
    assert (factor : f ∘ u ≈ h) by (intro d; exact (`2 (pre d))).
    refine {| unique_obj := u; unique_property := factor |}.
    intros v Hv; apply (@monic _ _ _ f M D).
    etransitivity; [exact factor | symmetry; exact Hv].
Defined.

Definition finab_epic_normal (E : Epic f) :
  @IsCokernel FinAb FinAb_Zero (finab_kernel_obj f) X Y (finab_kernel f) f.
Proof.
  constructor.
  - etransitivity; [ exact (kernel_comp_zero (finab_kernel_is f)) | symmetry; apply zero_mor_left ].
  - intros D h H.
    assert (resp : forall a b, (`1 f) a ≈ (`1 f) b -> (`1 h) a ≈ (`1 h) b).
    { intros a b Eq; destruct (ab_sub_eq_zero_iff (`1 D) ((`1 h) a) ((`1 h) b)) as [cancel _].
      apply cancel; rewrite <- ab_map_sub.
      assert (inK : (`1 f) (ab_sub (`1 X) a b) ≈ cmon_zero (`1 Y))
        by (rewrite ab_map_sub, Eq; apply ab_sub_self).
      etransitivity; [ exact (H (ab_sub (`1 X) a b; inK)) | apply cmon_map_zero ]. }
    pose (pre := finab_epic_surjective f E).
    pose (u := @finab_arrow Y D (fibre_desc (`1 f) (`1 h) pre resp)).
    assert (factor : u ∘ f ≈ h) by (intro a; apply resp; exact (`2 (pre _))).
    refine {| unique_obj := u; unique_property := factor |}.
    intros v Hv; apply (@epic _ _ _ f E D).
    etransitivity; [exact factor | symmetry; exact Hv].
Defined.
End Normality.

#[export] Instance FinAb_Abelian : Abelian FinAb :=
  @Build_Abelian FinAb FinAb_Additive
    (@Build_HasKernels FinAb FinAb_Zero
      (fun _ _ f => (finab_kernel_obj f; (finab_kernel f; finab_kernel_is f))))
    (@Build_HasCokernels FinAb FinAb_Zero
      (fun _ _ f => (finab_coker_obj f; (finab_coker f; finab_coker_is f))))
    (@finab_monic_normal) (@finab_epic_normal).
