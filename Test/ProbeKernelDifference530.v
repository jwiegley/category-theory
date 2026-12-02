From Stdlib Require Import ZArith.
Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Grp.
Require Import Category.Instance.Grp.Quotient.
Require Import Category.Instance.Grp.Equalizer.
Require Import Category.Instance.CMon.
Require Import Category.Instance.Ab.
Require Import Category.Instance.Ab.Equalizer.
Require Import Category.Structure.Additive.
Require Import Category.Structure.AbCategory.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Kernel.
Require Import Category.Structure.Kernel.Universal.Examples.
Require Import Category.Structure.Equalizer.Fork.
Require Import Category.Structure.Coequalizer.
Require Import Category.Structure.Equalizer.Difference.

(** The enriched subtraction specializes to the existing [psub] under
    the original additive structure, on the caller's specified leg. *)
Section AdditiveSub.
Context {C : Category} (A : @Additive C) {x y : C} (f g : x ~> y).

Example p530_psub_kernel {k : C} (i : k ~> x) :
  IsEqualizer f g k i ↔ @IsKernel C (@additive_zero C A) _ _ _
                            (@psub C A _ _ f g) i :=
  @equalizer_iff_kernel_sub C (Additive_AbEnriched A) (@additive_zero C A)
    _ _ _ f g i.

Example p530_psub_cokernel {q : C} (e : y ~> q) :
  IsCoequalizer f g q e ↔ @IsCokernel C (@additive_zero C A) _ _ _
                             (@psub C A _ _ f g) e :=
  @coequalizer_iff_cokernel_sub C (Additive_AbEnriched A) (@additive_zero C A)
    _ _ _ f g e.
End AdditiveSub.

(** Descent through each chosen leg, without assuming biproducts. *)
Section Chosen.
Context {C : Category} (A : AbEnriched C) (O : @ZeroObject C)
        {x y z : C} (f g : x ~> y).

Example p530_chosen_fork (K : @HasKernels C O) (h : z ~> x) (Hh : f ∘ h ≈ g ∘ h) :
  let E := @equalizer C (@equalizers_from_kernels C A O K) x y f g in
  ∃! u : z ~> `1 E, `1 (`2 E) ∘ u ≈ h.
Proof. intro E; exact (eq_desc (`2 (`2 E)) h Hh). Qed.

Example p530_chosen_cofork (K : @HasCokernels C O) (h : y ~> z) (Hh : h ∘ f ≈ h ∘ g) :
  let Q := @coeq C (@coequalizers_from_cokernels C A O K) x y f g in
  ∃! u : `1 Q ~> z, u ∘ `1 (`2 Q) ≈ h.
Proof. intro Q; exact (coeq_desc (`2 (`2 Q)) h Hh). Qed.
End Chosen.

Example p530_grp_lift {D G H : GrpObject} (f g : G ~{Grp}~> H)
  (h : D ~{Grp}~> G) (E : f ∘ h ≈ g ∘ h) (a : carrier D) :
  `1 (grp_map (unique_obj (eq_desc (grp_subgroup_equalizer f g) h E)) a) ≈ grp_map h a.
Proof. reflexivity. Qed.

Example p530_grp_proper_subgroup :
  sub_mem (grp_equalizer_subgroup (@id Grp Z2) (@zero_mor Grp Grp_Zero Z2 Z2)) true → False.
Proof. exact Z2_nontrivial. Qed.

(** The actual kernel of Z/2 → 1 contains the non-unit. The
    equalizer mediator into that kernel sends true to that element. *)
Example p530_grp_kernel_true
  (Hh : Grp_one Z2 ∘ (@id Grp Z2) ≈ (@zero_mor Grp Grp_Zero Z2 Grp_trivial) ∘ (@id Grp Z2)) :
  grp_map (unique_obj (eq_desc (grp_kernel_is_kernel (Grp_one Z2)) (@id Grp Z2) Hh))
    true ≈ ker_true.
Proof. reflexivity. Qed.

(** Doubling minus the identity at 1 is +1, not -1. *)
Example p530_ab_difference_sign :
  cmon_map (ab_difference ab_double (@id Ab Ab_Z)) 1%Z ≈ 1%Z.
Proof. reflexivity. Qed.

Example p530_ab_kernel_leg {A B D : AbObject} (f g : A ~{Ab}~> B)
  (h : D ~{Ab}~> A) (E : f ∘ h ≈ g ∘ h) (a : carrier (cmon_setoid D)) :
  cmon_map (ab_kernel_incl (ab_difference f g))
    (cmon_map (unique_obj (eq_desc (ab_equalizer_on_kernel f g) h E)) a) ≈ cmon_map h a.
Proof. reflexivity. Qed.
