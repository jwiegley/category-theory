Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Morphisms.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Instance.Fun.
Require Import Category.Instance.Fun.Additive.
Require Import Category.Instance.Fun.Kernels.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Additive.
Require Import Category.Structure.Kernel.
Require Import Category.Structure.Abelian.

(** Mac Lane, VIII.3: if C is abelian, so is the functor category [J, C].
    A monic transformation kills its entire kernel leg. Since that kernel
    is computed pointwise, its vanishing detects monicity at each object.
    Cokernels give the dual test; no sums indexed by J are needed. *)
Section FunAbelian.
Context {J C : Category} {AC : Abelian C}.

Lemma fun_monic_component {F G : J ⟶ C} (a : F ⟹ G)
  (M : @Monic ([J, C]) F G a) (j : J) : Monic (transform[a] j).
Proof using AC.
  assert (vanishes : Fun_kernel_leg a ≈[Fun]
    @zero_mor ([J, C]) Fun_additive_zero (Fun_kernel a) F).
  { apply (@monic ([J, C]) F G a M (Fun_kernel a)).
    rewrite (kernel_comp_zero (Fun_kernel_is a)).
    symmetry. apply (@zero_mor_left ([J, C]) Fun_additive_zero). }
  assert (at_j : abelian_kernel (transform[a] j) ≈ zero_mor).
  { transitivity (transform[@zero_mor ([J, C]) Fun_additive_zero (Fun_kernel a) F] j).
    - exact (vanishes j).
    - exact (@fun_zero_component J C (abelian_additive (C:=C)) (Fun_kernel a) F j). }
  apply (snd (monic_iff_kernel_pzero (transform[a] j))). intros z h Hh.
  pose (U := kernel_desc (abelian_kernel_is (transform[a] j)) h Hh).
  transitivity (abelian_kernel (transform[a] j) ∘ unique_obj U).
  - symmetry. exact (unique_property U).
  - rewrite at_j. apply zero_mor_right.
Qed.

Lemma fun_epic_component {F G : J ⟶ C} (a : F ⟹ G)
  (E : @Epic ([J, C]) F G a) (j : J) : Epic (transform[a] j).
Proof using AC.
  assert (vanishes : Fun_cokernel_leg a ≈[Fun]
    @zero_mor ([J, C]) Fun_additive_zero G (Fun_cokernel a)).
  { apply (@epic ([J, C]) F G a E (Fun_cokernel a)).
    rewrite (cokernel_comp_zero (Fun_cokernel_is a)).
    symmetry. apply (@zero_mor_right ([J, C]) Fun_additive_zero). }
  assert (at_j : abelian_coker (transform[a] j) ≈ zero_mor).
  { transitivity (transform[@zero_mor ([J, C]) Fun_additive_zero G (Fun_cokernel a)] j).
    - exact (vanishes j).
    - exact (@fun_zero_component J C (abelian_additive (C:=C)) G (Fun_cokernel a) j). }
  apply (snd (epic_iff_cokernel_pzero (transform[a] j))). intros z h Hh.
  pose (U := cokernel_desc (abelian_coker_is (transform[a] j)) h Hh).
  transitivity (unique_obj U ∘ abelian_coker (transform[a] j)).
  - symmetry. exact (unique_property U).
  - rewrite at_j. apply zero_mor_left.
Qed.

#[export] Instance Fun_Abelian : Abelian ([J, C]).
Proof using AC.
  refine (@Build_Abelian ([J, C]) Fun_Additive Fun_HasKernels Fun_HasCokernels _ _).
  - intros F G a M. exact (Fun_is_kernel (Fun_cokernel_leg a) a
      (fun j => abelian_monic_is_kernel (transform[a] j) (fun_monic_component a M j))).
  - intros F G a E. exact (Fun_is_cokernel (Fun_kernel_leg a) a
      (fun j => abelian_epic_is_cokernel (transform[a] j) (fun_epic_component a E j))).
Defined.
End FunAbelian.
