Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Morphisms.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Instance.Fun.
Require Import Category.Instance.Fun.Additive.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Additive.
Require Import Category.Structure.Equalizer.Fork.
Require Import Category.Structure.Coequalizer.
Require Import Category.Structure.Kernel.

(** Pointwise (co)kernels. For a given natural leg, componentwise
    universality gives a unique factorization in the functor category:
    cancellation against the leg proves naturality of the mediator. *)
Section ComponentKernels.
Context {J C : Category} {A : Additive C}.

Definition Fun_is_kernel {F G K : J ⟶ C} (a : F ⟹ G) (i : K ⟹ F)
  (E : ∀ j : J, IsKernel (transform[a] j) (transform[i] j)) :
  @IsKernel ([J, C]) Fun_additive_zero F G K a i.
Proof.
  constructor.
  - intro j. transitivity (@zero_mor C _ (K j) (G j)).
    + exact (kernel_comp_zero (E j)).
    + symmetry. change (transform[@zero_mor ([J, C]) Fun_additive_zero F G] j
                         ∘ transform[i] j ≈ zero_mor).
      rewrite fun_zero_component. apply zero_mor_right.
  - intros Z h H.
    assert (kill : ∀ j : J, transform[a] j ∘ transform[h] j ≈ zero_mor).
    { intro j. transitivity (transform[@zero_mor ([J, C]) Fun_additive_zero F G] j
                              ∘ transform[h] j).
      - exact (H j).
      - rewrite fun_zero_component. apply zero_mor_right. }
    pose (U := fun j => kernel_desc (E j) (transform[h] j) (kill j)).
    assert (nat : ∀ (x y : J) (u : x ~> y),
      fmap[K] u ∘ unique_obj (U x) ≈ unique_obj (U y) ∘ fmap[Z] u).
    { intros x y u. apply (@monic _ _ _ _ (kernel_monic (E y))).
      rewrite comp_assoc, <- (naturality[i] x y u), <- comp_assoc.
      rewrite (unique_property (U x)), comp_assoc, (unique_property (U y)).
      apply naturality. }
    refine {| unique_obj := @Build_Transform' J C Z K (fun j => unique_obj (U j)) nat |}.
    + intro j. exact (unique_property (U j)).
    + intros v Hv j. exact (uniqueness (U j) (transform[v] j) (Hv j)).
Defined.

Definition Fun_is_cokernel {F G Q : J ⟶ C} (a : F ⟹ G) (e : G ⟹ Q)
  (E : ∀ j : J, IsCokernel (transform[a] j) (transform[e] j)) :
  @IsCokernel ([J, C]) Fun_additive_zero F G Q a e.
Proof.
  constructor.
  - intro j. transitivity (@zero_mor C _ (F j) (Q j)).
    + exact (cokernel_comp_zero (E j)).
    + symmetry. change (transform[e] j ∘ transform[@zero_mor ([J, C]) Fun_additive_zero F G] j
                         ≈ zero_mor).
      rewrite fun_zero_component. apply zero_mor_left.
  - intros Z h H.
    assert (kill : ∀ j : J, transform[h] j ∘ transform[a] j ≈ zero_mor).
    { intro j. transitivity (transform[h] j
                              ∘ transform[@zero_mor ([J, C]) Fun_additive_zero F G] j).
      - exact (H j).
      - rewrite fun_zero_component. apply zero_mor_left. }
    pose (U := fun j => cokernel_desc (E j) (transform[h] j) (kill j)).
    assert (nat : ∀ (x y : J) (u : x ~> y),
      fmap[Z] u ∘ unique_obj (U x) ≈ unique_obj (U y) ∘ fmap[Q] u).
    { intros x y u. apply (@epic _ _ _ _ (cokernel_epic (E x))).
      rewrite <- !comp_assoc, (unique_property (U x)), (naturality[e] x y u).
      rewrite comp_assoc, (unique_property (U y)). apply naturality. }
    refine {| unique_obj := @Build_Transform' J C Q Z (fun j => unique_obj (U j)) nat |}.
    + intro j. exact (unique_property (U j)).
    + intros v Hv j. exact (uniqueness (U j) (transform[v] j) (Hv j)).
Defined.
End ComponentKernels.

(** The arrow of the kernel diagram is forced by its square with the
    inclusion. Monicity of that inclusion gives the functor laws. *)
Section ChosenKernels.
Context {J C : Category} {A : Additive C}
  {HK : @HasKernels C (@additive_zero C A)}.
Section Diagram.
Context {F G : J ⟶ C} (a : F ⟹ G).
Let k (j : J) : C := `1 (kernel (transform[a] j)).
Let i (j : J) : k j ~> F j := `1 (`2 (kernel (transform[a] j))).
Let E (j : J) : IsKernel (transform[a] j) (i j) := `2 (`2 (kernel (transform[a] j))).

Lemma fun_kernel_square {x y : J} (u : x ~> y) :
  transform[a] y ∘ (fmap[F] u ∘ i x) ≈ zero_mor.
Proof.
  rewrite comp_assoc, <- (naturality[a] x y u), <- comp_assoc, (kernel_comp_zero (E x)).
  apply zero_mor_left.
Qed.

Definition fun_kernel_map {x y : J} (u : x ~> y) : k x ~> k y :=
  unique_obj (kernel_desc (E y) (fmap[F] u ∘ i x) (fun_kernel_square u)).

Lemma fun_kernel_map_commutes {x y : J} (u : x ~> y) :
  i y ∘ fun_kernel_map u ≈ fmap[F] u ∘ i x.
Proof. apply (unique_property (kernel_desc (E y) _ (fun_kernel_square u))). Qed.

Definition Fun_kernel : J ⟶ C.
Proof using E.
  refine (@Build_Functor J C k (@fun_kernel_map) _ _ _).
  - intros x y u v Huv. apply (@monic _ _ _ _ (kernel_monic (E y))).
    rewrite !fun_kernel_map_commutes. apply compose_respects; [now apply fmap_respects | reflexivity].
  - intro x. apply (@monic _ _ _ _ (kernel_monic (E x))).
    now rewrite fun_kernel_map_commutes, fmap_id, id_left, id_right.
  - intros x y z f g. apply (@monic _ _ _ _ (kernel_monic (E z))).
    transitivity ((fmap[F] f ∘ fmap[F] g) ∘ i x).
    + now rewrite fun_kernel_map_commutes, fmap_comp.
    + symmetry. rewrite comp_assoc, fun_kernel_map_commutes, <- comp_assoc, fun_kernel_map_commutes.
      apply comp_assoc.
Defined.

Definition Fun_kernel_leg : Fun_kernel ⟹ F :=
  @Build_Transform' J C Fun_kernel F i (fun x y u => symmetry (fun_kernel_map_commutes u)).

Definition Fun_kernel_is : @IsKernel ([J, C]) Fun_additive_zero F G Fun_kernel a Fun_kernel_leg :=
  Fun_is_kernel a Fun_kernel_leg E.
End Diagram.

Definition Fun_HasKernels : @HasKernels ([J, C]) Fun_additive_zero.
Proof using HK.
  constructor. intros F G a. exists (Fun_kernel a), (Fun_kernel_leg a).
  exact (Fun_kernel_is a).
Defined.
End ChosenKernels.

(** Dually, descent along each cokernel projection defines the action
    on arrows. Its epimorphism property gives the functor laws. *)
Section ChosenCokernels.
Context {J C : Category} {A : Additive C}
  {HC : @HasCokernels C (@additive_zero C A)}.
Section Diagram.
Context {F G : J ⟶ C} (a : F ⟹ G).
Let q (j : J) : C := `1 (cokernel (transform[a] j)).
Let e (j : J) : G j ~> q j := `1 (`2 (cokernel (transform[a] j))).
Let E (j : J) : IsCokernel (transform[a] j) (e j) := `2 (`2 (cokernel (transform[a] j))).

Lemma fun_cokernel_square {x y : J} (u : x ~> y) :
  (e y ∘ fmap[G] u) ∘ transform[a] x ≈ zero_mor.
Proof.
  rewrite <- comp_assoc, (naturality[a] x y u), comp_assoc, (cokernel_comp_zero (E y)).
  apply zero_mor_right.
Qed.

Definition fun_cokernel_map {x y : J} (u : x ~> y) : q x ~> q y :=
  unique_obj (cokernel_desc (E x) (e y ∘ fmap[G] u) (fun_cokernel_square u)).

Lemma fun_cokernel_map_commutes {x y : J} (u : x ~> y) :
  fun_cokernel_map u ∘ e x ≈ e y ∘ fmap[G] u.
Proof. apply (unique_property (cokernel_desc (E x) _ (fun_cokernel_square u))). Qed.

Definition Fun_cokernel : J ⟶ C.
Proof using E.
  refine (@Build_Functor J C q (@fun_cokernel_map) _ _ _).
  - intros x y u v Huv. apply (@epic _ _ _ _ (cokernel_epic (E x))).
    rewrite !fun_cokernel_map_commutes. apply compose_respects; [reflexivity | now apply fmap_respects].
  - intro x. apply (@epic _ _ _ _ (cokernel_epic (E x))).
    now rewrite fun_cokernel_map_commutes, fmap_id, id_left, id_right.
  - intros x y z f g. apply (@epic _ _ _ _ (cokernel_epic (E x))).
    transitivity (e z ∘ (fmap[G] f ∘ fmap[G] g)).
    + now rewrite fun_cokernel_map_commutes, fmap_comp.
    + symmetry. rewrite <- comp_assoc, fun_cokernel_map_commutes, comp_assoc, fun_cokernel_map_commutes.
      apply comp_assoc_sym.
Defined.

Definition Fun_cokernel_leg : G ⟹ Fun_cokernel :=
  @Build_Transform' J C G Fun_cokernel e (fun x y u => fun_cokernel_map_commutes u).

Definition Fun_cokernel_is : @IsCokernel ([J, C]) Fun_additive_zero F G Fun_cokernel a Fun_cokernel_leg :=
  Fun_is_cokernel a Fun_cokernel_leg E.
End Diagram.

Definition Fun_HasCokernels : @HasCokernels ([J, C]) Fun_additive_zero.
Proof using HC.
  constructor. intros F G a. exists (Fun_cokernel a), (Fun_cokernel_leg a).
  exact (Fun_cokernel_is a).
Defined.
End ChosenCokernels.
