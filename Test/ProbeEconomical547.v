Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Morphisms.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Cartesian.
Require Import Category.Structure.Cocartesian.
Require Import Category.Structure.Kernel.
Require Import Category.Structure.Preadditive.
Require Import Category.Structure.Semiadditive.
Require Import Category.Structure.Additive.
Require Import Category.Structure.Abelian.
Require Import Category.Structure.Abelian.Economical.

Section Consumers.
Context {C : Category} {Z : @ZeroObject C} {P : @Cartesian C} {D : @Cocartesian C}.
Context (M : AllMonosNormal C) (E : AllEpisConormal C).
Let cmp := @abelian_can_comparison_iso C Z P D M E.

(** Copair into an arbitrary object from the *product*, with the two
    specified columns and uniqueness against an arbitrary competitor. *)
Example p547_product_copair {x y b : C} (f : x ~> b) (g : y ~> b) :
  ∃! h : x × y ~{C}~> b,
    (h ∘ (id △ zero_mor) ≈ f) ∧ (h ∘ (zero_mor △ id) ≈ g).
Proof using cmp.
  unshelve refine {| unique_obj := (f ▽ g) ∘ can_inv cmp x y |}.
  - split; rewrite <- comp_assoc.
    + rewrite can_inv_fork_inl. apply inl_merge.
    + rewrite can_inv_fork_inr. apply inr_merge.
  - intros v [Hl Hr].
    assert (H : v ∘ can_comparison x y ≈ f ▽ g).
    { apply merge_ext; rewrite <- comp_assoc.
      - now rewrite can_inl, Hl, inl_merge.
      - now rewrite can_inr, Hr, inr_merge. }
    rewrite <- H, <- comp_assoc, can_can_inv. apply id_right.
Defined.

Example p547_coproduct_roundtrip {x y b : C} (h : b ~> x + y) :
  can_inv cmp x y ∘ (can_comparison x y ∘ h) ≈ h :=
  can_inv_can_cancel cmp h.

(** Any supplied kernel of the fold has exactly one point over a given
    first coordinate, with no chosen kernels or enrichment required. *)
Example p547_fold_lift {a k b : C} (i : k ~> a + a)
    (K : IsKernel (id ▽ id) i) (h : b ~> a) :
  ∃! u : b ~> k, ((id ▽ zero_mor) ∘ i) ∘ u ≈ h.
Proof using M E P.
  pose (I := @fold_kernel_first_iso C Z P D M E a k i K).
  unshelve refine {| unique_obj := @two_sided_inverse C _ _ _ I ∘ h |}.
  - rewrite comp_assoc, (@is_right_inverse C _ _ _ I). apply id_left.
  - intros v Hv. rewrite <- Hv, comp_assoc, (@is_left_inverse C _ _ _ I).
    apply id_left.
Defined.

Context {HK : @HasKernels C Z}.
Let A := @economical_additive C Z P D M E HK.

Example p547_source_inverse {a b : C} (f : a ~> b) :
  @conv C Z P D cmp a b f (f ∘ @economical_negative_identity C Z P D M E a HK)
    ≈ zero_mor := @padd_pneg C A a b f.

Example p547_cancel_convolution {a b : C} (f g h : a ~> b) :
  @conv C Z P D cmp a b f h ≈ @conv C Z P D cmp a b g h → f ≈ g :=
  @padd_cancel_right C A a b f g h.

Example p547_bilinear {w x y z : C} (u : w ~> x) (f g : x ~> y) (v : y ~> z) :
  v ∘ @conv C Z P D cmp x y f g ∘ u
    ≈ @conv C Z P D cmp w z (v ∘ f ∘ u) (v ∘ g ∘ u).
Proof.
  rewrite conv_compose_left, conv_compose_right. reflexivity.
Qed.

Context {HQ : @HasCokernels C Z}.
Let B := @abelian_from_economical_axioms C Z P D M E HK HQ.

(** The returned structure uses the original cokernel and kernel, not
    some transported choice with an isomorphic endpoint. *)
Example p547_mono_lift {x y b : C} (m : x ~> y) (H : Monic m) (u : b ~> y)
    (Hu : `1 (`2 (@cokernel C Z HQ x y m)) ∘ u ≈ zero_mor) :
  ∃! v : b ~> x, m ∘ v ≈ u :=
  kernel_desc (@abelian_monic_normal C B x y m H) u Hu.

Example p547_epi_descent {x y b : C} (e : x ~> y) (H : Epic e) (u : x ~> b)
    (Hu : u ∘ `1 (`2 (@kernel C Z HK x y e)) ≈ zero_mor) :
  ∃! v : y ~> b, v ∘ e ≈ u :=
  cokernel_desc (@abelian_epic_normal C B x y e H) u Hu.

End Consumers.
