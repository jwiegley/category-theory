Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Morphisms.
Require Import Category.Theory.Subobject.
Require Import Category.Theory.Subobject.Quotient.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Additive.
Require Import Category.Structure.Kernel.
Require Import Category.Structure.Abelian.
Require Import Category.Structure.Abelian.Image.
Require Import Category.Structure.Abelian.Exact.

Section ExactConsumers.
Context {C : Category} `{A : @Abelian C} {a b c : C} (f : a ~> b) (g : b ~> c).

(* Both legs of the subobject comparison commute, including the one
   using the inverse. No equality between chosen objects is needed. *)
Example p545_subobject_legs (E : ExactAt f g) :
  ∃ i : abelian_image_obj f ≅ abelian_kernel_obj g,
    (abelian_kernel g ∘ to i ≈ abelian_image f) ∧
    (abelian_image f ∘ from i ≈ abelian_kernel g).
Proof.
  destruct E as [i Hi].
  change (abelian_kernel g ∘ to i ≈ abelian_image f) in Hi.
  exists i; split; [exact Hi |].
  rewrite <- Hi, <- comp_assoc, iso_to_from; apply id_right.
Qed.

(* The lift is into the image, not into a: no projectivity premise. *)
Example p545_image_lift (E : ExactAt f g) {z : C} (k : z ~> b)
  (Hk : g ∘ k ≈ zero_mor) :
  ∃! u : z ~> abelian_image_obj f, abelian_image f ∘ u ≈ k.
Proof.
  destruct (snd (fst (exact_at_char f g) E) z k Hk) as [u Hu].
  refine {| unique_obj := u; unique_property := Hu |}.
  intros v Hv; apply (@monic C _ _ (abelian_image f) (abelian_image_monic f)).
  now rewrite Hu, Hv.
Qed.

(* Read the quotient isomorphism covariantly on the actual projections. *)
Example p545_quotient_legs (E : ExactAt f g) :
  ∃ i : abelian_coker_obj f ≅ abelian_coimage_obj g,
    (to i ∘ abelian_coker f ≈ abelian_coimage g) ∧
    (from i ∘ abelian_coimage g ≈ abelian_coker f).
Proof.
  destruct (fst (quot_equiv_iff_iso _ _) (fst (exact_at_quotients f g) E)) as [i Hi].
  change (to i ∘ abelian_coker f ≈ abelian_coimage g) in Hi.
  exists i; split; [exact Hi |].
  rewrite <- Hi, comp_assoc, iso_from_to; apply id_left.
Qed.

Example p545_from_quotient_triangle (i : abelian_coker_obj f ≅ abelian_coimage_obj g)
  (Hi : to i ∘ abelian_coker f ≈ abelian_coimage g) {z : C} (k : z ~> b)
  (Hk : g ∘ k ≈ zero_mor) :
  ∃ u : z ~> abelian_image_obj f, abelian_image f ∘ u ≈ k.
Proof.
  assert (E : ExactAt f g).
  { apply (snd (exact_at_quotients f g)), (snd (quot_equiv_iff_iso _ _)).
    exists i; exact Hi. }
  exact (snd (fst (exact_at_char f g) E) z k Hk).
Qed.

(* A one-sided sequence suffices for the UMP of the corresponding leg. *)
Example p545_left_lift (L : ShortLeftExact f g) {z : C} (k : z ~> b)
  (Hk : g ∘ k ≈ zero_mor) : ∃! u : z ~> a, f ∘ u ≈ k.
Proof. exact (kernel_desc (fst (short_left_exact_iff_kernel f g) L) k Hk). Qed.

Example p545_right_descent (R : ShortRightExact f g) {z : C} (k : b ~> z)
  (Hk : k ∘ f ≈ zero_mor) : ∃! v : c ~> z, v ∘ g ≈ k.
Proof. exact (cokernel_desc (fst (short_right_exact_iff_cokernel f g) R) k Hk). Qed.

(* Build the full sequence without assuming exactness at any position. *)
Example p545_short_of_mono (M : Monic f) : ShortExact f (abelian_coker f).
Proof.
  pose proof (abelian_coker_is f) as Q.
  apply (snd (short_exact_char f (abelian_coker f))).
  exact (M, (cokernel_epic Q, (abelian_monic_is_kernel f M, Q))).
Qed.

Example p545_short_of_epi (P : Epic g) : ShortExact (abelian_kernel g) g.
Proof.
  pose proof (abelian_kernel_is g) as K.
  apply (snd (short_exact_char (abelian_kernel g) g)).
  exact (kernel_monic K, (P, (K, abelian_epic_is_cokernel g P))).
Qed.
End ExactConsumers.

(* A zero composite is not enough: the zero pair at a nonzero identity
   cannot be exact, even though its composite vanishes. *)
Example p545_zero_pair_obstruction {C : Category} `{A : @Abelian C} (x : C)
  (Hx : ¬ (@id C x ≈ zero_mor)) :
  ¬ ExactAt (zero_mor : zero_obj ~> x) (zero_mor : x ~> zero_obj).
Proof.
  intros E; apply Hx.
  pose proof (fst (exact_at_zero_left (zero_mor : x ~> zero_obj)) E) as M.
  apply (fst (monic_iff_kernel_pzero (zero_mor : x ~> zero_obj)) M x (@id C x)).
  apply zero_mor_right.
Qed.
