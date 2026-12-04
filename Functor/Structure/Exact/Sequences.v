Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Morphisms.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Preadditive.
Require Import Category.Structure.Additive.
Require Import Category.Structure.AbCategory.
Require Import Category.Structure.Equalizer.Fork.
Require Import Category.Structure.Coequalizer.
Require Import Category.Structure.Kernel.
Require Import Category.Structure.Abelian.
Require Import Category.Structure.Abelian.Exact.

(** * Preservation of exact sequences

    The kernel and cokernel conditions below apply to the supplied legs,
    independently of the choices made by the source and target. *)

Section PointedFunctor.
Context {C D : Category} {ZC : @ZeroObject C} {ZD : @ZeroObject D} (F : C ⟶ D).

Definition PreservesKernels : Type :=
  ∀ (x y k : C) (f : x ~> y) (i : k ~> x),
    IsKernel f i → IsKernel (fmap[F] f) (fmap[F] i).

Definition PreservesCokernels : Type :=
  ∀ (x y q : C) (f : x ~> y) (e : y ~> q),
    IsCokernel f e → IsCokernel (fmap[F] f) (fmap[F] e).

Lemma additive_map_zero {AC : AbEnriched C} {AD : AbEnriched D}
  (A : AdditiveFunctor F) {x y : C} :
  fmap[F] (@zero_mor C ZC x y) ≈ @zero_mor D ZD (F x) (F y).
Proof.
  rewrite <- (@pzero_zero_mor C _ ZC x y), (@fmap_pzero C D AC AD F A x y).
  apply pzero_zero_mor.
Qed.
End PointedFunctor.

Section FactorTests.
Context {C : Category} {Z : @ZeroObject C}.
Context {a b c : C} (e : a ~> b) (m : b ~> c) (f : a ~> c)
  (triangle : m ∘ e ≈ f).

(* Postcomposing with a mono leaves the maps into the kernel unchanged;
   precomposing with an epi leaves the maps out of the cokernel unchanged. *)
Local Lemma monic_factor_test (M : Monic m) {z : C} (h : z ~> a) :
  (e ∘ h ≈ zero_mor) ↔ (f ∘ h ≈ zero_mor).
Proof using Type triangle.
  rewrite <- triangle, <- comp_assoc. split.
  - intro H; rewrite H; apply zero_mor_left.
  - intro H; apply (@monic C _ _ m M); now rewrite H, zero_mor_left.
Qed.

Local Lemma epic_factor_test (E : Epic e) {z : C} (h : c ~> z) :
  (h ∘ m ≈ zero_mor) ↔ (h ∘ f ≈ zero_mor).
Proof using Type triangle.
  rewrite <- triangle, comp_assoc. split.
  - intro H; rewrite H; apply zero_mor_right.
  - intro H; apply (@epic C _ _ e E); now rewrite H, zero_mor_right.
Qed.

Local Definition kernel_monic_factor (M : Monic m) {k : C} (i : k ~> a) :
  IsKernel e i ↔ IsKernel f i.
Proof using Type triangle.
  split; intro K; constructor.
  - rewrite zero_mor_right. exact (fst (monic_factor_test M i) (kernel_comp_zero K)).
  - intros z h H; rewrite zero_mor_right in H.
    exact (kernel_desc K h (snd (monic_factor_test M h) H)).
  - rewrite zero_mor_right. exact (snd (monic_factor_test M i) (kernel_comp_zero K)).
  - intros z h H; rewrite zero_mor_right in H.
    exact (kernel_desc K h (fst (monic_factor_test M h) H)).
Defined.

Local Definition cokernel_epic_factor (E : Epic e) {q : C} (p : c ~> q) :
  IsCokernel m p ↔ IsCokernel f p.
Proof using Type triangle.
  split; intro Q; constructor.
  - rewrite zero_mor_left. exact (fst (epic_factor_test E p) (cokernel_comp_zero Q)).
  - intros z h H; rewrite zero_mor_left in H.
    exact (cokernel_desc Q h (snd (epic_factor_test E h) H)).
  - rewrite zero_mor_left. exact (snd (epic_factor_test E p) (cokernel_comp_zero Q)).
  - intros z h H; rewrite zero_mor_left in H.
    exact (cokernel_desc Q h (fst (epic_factor_test E h) H)).
Defined.
End FactorTests.

Section ShortPairs.
Context {C : Category} {AC : Abelian C}.

Local Definition ses_of_legs {a b c : C} {i : a ~> b} {e : b ~> c}
  (K : IsKernel e i) (Q : IsCokernel i e) : ShortExact i e :=
  snd (short_exact_char i e) (kernel_monic K, (cokernel_epic Q, (K, Q))).
End ShortPairs.

Section ExactSequences.
Context {C D : Category} {AC : Abelian C} {AD : Abelian D} (F : C ⟶ D).

Definition PreservesExactSequences : Type :=
  ∀ (a b c : C) (f : a ~> b) (g : b ~> c),
    ExactAt f g → ExactAt (fmap[F] f) (fmap[F] g).

Definition PreservesShortExactSequences : Type :=
  ∀ (a b c : C) (f : a ~> b) (g : b ~> c),
    ShortExact f g → ShortExact (fmap[F] f) (fmap[F] g).

Definition kernels_preserve_left_sequences (K : PreservesKernels F)
  {a b c : C} (f : a ~> b) (g : b ~> c) (S : ShortLeftExact f g) :
  ShortLeftExact (fmap[F] f) (fmap[F] g) :=
  snd (short_left_exact_iff_kernel _ _)
    (K _ _ _ g f (fst (short_left_exact_iff_kernel f g) S)).

Definition kernels_cokernels_preserve_SES (K : PreservesKernels F)
  (Q : PreservesCokernels F) : PreservesShortExactSequences.
Proof.
  intros a b c f g S.
  destruct (fst (short_exact_char f g) S) as [_ [_ [I P]]].
  exact (ses_of_legs (K _ _ _ g f I) (Q _ _ _ f g P)).
Defined.

Section FromSES.
Context (H : PreservesShortExactSequences).

Local Definition ses_monic {x y : C} (m : x ~> y) (M : Monic m) :
  Monic (fmap[F] m) :=
  fst (fst (short_exact_char _ _)
    (H _ _ _ _ _ (ses_of_legs (abelian_monic_is_kernel m M) (abelian_coker_is m)))).

Local Definition ses_epic {x y : C} (e : x ~> y) (E : Epic e) :
  Epic (fmap[F] e) :=
  fst (snd (fst (short_exact_char _ _)
    (H _ _ _ _ _ (ses_of_legs (abelian_kernel_is e) (abelian_epic_is_cokernel e E))))).

(* If i is a kernel of f, (i,f) need not be short exact: f need not be
   epic. Pass to the epimorphism onto its image and cancel the mapped
   image inclusion, which is monic by the short exact sequence for it. *)
Definition ses_preserves_kernels : PreservesKernels F.
Proof using Type H.
  intros x y k f i I.
  pose (m := abelian_image f); pose (e := abelian_image_med f).
  pose proof (abelian_image_med_comm f) as T.
  pose proof (abelian_image_monic f) as M; pose proof (image_mediator_epic f) as E.
  pose proof (snd (kernel_monic_factor e m f T M i) I) as K.
  pose proof (cokernel_of_any_kernel (abelian_epic_is_cokernel e E) K) as Q.
  destruct (fst (short_exact_char _ _) (H _ _ _ i e (ses_of_legs K Q)))
    as [_ [_ [K' _]]].
  assert (T' : fmap[F] m ∘ fmap[F] e ≈ fmap[F] f)
    by (rewrite <- fmap_comp; apply fmap_respects; exact T).
  exact (fst (kernel_monic_factor _ _ _ T' (ses_monic m M) _) K').
Defined.

Definition ses_preserves_cokernels : PreservesCokernels F.
Proof using Type H.
  intros x y q f p Q.
  pose (m := abelian_image f); pose (e := abelian_image_med f).
  pose proof (abelian_image_med_comm f) as T.
  pose proof (abelian_image_monic f) as M; pose proof (image_mediator_epic f) as E.
  pose proof (snd (cokernel_epic_factor e m f T E p) Q) as P.
  pose proof (kernel_of_any_cokernel (abelian_monic_is_kernel m M) P) as K.
  destruct (fst (short_exact_char _ _) (H _ _ _ m p (ses_of_legs K P)))
    as [_ [_ [_ P']]].
  assert (T' : fmap[F] m ∘ fmap[F] e ≈ fmap[F] f)
    by (rewrite <- fmap_comp; apply fmap_respects; exact T).
  exact (fst (cokernel_epic_factor _ _ _ T' (ses_epic e E) _) P').
Defined.
End FromSES.

Section AdditivePairs.
Context (A : AdditiveFunctor F).

Local Lemma map_vanishing {a b c : C} (g : b ~> c) (f : a ~> b)
  (V : g ∘ f ≈ zero_mor) : fmap[F] g ∘ fmap[F] f ≈ zero_mor.
Proof using Type A.
  rewrite <- fmap_comp. transitivity (fmap[F] (@zero_mor C _ a c));
    [now apply fmap_respects | apply (additive_map_zero F A)].
Qed.

(* Factor the target's chosen test legs through the preserved ones;
   no equality of chosen kernels, cokernels, or zero objects is used. *)
Definition kernels_cokernels_preserve_exact (K : PreservesKernels F)
  (Q : PreservesCokernels F) : PreservesExactSequences.
Proof using Type A.
  intros a b c f g S. destruct (fst (exact_at_zero_tests f g) S) as [Z V].
  apply (snd (exact_at_zero_tests _ _)); split; [exact (map_vanishing g f Z) |].
  pose (q := fmap[F] (abelian_coker f)); pose (i := fmap[F] (abelian_kernel g)).
  pose proof (cokernel_desc (Q _ _ _ f _ (abelian_coker_is f))
    (abelian_coker (fmap[F] f)) (cokernel_comp_zero (abelian_coker_is _))) as U.
  pose proof (kernel_desc (K _ _ _ g _ (abelian_kernel_is g))
    (abelian_kernel (fmap[F] g)) (kernel_comp_zero (abelian_kernel_is _))) as L.
  rewrite <- (unique_property U), <- (unique_property L).
  change ((unique_obj U ∘ q) ∘ (i ∘ unique_obj L) ≈ zero_mor).
  assert (V' : q ∘ i ≈ zero_mor) by exact (map_vanishing _ _ V).
  rewrite <- comp_assoc, (comp_assoc q i (unique_obj L)), V', zero_mor_right.
  apply zero_mor_left.
Defined.

End AdditivePairs.

(** A pair with zero middle object is exact. Its image has zero
    composite, so preservation of exact pairs already preserves zero
    arrows, without an additivity hypothesis. *)
Lemma exact_pairs_map_zero (H : PreservesExactSequences) (a b : C) :
  fmap[F] (@zero_mor C _ a b) ≈ zero_mor.
Proof.
  pose (l := @zero_mor C _ a zero_obj); pose (r := @zero_mor C _ zero_obj b).
  assert (P : ExactAt l r).
  { apply (snd (exact_at_zero_tests l r)); split.
    - unfold l; apply zero_mor_left.
    - assert (V : abelian_kernel r ≈ zero_mor)
        by apply (@Terminal.one_unique C (@zero_terminal C _)).
      rewrite V. apply zero_mor_left. }
  transitivity (fmap[F] (r ∘ l)).
  - apply fmap_respects. symmetry. unfold l; apply zero_mor_left.
  - rewrite fmap_comp. exact (fst (fst (exact_at_zero_tests _ _) (H _ _ _ l r P))).
Qed.

Definition exact_pairs_preserve_SES (H : PreservesExactSequences) :
  PreservesShortExactSequences.
Proof.
  intros a b c f g [L [E R]]. split; [| split; [exact (H _ _ _ f g E) |]].
  - pose (z := (zero_mor : zero_obj ~{C}~> a)).
    destruct (fst (exact_at_zero_tests _ _) (H _ _ _ z f L)) as [_ V].
    apply (snd (exact_at_zero_tests _ _)); split; [apply zero_mor_left |].
    pose (t := abelian_coker (zero_mor : zero_obj ~{D}~> F a)).
    assert (Z : t ∘ fmap[F] z ≈ zero_mor) by (unfold z; rewrite (exact_pairs_map_zero H); apply zero_mor_left).
    pose proof (cokernel_desc (abelian_coker_is (fmap[F] z)) t Z) as U.
    change (t ∘ abelian_kernel (fmap[F] f) ≈ zero_mor).
    rewrite <- (unique_property U), <- comp_assoc, V; apply zero_mor_left.
  - pose (z := (zero_mor : c ~{C}~> zero_obj)).
    destruct (fst (exact_at_zero_tests _ _) (H _ _ _ g z R)) as [_ V].
    apply (snd (exact_at_zero_tests _ _)); split; [apply zero_mor_right |].
    pose (k := abelian_kernel (zero_mor : F c ~{D}~> zero_obj)).
    assert (Z : fmap[F] z ∘ k ≈ zero_mor) by (unfold z; rewrite (exact_pairs_map_zero H); apply zero_mor_right).
    pose proof (kernel_desc (abelian_kernel_is (fmap[F] z)) k Z) as U.
    change (abelian_coker (fmap[F] g) ∘ k ≈ zero_mor).
    rewrite <- (unique_property U), comp_assoc, V; apply zero_mor_right.
Defined.
End ExactSequences.
