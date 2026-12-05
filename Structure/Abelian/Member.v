Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Morphisms.
Require Import Category.Theory.Morphisms.Stability.
Require Import Category.Structure.Pullback.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Preadditive.
Require Import Category.Structure.AbCategory.
Require Import Category.Structure.Additive.
Require Import Category.Structure.Equalizer.Difference.
Require Import Category.Structure.Kernel.
Require Import Category.Structure.Abelian.
Require Import Category.Structure.Abelian.Exact.
Require Import Category.Structure.Abelian.Pullback.
Require Export Category.Structure.Abelian.Member.Equivalence.

(** * Diagram chasing with members (Mac Lane, CWM, VIII.4, Theorem 3)

    An epi lifts a member after a change of source, not necessarily on its
    given representative. This distinction is what converts the image
    factorization in [exact_at_char] into a lift to the domain of [f]. *)

Section Rules.
Context {C : Category} {A : Abelian C}.

Definition MemberReflectsZero {a b : C} (f : a ~> b) :=
  ∀ x : Member a, member_map f x ≡ₘ member_zero b → x ≡ₘ member_zero a.
Definition MemberInjective {a b : C} (f : a ~> b) :=
  ∀ x y : Member a, member_map f x ≡ₘ member_map f y → x ≡ₘ y.
Definition MemberSurjective {a b : C} (f : a ~> b) :=
  ∀ y : Member b, ∃ x : Member a, member_map f x ≡ₘ y.
Definition MemberVanishes {a b : C} (f : a ~> b) :=
  ∀ x : Member a, member_map f x ≡ₘ member_zero b.

Theorem member_monic_zero {a b : C} (f : a ~> b) : Monic f ↔ MemberReflectsZero f.
Proof.
  split.
  - intros M x H. apply (snd (member_zero_iff x)).
    apply (fst (monic_iff_kernel_pzero f) M). exact (fst (member_map_zero_iff f x) H).
  - intro M. apply (snd (monic_iff_kernel_pzero f)). intros d u H.
    apply (fst (member_zero_iff (member u))). apply M.
    exact (snd (member_map_zero_iff f (member u)) H).
Qed.

Theorem member_monic_injective {a b : C} (f : a ~> b) : Monic f ↔ MemberInjective f.
Proof using A.
  split.
  - intros M x y [t [u [v [U [V H]]]]]. exists t, u, v.
    split; [exact U | split; [exact V |]].
    apply (@monic C _ _ f M). simpl in H. now rewrite !comp_assoc.
  - intro J. apply (snd (member_monic_zero f)); intros x H. apply J.
    transitivity (member_zero b); [exact H | symmetry].
    apply member_map_zero.
Qed.

Theorem member_epic_surjective {a b : C} (f : a ~> b) : Epic f ↔ MemberSurjective f.
Proof using A.
  split.
  - intros E y. pose (P := abelian_pullback f (`2 y)).
    pose (x := member (pullback_fst _ _ P)). exists x.
    apply (member_cover (member_map f x) y (pullback_snd _ _ P)).
    + exact (abelian_pullback_epi (pullback_is_pullback _ _ P) E).
    + exact (pullback_commutes _ _ P).
  - intro J. destruct (J (member (@id C b))) as [x [t [u [v [U [V H]]]]]].
    apply (@epic_cancel C _ _ _ f (`2 x ∘ u)). refine (epic_respects_equiv v _ _ V).
    simpl in H. rewrite id_left in H. rewrite comp_assoc. now symmetry.
Defined.

Theorem member_zero_arrow {a b : C} (f : a ~> b) : f ≈ zero_mor ↔ MemberVanishes f.
Proof.
  split.
  - intros F x. apply (snd (member_map_zero_iff f x)). rewrite F; apply zero_mor_right.
  - intro V. pose (x := member (@id C a)).
    pose proof (fst (member_map_zero_iff f x) (V x)) as H.
    change (f ∘ id ≈ zero_mor) in H. now rewrite id_right in H.
Qed.

Definition MemberExact {a b c : C} (f : a ~> b) (g : b ~> c) :=
  (g ∘ f ≈ zero_mor) ∧ (∀ y : Member b, member_map g y ≡ₘ member_zero c →
    ∃ x : Member a, member_map f x ≡ₘ y).

Theorem member_exact_at {a b c : C} (f : a ~> b) (g : b ~> c) :
  ExactAt f g ↔ MemberExact f g.
Proof.
  split.
  - intro E. destruct (fst (exact_at_char f g) E) as [Z L]; split; [exact Z |].
    intros [d y] Y. destruct (L d y (fst (member_zero_iff _) Y)) as [u Hu].
    destruct (fst (member_epic_surjective _) (image_mediator_epic f) (member u)) as [x Hx].
    exists x. transitivity (member_map (abelian_image f) (member_map (abelian_image_med f) x)).
    + apply member_parallel. change (f ∘ `2 x ≈ abelian_image f ∘ (abelian_image_med f ∘ `2 x)).
      now rewrite comp_assoc, abelian_image_med_comm.
    + transitivity (member_map (abelian_image f) (member u)).
      * apply member_map_respects; [reflexivity | exact Hx].
      * apply member_parallel. exact Hu.
  - intros [Z L]. apply (snd (exact_at_zero_tests f g)); split; [exact Z |].
    pose (k := member (abelian_kernel g)).
    destruct (L k (snd (member_map_zero_iff g k) (kernel_comp_zero (abelian_kernel_is g)))) as [x Hx].
    apply (fst (member_map_zero_iff (abelian_coker f) k)).
    transitivity (member_map (abelian_coker f) (member_map f x)).
    + apply member_map_respects; [reflexivity | now symmetry].
    + apply (snd (member_map_zero_iff _ _)); simpl.
      rewrite comp_assoc, (cokernel_comp_zero (abelian_coker_is f)).
      apply zero_mor_right.
Defined.

(** There is no prescribed difference of two classes: the common
    epimorphisms aligning the representatives are part of the witness.
    The same difference works for every test map on either side. *)
Definition MemberDifference {b : C} (x y z : Member b) :=
  (∀ (c : C) (f : b ~> c), member_map f x ≡ₘ member_zero c →
     member_map f y ≡ₘ member_map f z) ∧
  (∀ (c : C) (h : b ~> c), member_map h y ≡ₘ member_zero c →
     member_map h x ≡ₘ member_negative (member_map h z)).

Theorem member_subtraction {b c : C} (g : b ~> c) (x y : Member b) :
  member_map g x ≡ₘ member_map g y →
  ∃ z : Member b, member_map g z ≡ₘ member_zero c ∧ MemberDifference x y z.
Proof.
  intros [t [u [v [U [V E]]]]]. pose (s := `2 x ∘ u); pose (r := `2 y ∘ v).
  pose (z := member (ab_difference r s)). exists z.
  pose (P := @additive_preadditive C abelian_additive). split.
  - apply (snd (member_map_zero_iff g z)). change (g ∘ ab_difference r s ≈ zero_mor).
    rewrite ab_difference_postcompose. transitivity (@pzero C P t c); [| apply pzero_zero_mor].
    apply (snd (ab_difference_zero_iff (A := Additive_AbEnriched abelian_additive) _ _)).
    unfold r, s. rewrite !comp_assoc. now symmetry.
  - split; intros d f H.
    + symmetry. apply (member_cover (member_map f z) (member_map f y) v V).
      change (f ∘ ab_difference r s ≈ (f ∘ `2 y) ∘ v).
      rewrite ab_difference_postcompose. unfold s. rewrite comp_assoc.
      pose proof (fst (member_map_zero_iff f x) H) as F.
      rewrite F, zero_mor_right, <- (@pzero_zero_mor C P _ t d). unfold P, ab_difference.
      rewrite abneg_pzero, padd_zero_right. unfold r; apply comp_assoc.
    + symmetry. apply (member_cover (member_negative (member_map f z)) (member_map f x) u U).
      change (abneg (f ∘ ab_difference r s) ≈ (f ∘ `2 x) ∘ u).
      rewrite ab_difference_postcompose. unfold r. rewrite comp_assoc.
      pose proof (fst (member_map_zero_iff f y) H) as F.
      rewrite F, zero_mor_right, <- (@pzero_zero_mor C P _ t d). unfold P, ab_difference.
      rewrite padd_zero_left, abneg_invol. unfold s; apply comp_assoc.
Defined.

Theorem member_rules {a b c : C} (f : a ~> b) (g : b ~> c) :
  (Monic f ↔ MemberReflectsZero f) ∧ (Monic f ↔ MemberInjective f) ∧
  (Epic g ↔ MemberSurjective g) ∧ (g ≈ zero_mor ↔ MemberVanishes g) ∧
  (ExactAt f g ↔ MemberExact f g) ∧ (∀ x y : Member b, member_map g x ≡ₘ member_map g y →
    ∃ z : Member b, member_map g z ≡ₘ member_zero c ∧ MemberDifference x y z).
Proof.
  exact (member_monic_zero f, (member_monic_injective f, (member_epic_surjective g,
    (member_zero_arrow g, (member_exact_at f g, member_subtraction g))))).
Qed.
End Rules.
