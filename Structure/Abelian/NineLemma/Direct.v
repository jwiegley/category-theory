Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Morphisms.
Require Import Category.Construction.Ses.Ladder.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Additive.
Require Import Category.Structure.AbCategory.
Require Import Category.Structure.Coequalizer.
Require Import Category.Structure.Equalizer.Difference.
Require Import Category.Structure.Kernel.
Require Import Category.Structure.Abelian.
Require Import Category.Structure.Abelian.Exact.
Require Import Category.Structure.Abelian.Member.Lift.
Require Import Category.Structure.Abelian.FiveLemma.

(** * The direct 3×3 chase (Mac Lane, CWM, §VIII.4, Exercise 5)

    Read the three short exact sequences [X,Y,Z] as columns. Two
    composable ladders then supply the nine objects and all four
    commuting squares without a new diagram type. The outer rows need
    no complex hypothesis. For the middle row its own zero composite
    is essential: the two outside composites do not determine it. *)
Section Direct.
Context {C : Category} {A : Abelian C} {X Y Z : Ses A}
  (u : X ~{Ses A}~> Y) (v : Y ~{Ses A}~> Z).
Local Abbreviation u0 := (ses_left_map u).
Local Abbreviation u1 := (ses_middle_map u).
Local Abbreviation u2 := (ses_right_map u).
Local Abbreviation v0 := (ses_left_map v).
Local Abbreviation v1 := (ses_middle_map v).
Local Abbreviation v2 := (ses_right_map v).
Local Abbreviation iX := (ses_in X).
Local Abbreviation iY := (ses_in Y).
Local Abbreviation iZ := (ses_in Z).
Local Abbreviation pX := (ses_out X).
Local Abbreviation pY := (ses_out Y).
Local Abbreviation KX := (short_exact_kernel (ses_exact X)).
Local Abbreviation KY := (short_exact_kernel (ses_exact Y)).
Local Abbreviation KZ := (short_exact_kernel (ses_exact Z)).
Local Abbreviation PX := (cokernel_epic (short_exact_cokernel (ses_exact X))).
Local Abbreviation PY := (cokernel_epic (short_exact_cokernel (ses_exact Y))).
Local Abbreviation PZ := (cokernel_epic (short_exact_cokernel (ses_exact Z))).

Section Top.
Context (M : ShortExact u1 v1) (B : ShortExact u2 v2).
Local Abbreviation KM := (short_exact_kernel M).
Local Abbreviation KB := (short_exact_kernel B).

Lemma nine_top_left_exact : ShortLeftExact u0 v0.
Proof using Type M B.
  split.
  - apply (snd (exact_at_zero_left _)), (monic_cancel (f := iY)).
    apply (monic_respects_equiv _ _ (symmetry (ses_left_square u))).
    exact (monic_compose (kernel_monic KM) (kernel_monic KX)).
  - apply (snd (exact_at_local_lift _ _)). split.
    + apply (@monic C _ _ _ (kernel_monic KZ)).
      rewrite comp_assoc, (ses_left_square v), <- comp_assoc, (ses_left_square u),
        comp_assoc, (kernel_comp_zero KM), zero_mor_right, zero_mor_left. reflexivity.
    + intros t y H. assert (F : v1 ∘ (iY ∘ y) ≈ zero_mor).
      { now rewrite comp_assoc, <- (ses_left_square v), <- comp_assoc, H, zero_mor_left. }
      destruct (kernel_desc KM _ F) as [b D _].
      assert (K : pX ∘ b ≈ zero_mor).
      { apply (@monic C _ _ _ (kernel_monic KB)).
        rewrite comp_assoc, <- (ses_right_square u), <- comp_assoc, D, comp_assoc,
          (kernel_comp_zero KY), zero_mor_right, zero_mor_left. reflexivity. }
      destruct (kernel_desc KX b K) as [a E _].
      exists t, id, a. split; [apply id_epic |]. rewrite id_right.
      apply (@monic C _ _ _ (kernel_monic KY)).
      now rewrite comp_assoc, (ses_left_square u), <- comp_assoc, E.
Qed.

Theorem nine_top_direct : ShortExact u0 v0.
Proof using Type M B.
  destruct nine_top_left_exact as [L E]. split; [exact L | split; [exact E |]].
  apply (snd (exact_at_zero_right _)).
  destruct (epic_local_lift v1 (cokernel_epic (short_exact_cokernel M)) iZ) as [t [e [b [P D]]]].
  assert (F : v2 ∘ (pY ∘ b) ≈ zero_mor).
  { rewrite comp_assoc, <- (ses_right_square v), <- comp_assoc, D, comp_assoc,
      (kernel_comp_zero KZ). apply zero_mor_right. }
  destruct (kernel_desc KB _ F) as [a N _].
  destruct (epic_local_lift pX PX a) as [s [r [x [R H]]]].
  assert (Eq : pY ∘ (b ∘ r) ≈ pY ∘ (u1 ∘ x)).
  { rewrite (comp_assoc pY u1), (ses_right_square u), <- (comp_assoc u2), H, (comp_assoc u2), N. apply comp_assoc. }
  destruct (kernel_desc KY _ (ab_difference_killed _ _ _ Eq)) as [m V _].
  assert (T : v0 ∘ m ≈ e ∘ r).
  { apply (@monic C _ _ _ (kernel_monic KZ)). rewrite comp_assoc, (ses_left_square v), <- comp_assoc, V.
    transitivity (v1 ∘ (b ∘ r)).
    - apply ab_difference_unchanged. rewrite comp_assoc, (kernel_comp_zero KM). apply zero_mor_right.
    - now rewrite !comp_assoc, D. }
  apply (epic_cancel (g := m)). exact (epic_respects_equiv _ _ (symmetry T) (epi_compose P R)).
Qed.
End Top.

Section Bottom.
Context (T : ShortExact u0 v0) (M : ShortExact u1 v1).
Local Abbreviation KT := (short_exact_kernel T).
Local Abbreviation KM := (short_exact_kernel M).
Local Abbreviation QM := (short_exact_cokernel M).

Lemma nine_bottom_right_exact : ShortRightExact u2 v2.
Proof using Type T M.
  assert (V : Epic v2).
  { apply (epic_cancel (g := pY)). apply (epic_respects_equiv _ _ (ses_right_square v)).
    exact (epi_compose PZ (cokernel_epic QM)). }
  apply (snd (short_right_exact_iff_cokernel _ _)). unshelve refine {| cofork := _ |}.
  - rewrite zero_mor_left. apply (@epic C _ _ _ PX).
    rewrite <- comp_assoc, <- (ses_right_square u), comp_assoc, <- (ses_right_square v),
      <- comp_assoc, (kernel_comp_zero KM), zero_mor_left, zero_mor_right. reflexivity.
  - intros t h H. rewrite zero_mor_left in H.
    assert (E : (h ∘ pY) ∘ u1 ≈ zero_mor).
    { rewrite <- comp_assoc, (ses_right_square u), comp_assoc, H. apply zero_mor_right. }
    destruct (cokernel_desc QM _ E) as [n N _].
    assert (F : n ∘ iZ ≈ zero_mor).
    { apply (@epic C _ _ _ (cokernel_epic (short_exact_cokernel T))).
      rewrite <- comp_assoc, (ses_left_square v), comp_assoc, N, <- comp_assoc,
        (kernel_comp_zero KY), zero_mor_left, zero_mor_right. reflexivity. }
    destruct (cokernel_desc (short_exact_cokernel (ses_exact Z)) n F) as [m K _].
    assert (D : m ∘ v2 ≈ h).
    { apply (@epic C _ _ _ PY). now rewrite <- comp_assoc, <- (ses_right_square v), comp_assoc, K. }
    refine {| unique_obj := m; unique_property := D |}.
    intros l J. apply (@epic C _ _ _ V). now rewrite D, J.
Qed.

Theorem nine_bottom_direct : ShortExact u2 v2.
Proof using Type T M.
  split; [| exact nine_bottom_right_exact]. apply (snd (exact_at_zero_left _)), (snd (monic_iff_kernel_pzero u2)).
  intros t x H. destruct (epic_local_lift pX PX x) as [s [e [b [P D]]]].
  assert (F : pY ∘ (u1 ∘ b) ≈ zero_mor).
  { now rewrite comp_assoc, (ses_right_square u), <- comp_assoc, D, comp_assoc, H, zero_mor_right. }
  destruct (kernel_desc KY _ F) as [m N _].
  assert (L : v0 ∘ m ≈ zero_mor).
  { apply (@monic C _ _ _ (kernel_monic KZ)).
    rewrite comp_assoc, (ses_left_square v), <- comp_assoc, N, comp_assoc,
      (kernel_comp_zero KM), zero_mor_right, zero_mor_left. reflexivity. }
  destruct (kernel_desc KT _ L) as [a J _].
  assert (K : iX ∘ a ≈ b).
  { apply (@monic C _ _ _ (kernel_monic KM)). now rewrite comp_assoc, <- (ses_left_square u), <- comp_assoc, J. }
  apply (@epic C _ _ _ P). rewrite <- D, <- K, comp_assoc, (kernel_comp_zero KX), !zero_mor_right. reflexivity.
Qed.
End Bottom.

Section Middle.
Context (T : ShortExact u0 v0) (B : ShortExact u2 v2) (H : v1 ∘ u1 ≈ zero_mor).

Theorem nine_middle_direct : ShortExact u1 v1.
Proof using Type T B H.
  split; [apply (snd (exact_at_zero_left _)), (fst (short_five_lemma u));
           [exact (kernel_monic (short_exact_kernel T)) | exact (kernel_monic (short_exact_kernel B))] |].
  split; [| apply (snd (exact_at_zero_right _)), (snd (short_five_lemma v));
            [exact (cokernel_epic (short_exact_cokernel T)) | exact (cokernel_epic (short_exact_cokernel B))]].
  apply (snd (exact_at_zero_tests _ _)). split; [exact H |].
  pose (k := abelian_kernel v1). pose (q := abelian_coker u1).
  assert (D : v1 ∘ k ≈ zero_mor) by exact (kernel_comp_zero (abelian_kernel_is v1)).
  assert (Q : q ∘ u1 ≈ zero_mor) by exact (cokernel_comp_zero (abelian_coker_is u1)).
  assert (F : v2 ∘ (pY ∘ k) ≈ zero_mor).
  { now rewrite comp_assoc, <- (ses_right_square v), <- comp_assoc, D, zero_mor_left. }
  destruct (kernel_desc (short_exact_kernel B) _ F) as [a J _].
  destruct (epic_local_lift pX PX a) as [s [e [b [P N]]]].
  assert (Eq : pY ∘ (k ∘ e) ≈ pY ∘ (u1 ∘ b)).
  { rewrite (comp_assoc pY u1), (ses_right_square u), <- (comp_assoc u2), N, (comp_assoc u2), J. apply comp_assoc. }
  pose (d := ab_difference (A := Additive_AbEnriched abelian_additive) (k ∘ e) (u1 ∘ b)).
  destruct (kernel_desc KY d (ab_difference_killed _ _ _ Eq)) as [y U _].
  assert (V : v0 ∘ y ≈ zero_mor).
  { apply (@monic C _ _ _ (kernel_monic KZ)). rewrite comp_assoc, (ses_left_square v), <- comp_assoc, U, zero_mor_left.
    transitivity (v1 ∘ (k ∘ e)).
    - apply ab_difference_unchanged. now rewrite comp_assoc, H, zero_mor_right.
    - now rewrite comp_assoc, D, zero_mor_right. }
  destruct (kernel_desc (short_exact_kernel T) y V) as [x G _].
  change (q ∘ k ≈ zero_mor). apply (@epic C _ _ _ P). rewrite <- comp_assoc, zero_mor_right.
  transitivity (q ∘ d).
  - symmetry. apply ab_difference_unchanged. now rewrite comp_assoc, Q, zero_mor_right.
  - rewrite <- U, <- G, (comp_assoc iY u0), (ses_left_square u), <- (comp_assoc u1), comp_assoc, Q.
    apply zero_mor_right.
Qed.
End Middle.
End Direct.
