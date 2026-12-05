Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Morphisms.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Additive.
Require Import Category.Structure.Equalizer.Difference.
Require Import Category.Structure.Kernel.
Require Import Category.Structure.Abelian.
Require Import Category.Structure.Abelian.Exact.
Require Import Category.Structure.Abelian.Member.Lift.
Require Import Category.Structure.Abelian.Snake.Rows.

(** * The kernel–cokernel sequence of a composite (CWM, §VIII.4, Ex. 6)

    The two squares from [f] to [g ∘ f] and from [g ∘ f] to [g]
    induce four of the five arrows. Between them sits the inclusion
    of [Ker g] followed by the projection onto [Coker f]. No condition
    on the composite is needed. *)
Section Composite.
Context {C : Category} {A : Abelian C} {a b c : C} (f : a ~> b) (g : b ~> c).
Local Abbreviation gf := (g ∘ f).
Local Abbreviation k := (@abelian_kernel C A _ _).
Local Abbreviation q := (@abelian_coker C A _ _).

Definition composite_kernel_in :=
  kernel_square_map (f := f) (g := gf) (s := id) (t := g) (id_right gf).
Definition composite_kernel_out :=
  kernel_square_map (f := gf) (g := g) (s := f) (t := id) (symmetry (id_left gf)).
Definition composite_boundary := q f ∘ k g.
Definition composite_coker_in :=
  coker_square_map (f := f) (g := gf) (s := id) (t := g) (id_right gf).
Definition composite_coker_out :=
  coker_square_map (f := gf) (g := g) (s := f) (t := id) (symmetry (id_left gf)).

Lemma composite_kernel_in_leg : k gf ∘ composite_kernel_in ≈ k f.
Proof. etransitivity; [apply kernel_square_comm | apply id_left]. Qed.
Lemma composite_kernel_out_leg : k g ∘ composite_kernel_out ≈ f ∘ k gf.
Proof. apply kernel_square_comm. Qed.
Lemma composite_coker_in_leg : composite_coker_in ∘ q f ≈ q gf ∘ g.
Proof. apply coker_square_comm. Qed.
Lemma composite_coker_out_leg : composite_coker_out ∘ q gf ≈ q g.
Proof. etransitivity; [apply coker_square_comm | apply id_right]. Qed.

Lemma composite_kernel_row : ShortLeftExact composite_kernel_in composite_kernel_out.
Proof.
  split.
  - apply (snd (exact_at_zero_left _)), (monic_cancel (f := k gf)).
    apply (monic_respects_equiv _ _ (symmetry composite_kernel_in_leg)). exact (kernel_monic (abelian_kernel_is f)).
  - apply (snd (exact_at_local_lift _ _)). split.
    + apply (@monic C _ _ _ (kernel_monic (abelian_kernel_is g))).
      rewrite comp_assoc, composite_kernel_out_leg, <- comp_assoc, composite_kernel_in_leg,
        (kernel_comp_zero (abelian_kernel_is f)), zero_mor_left. reflexivity.
    + intros z y H. assert (Z : f ∘ (k gf ∘ y) ≈ zero_mor).
      { now rewrite comp_assoc, <- composite_kernel_out_leg, <- comp_assoc, H, zero_mor_left. }
      destruct (kernel_desc (abelian_kernel_is f) _ Z) as [x X _].
      exists z, id, x. split; [apply id_epic |]. rewrite id_right.
      apply (@monic C _ _ _ (kernel_monic (abelian_kernel_is gf))). now rewrite comp_assoc, composite_kernel_in_leg.
Qed.

Lemma composite_exact_kernel : ExactAt composite_kernel_out composite_boundary.
Proof.
  unfold composite_boundary. apply (snd (exact_at_local_lift _ _)). split.
  - rewrite <- comp_assoc, composite_kernel_out_leg, comp_assoc, (cokernel_comp_zero (abelian_coker_is f)).
    apply zero_mor_right.
  - intros z y H. rewrite <- comp_assoc in H.
    destruct (coker_local_lift f _ H) as [t [e [x [E X]]]].
    assert (Z : gf ∘ x ≈ zero_mor).
    { rewrite <- comp_assoc, X, !comp_assoc, (kernel_comp_zero (abelian_kernel_is g)), !zero_mor_right. reflexivity. }
    destruct (kernel_desc (abelian_kernel_is gf) x Z) as [v V _].
    exists t, e, v. split; [exact E |]. apply (@monic C _ _ _ (kernel_monic (abelian_kernel_is g))).
    rewrite comp_assoc, composite_kernel_out_leg, <- comp_assoc, V, X. apply comp_assoc_sym.
Qed.

Lemma composite_exact_cokernel : ExactAt composite_boundary composite_coker_in.
Proof.
  unfold composite_boundary. apply (snd (exact_at_local_lift _ _)). split.
  - rewrite comp_assoc, composite_coker_in_leg, <- comp_assoc, (kernel_comp_zero (abelian_kernel_is g)).
    apply zero_mor_left.
  - intros z y H. destruct (epic_local_lift _ (cokernel_epic (abelian_coker_is f)) y) as [t [e [b' [E B]]]].
    assert (Z : q gf ∘ (g ∘ b') ≈ zero_mor).
    { now rewrite comp_assoc, <- composite_coker_in_leg, <- comp_assoc, B, comp_assoc, H, zero_mor_right. }
    destruct (coker_local_lift gf _ Z) as [s [p [a' [P D]]]].
    assert (Eq : g ∘ (b' ∘ p) ≈ g ∘ (f ∘ a')).
    { rewrite !comp_assoc. symmetry; exact D. }
    destruct (kernel_desc (abelian_kernel_is g) _ (ab_difference_killed _ _ _ Eq)) as [v V _].
    exists s, (e ∘ p), v. split; [exact (epi_compose E P) |].
    rewrite <- comp_assoc, V. transitivity (q f ∘ (b' ∘ p)).
    + apply ab_difference_unchanged. rewrite comp_assoc, (cokernel_comp_zero (abelian_coker_is f)). apply zero_mor_right.
    + now rewrite !comp_assoc, B.
Qed.

Lemma composite_coker_row : ShortRightExact composite_coker_in composite_coker_out.
Proof.
  split.
  - apply (snd (exact_at_local_lift _ _)). split.
    + apply (@epic C _ _ _ (cokernel_epic (abelian_coker_is f))).
      rewrite <- comp_assoc, composite_coker_in_leg, comp_assoc, composite_coker_out_leg,
        (cokernel_comp_zero (abelian_coker_is g)), zero_mor_right. reflexivity.
    + intros z y H. destruct (epic_local_lift _ (cokernel_epic (abelian_coker_is gf)) y) as [t [e [c' [E D]]]].
      assert (Z : q g ∘ c' ≈ zero_mor).
      { now rewrite <- composite_coker_out_leg, <- comp_assoc, D, comp_assoc, H, zero_mor_right. }
      destruct (coker_local_lift g c' Z) as [s [p [b' [P B]]]].
      exists s, (e ∘ p), (q f ∘ b'). split; [exact (epi_compose E P) |].
      rewrite comp_assoc, composite_coker_in_leg, <- comp_assoc, B. now rewrite !comp_assoc, D.
  - apply (snd (exact_at_zero_right _)), (epic_cancel (g := q gf)).
    apply (epic_respects_equiv _ _ (symmetry composite_coker_out_leg)). exact (cokernel_epic (abelian_coker_is g)).
Qed.

Theorem composite_ker_coker_sequence :
  ShortLeftExact composite_kernel_in composite_kernel_out ∧
  ExactAt composite_kernel_out composite_boundary ∧ ExactAt composite_boundary composite_coker_in ∧
  ShortRightExact composite_coker_in composite_coker_out.
Proof. exact (composite_kernel_row, (composite_exact_kernel, (composite_exact_cokernel, composite_coker_row))). Qed.
End Composite.
