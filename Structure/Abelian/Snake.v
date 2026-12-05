Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Morphisms.
Require Import Category.Construction.Ses.Ladder.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Additive.
Require Import Category.Structure.Equalizer.Difference.
Require Import Category.Structure.Kernel.
Require Import Category.Structure.Abelian.
Require Import Category.Structure.Abelian.Exact.
Require Import Category.Structure.Abelian.Member.Lift.
Require Export Category.Structure.Abelian.Snake.Rows.
Require Export Category.Structure.Abelian.Snake.Connecting.
Require Export Category.Structure.Abelian.Snake.Natural.

(** * The snake lemma (Mac Lane, CWM, §VIII.4, Lemma 5 and Exercise 3)

    Given a ladder of short exact rows with verticals [f,g,h], the
    connecting map joins the kernel and cokernel rows. To lift a cycle
    at [Ker h], correct a middle representative by subtracting an image
    from the left. At [Coker f] lift first through the cokernel of [f],
    then locally through [g]. Only epic refinements of the domains of
    these representatives are used. *)
Section Exactness.
Context {C : Category} {A : Abelian C} {X Y : Ses A} (u : X ~{Ses A}~> Y).
Local Abbreviation f := (ses_left_map u).
Local Abbreviation g := (ses_middle_map u).
Local Abbreviation h := (ses_right_map u).
Local Abbreviation k := (@abelian_kernel C A _ _).
Local Abbreviation q := (@abelian_coker C A _ _).
Local Abbreviation δ := (snake_connecting u).

Lemma snake_exact_kernel : ExactAt (snake_kernel_out u) δ.
Proof.
  apply (snd (exact_at_local_lift _ _)). split.
  - transitivity (q f ∘ (zero_mor : abelian_kernel_obj g ~> ses_left Y)); [| apply zero_mor_left].
    apply (snake_zigzag u _ (k g) _ (symmetry (snake_kernel_out_comm u))).
    now rewrite (kernel_comp_zero (abelian_kernel_is g)), zero_mor_left.
  - intros z w H. destruct (snake_local_zigzag u w) as [t [v [b [a [V [E [F D]]]]]]].
    assert (Z : q f ∘ a ≈ zero_mor) by (now rewrite <- D, comp_assoc, H, zero_mor_right).
    destruct (coker_local_lift f a Z) as [s [r [l [R L]]]].
    pose (x := b ∘ r). pose (y := ses_in X ∘ l).
    assert (Eq : g ∘ x ≈ g ∘ y).
    { unfold x, y. rewrite !comp_assoc, F, <- (ses_left_square u), <- !comp_assoc, L. reflexivity. }
    destruct (kernel_desc (abelian_kernel_is g) _ (ab_difference_killed _ _ _ Eq)) as [m M _].
    exists s, (v ∘ r), m. split; [exact (epi_compose V R) |].
    apply (@monic C _ _ _ (kernel_monic (abelian_kernel_is h))).
    rewrite comp_assoc, (snake_kernel_out_comm u), <- comp_assoc, M.
    transitivity (ses_out X ∘ x).
    + apply ab_difference_unchanged. unfold y. rewrite comp_assoc,
        (kernel_comp_zero (short_exact_kernel (ses_exact X))). apply zero_mor_right.
    + unfold x. rewrite comp_assoc, E. now rewrite !comp_assoc.
Qed.

Lemma snake_exact_cokernel : ExactAt δ (snake_coker_in u).
Proof.
  apply (snd (exact_at_local_lift _ _)). split.
  - destruct (snake_local_zigzag u id) as [t [v [b [a [V [_ [F D]]]]]]].
    rewrite id_left in D. apply (@epic C _ _ _ V).
    rewrite <- comp_assoc, D, comp_assoc, (snake_coker_in_comm u), <- comp_assoc,
      <- F, comp_assoc, (cokernel_comp_zero (abelian_coker_is g)), !zero_mor_right. reflexivity.
  - intros z w H. destruct (epic_local_lift _ (cokernel_epic (abelian_coker_is f)) w)
      as [t [v [a [V D]]]].
    assert (Z : q g ∘ (ses_in Y ∘ a) ≈ zero_mor).
    { now rewrite comp_assoc, <- (snake_coker_in_comm u), <- comp_assoc, D, comp_assoc, H, zero_mor_right. }
    destruct (coker_local_lift g _ Z) as [s [r [b [R F]]]].
    assert (K : h ∘ (ses_out X ∘ b) ≈ zero_mor).
    { rewrite comp_assoc, <- (ses_right_square u), <- comp_assoc, F, !comp_assoc,
        (kernel_comp_zero (short_exact_kernel (ses_exact Y))), !zero_mor_right. reflexivity. }
    destruct (kernel_desc (abelian_kernel_is h) _ K) as [l L _].
    exists s, (v ∘ r), l. split; [exact (epi_compose V R) |].
    transitivity (q f ∘ (a ∘ r)).
    + apply (snake_zigzag u _ b _ (symmetry L)). now rewrite comp_assoc.
    + now rewrite !comp_assoc, D.
Qed.

(** Exact at each of the six indicated objects, with zeros at both ends:
    [0 → Ker f → Ker g → Ker h → Coker f → Coker g → Coker h → 0]. *)
Theorem snake_lemma :
  ShortLeftExact (snake_kernel_in u) (snake_kernel_out u) ∧
  ExactAt (snake_kernel_out u) δ ∧ ExactAt δ (snake_coker_in u) ∧
  ShortRightExact (snake_coker_in u) (snake_coker_out u).
Proof. exact (snake_kernel_row u, (snake_exact_kernel, (snake_exact_cokernel, snake_coker_row u))). Qed.
End Exactness.
