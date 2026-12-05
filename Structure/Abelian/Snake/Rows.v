Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Morphisms.
Require Import Category.Construction.Arrow.
Require Import Category.Construction.Arrow.Functor.
Require Import Category.Construction.Ses.Ladder.
Require Import Category.Instance.Fun.Kernels.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Additive.
Require Import Category.Structure.Equalizer.Difference.
Require Import Category.Structure.Kernel.
Require Import Category.Structure.Abelian.
Require Import Category.Structure.Abelian.Exact.
Require Import Category.Structure.Abelian.Member.Lift.

(** * The outer four positions of the ker–coker sequence (CWM, §VIII.4)

    Use the pointwise kernel and cokernel maps of the generic arrow:
    the two squares of a ladder already are arrows between its columns. *)
Section Squares.
Context {C : Category} {A : Abelian C}.
Context {a b a' b' : C} {f : a ~> b} {g : a' ~> b'}
  {s : a ~> a'} {t : b ~> b'} (H : g ∘ s ≈ t ∘ f).
Local Abbreviation vertical := (Arrow_generic Id[@Arrow C]).
Local Abbreviation square := (((s,t); H) : ((a,b);f) ~{@Arrow C}~> ((a',b');g)).
Definition kernel_square_map : abelian_kernel_obj f ~> abelian_kernel_obj g :=
  fun_kernel_map vertical square.
Definition coker_square_map : abelian_coker_obj f ~> abelian_coker_obj g :=
  fun_cokernel_map vertical square.
Lemma kernel_square_comm : abelian_kernel g ∘ kernel_square_map ≈ s ∘ abelian_kernel f.
Proof. exact (fun_kernel_map_commutes vertical square). Qed.
Lemma coker_square_comm : coker_square_map ∘ abelian_coker f ≈ abelian_coker g ∘ t.
Proof. exact (fun_cokernel_map_commutes vertical square). Qed.
End Squares.

Section Rows.
Context {C : Category} {A : Abelian C} {X Y : Ses A} (u : X ~{Ses A}~> Y).
Local Abbreviation f := (ses_left_map u).
Local Abbreviation g := (ses_middle_map u).
Local Abbreviation h := (ses_right_map u).
Local Abbreviation k := (@abelian_kernel C A _ _).
Local Abbreviation q := (@abelian_coker C A _ _).

Definition snake_kernel_in := kernel_square_map (symmetry (ses_left_square u)).
Definition snake_kernel_out := kernel_square_map (symmetry (ses_right_square u)).
Definition snake_coker_in := coker_square_map (symmetry (ses_left_square u)).
Definition snake_coker_out := coker_square_map (symmetry (ses_right_square u)).
Lemma snake_kernel_in_comm : k g ∘ snake_kernel_in ≈ ses_in X ∘ k f.
Proof. apply kernel_square_comm. Qed.
Lemma snake_kernel_out_comm : k h ∘ snake_kernel_out ≈ ses_out X ∘ k g.
Proof. apply kernel_square_comm. Qed.
Lemma snake_coker_in_comm : snake_coker_in ∘ q f ≈ q g ∘ ses_in Y.
Proof. apply coker_square_comm. Qed.
Lemma snake_coker_out_comm : snake_coker_out ∘ q g ≈ q h ∘ ses_out Y.
Proof. apply coker_square_comm. Qed.

Theorem snake_kernel_row : ShortLeftExact snake_kernel_in snake_kernel_out.
Proof.
  pose proof (short_exact_kernel (ses_exact X)) as K.
  pose proof (short_exact_kernel (ses_exact Y)) as K'.
  split.
  - apply (snd (exact_at_zero_left _)), (monic_cancel (f := k g)).
    apply (monic_respects_equiv _ _ (symmetry snake_kernel_in_comm)). exact (monic_compose (kernel_monic K) (kernel_monic (abelian_kernel_is f))).
  - apply (snd (exact_at_local_lift _ _)). split.
    + apply (@monic C _ _ _ (kernel_monic (abelian_kernel_is h))).
      rewrite comp_assoc, snake_kernel_out_comm, <- comp_assoc, snake_kernel_in_comm,
        comp_assoc, (kernel_comp_zero K), zero_mor_right, zero_mor_left. reflexivity.
    + intros z y H. assert (Z : ses_out X ∘ (k g ∘ y) ≈ zero_mor).
      { now rewrite comp_assoc, <- snake_kernel_out_comm, <- comp_assoc, H, zero_mor_left. }
      destruct (kernel_desc K _ Z) as [a Ha _].
      assert (F : f ∘ a ≈ zero_mor).
      { apply (@monic C _ _ _ (kernel_monic K')). rewrite comp_assoc, (ses_left_square u),
          <- comp_assoc, Ha, comp_assoc, (kernel_comp_zero (abelian_kernel_is g)), zero_mor_right, zero_mor_left.
        reflexivity. }
      destruct (kernel_desc (abelian_kernel_is f) a F) as [x Hx _].
      exists z, id, x. split; [apply id_epic |]. rewrite id_right.
      apply (@monic C _ _ _ (kernel_monic (abelian_kernel_is g))).
      now rewrite comp_assoc, snake_kernel_in_comm, <- comp_assoc, Hx.
Qed.

Theorem snake_coker_row : ShortRightExact snake_coker_in snake_coker_out.
Proof.
  pose proof (short_exact_kernel (ses_exact Y)) as K.
  pose proof (cokernel_epic (short_exact_cokernel (ses_exact X))) as E.
  split.
  - apply (snd (exact_at_local_lift _ _)). split.
    + apply (@epic C _ _ _ (cokernel_epic (abelian_coker_is f))).
      rewrite <- comp_assoc, snake_coker_in_comm, comp_assoc, snake_coker_out_comm,
        <- comp_assoc, (kernel_comp_zero K), zero_mor_left, zero_mor_right. reflexivity.
    + intros z y H. destruct (epic_local_lift _ (cokernel_epic (abelian_coker_is g)) y)
        as [t [v [b [V B]]]].
      assert (Z : q h ∘ (ses_out Y ∘ b) ≈ zero_mor).
      { now rewrite comp_assoc, <- snake_coker_out_comm, <- comp_assoc, B, comp_assoc, H, zero_mor_right. }
      destruct (coker_local_lift h _ Z) as [t' [v' [c [V' D]]]].
      destruct (epic_local_lift _ E c) as [t'' [v'' [a [V'' D']]]].
      pose (b' := (b ∘ v') ∘ v'').
      assert (Eq : ses_out Y ∘ b' ≈ ses_out Y ∘ (g ∘ a)).
      { unfold b'. rewrite !comp_assoc, (ses_right_square u), <- (comp_assoc h), D', comp_assoc, D.
        reflexivity. }
      destruct (kernel_desc K _ (ab_difference_killed _ _ _ Eq)) as [x Hx _].
      exists t'', ((v ∘ v') ∘ v''), (q f ∘ x).
      split; [exact (epi_compose (epi_compose V V') V'') |].
      rewrite comp_assoc, snake_coker_in_comm, <- comp_assoc, Hx.
      transitivity (q g ∘ b').
      * apply ab_difference_unchanged. now rewrite comp_assoc, (cokernel_comp_zero (abelian_coker_is g)), zero_mor_right.
      * unfold b'. now rewrite !comp_assoc, B.
  - apply (snd (exact_at_zero_right _)), (epic_cancel (g := q g)).
    apply (epic_respects_equiv _ _ (symmetry snake_coker_out_comm)). exact (epi_compose (cokernel_epic (abelian_coker_is h))
      (cokernel_epic (short_exact_cokernel (ses_exact Y)))).
Qed.
End Rows.
