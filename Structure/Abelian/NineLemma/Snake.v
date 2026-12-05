Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Morphisms.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Subobject.Quotient.
Require Import Category.Construction.Opposite.
Require Import Category.Construction.Ses.Ladder.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Additive.
Require Import Category.Structure.Equalizer.Fork.
Require Import Category.Structure.Kernel.
Require Import Category.Structure.Pullback.Reduction.
Require Import Category.Structure.Abelian.
Require Import Category.Structure.Abelian.Exact.
Require Import Category.Structure.Abelian.Exact.Transport.
Require Import Category.Structure.Abelian.Member.Lift.
Require Import Category.Structure.Abelian.Snake.
Require Import Category.Structure.Abelian.FiveLemma.

(** * Completing the kernel and cokernel rows

    In the ker–coker sequence of a ladder [w], an epic left vertical
    makes its cokernel a zero object. Thus the arrow into that cokernel
    vanishes, and exactness makes the preceding kernel map epic. Dually
    a monic right vertical makes the first cokernel map monic. *)
Section Ends.
Context {C : Category} {A : Abelian C} {X Y : Ses A} (w : X ~{Ses A}~> Y).

Lemma snake_kernel_short_exact (E : Epic (ses_left_map w)) :
  ShortExact (snake_kernel_in w) (snake_kernel_out w).
Proof.
  destruct (snake_lemma w) as [[L M] [N _]]. split; [exact L | split; [exact M |]].
  apply (snd (exact_at_zero_right _)).
  pose (f := ses_left_map w). pose (q := abelian_coker f).
  assert (Z : q ≈ zero_mor) by exact (fst (epic_iff_cokernel_pzero f) E _ _ (cokernel_comp_zero (abelian_coker_is f))).
  assert (I : id[abelian_coker_obj f] ≈ zero_mor).
  { apply (@epic C _ _ q (cokernel_epic (abelian_coker_is f))). transitivity q; [apply id_left |]. etransitivity; [exact Z | symmetry; apply zero_mor_right]. }
  assert (D : snake_connecting w ≈ zero_mor).
  { transitivity (id ∘ snake_connecting w); [symmetry; apply id_left |].
    etransitivity; [apply compose_respects; [exact I | reflexivity] | apply zero_mor_right]. }
  destruct (snd (fst (exact_at_local_lift _ _) N) _ id (transitivity (id_right _) D)) as [t [p [x [P H]]]].
  rewrite id_left in H. apply (epic_cancel (g := x)); exact (epic_respects_equiv _ _ (symmetry H) P).
Qed.

Lemma snake_coker_short_exact (M : Monic (ses_right_map w)) :
  ShortExact (snake_coker_in w) (snake_coker_out w).
Proof.
  destruct (snake_lemma w) as [_ [_ [N R]]]. split; [| exact R].
  apply (snd (exact_at_zero_left _)), (snd (monic_iff_kernel_pzero _)).
  pose (h := ses_right_map w). pose (k := abelian_kernel h).
  assert (Z : k ≈ zero_mor) by exact (fst (monic_iff_kernel_pzero h) M _ _ (kernel_comp_zero (abelian_kernel_is h))).
  assert (I : id[abelian_kernel_obj h] ≈ zero_mor).
  { apply (@monic C _ _ k (kernel_monic (abelian_kernel_is h))). transitivity k; [apply id_right |]. etransitivity; [exact Z | symmetry; apply zero_mor_left]. }
  assert (D : snake_connecting w ≈ zero_mor).
  { transitivity (snake_connecting w ∘ id); [symmetry; apply id_right |].
    etransitivity; [apply compose_respects; [reflexivity | exact I] | apply zero_mor_left]. }
  intros t y H. destruct (snd (fst (exact_at_local_lift _ _) N) t y H) as [s [p [x [P J]]]].
  apply (@epic C _ _ _ P). now rewrite <- J, D, !zero_mor_right.
Qed.
End Ends.

(** [equalizer_unique] is the actual comparison of forks, also in the
    opposite category. Use its commuting leg in both orientations; a
    bare isomorphism between the objects would not identify the rows. *)
Local Lemma equalizer_comparison_leg {C : Category} {a b s t : C}
  {f g : a ~> b} {i : s ~> a} {j : t ~> a}
  (K : IsEqualizer f g s i) (L : IsEqualizer f g t j) :
  j ∘ to (equalizer_unique f g K L) ≈ i.
Proof. exact (unique_property (eq_desc L i (fork_eq K))). Qed.

Section Grid.
Context {C : Category} {A : Abelian C} {X Y Z : Ses A}
  (u : X ~{Ses A}~> Y) (v : Y ~{Ses A}~> Z).
Local Abbreviation T := (ShortExact (ses_left_map u) (ses_left_map v)).
Local Abbreviation M := (ShortExact (ses_middle_map u) (ses_middle_map v)).
Local Abbreviation B := (ShortExact (ses_right_map u) (ses_right_map v)).

Let kernel_column (W : Ses A) : abelian_kernel_obj (ses_out W) ≅ ses_left W :=
  equalizer_unique _ _ (abelian_kernel_is _) (short_exact_kernel (ses_exact W)).
Local Lemma kernel_column_leg (W : Ses A) : ses_in W ∘ to (kernel_column W) ≈ abelian_kernel (ses_out W).
Proof. apply equalizer_comparison_leg. Qed.

Let coker_column (W : Ses A) : abelian_coker_obj (ses_in W) ≅ ses_right W :=
  Iso_of_op_Iso (@equalizer_unique (C^op) _ _ _ _ _ _ _ _
    (IsEqualizer_op_of_IsCoequalizer (short_exact_cokernel (ses_exact W)))
    (IsEqualizer_op_of_IsCoequalizer (abelian_coker_is (ses_in W)))).
Local Lemma coker_column_leg (W : Ses A) : to (coker_column W) ∘ abelian_coker (ses_in W) ≈ ses_out W.
Proof. exact (equalizer_comparison_leg (IsEqualizer_op_of_IsCoequalizer (short_exact_cokernel (ses_exact W)))
    (IsEqualizer_op_of_IsCoequalizer (abelian_coker_is (ses_in W)))). Qed.

Theorem nine_top_from_snake (m : M) (b : B) : T.
Proof.
  pose (w := ses_ladder (X := ses_row m) (Y := ses_row b) (ses_out X) (ses_out Y) (ses_out Z)
    (symmetry (ses_right_square u)) (symmetry (ses_right_square v))).
  refine (short_exact_transport_iso (kernel_column X) (kernel_column Y) (kernel_column Z) _ _
    (snake_kernel_short_exact w (cokernel_epic (short_exact_cokernel (ses_exact X))))).
  - apply (@monic C _ _ _ (kernel_monic (short_exact_kernel (ses_exact Y)))).
    rewrite !comp_assoc, (ses_left_square u), <- (comp_assoc (ses_middle_map u)), !kernel_column_leg.
    symmetry; exact (snake_kernel_in_comm w).
  - apply (@monic C _ _ _ (kernel_monic (short_exact_kernel (ses_exact Z)))).
    rewrite !comp_assoc, (ses_left_square v), <- (comp_assoc (ses_middle_map v)), !kernel_column_leg.
    symmetry; exact (snake_kernel_out_comm w).
Qed.

Theorem nine_bottom_from_snake (t : T) (m : M) : B.
Proof.
  pose (w := ses_ladder (X := ses_row t) (Y := ses_row m) (ses_in X) (ses_in Y) (ses_in Z)
    (symmetry (ses_left_square u)) (symmetry (ses_left_square v))).
  refine (short_exact_transport_iso (coker_column X) (coker_column Y) (coker_column Z) _ _
    (snake_coker_short_exact w (kernel_monic (short_exact_kernel (ses_exact Z))))).
  - apply (@epic C _ _ _ (cokernel_epic (abelian_coker_is (ses_in X)))).
    rewrite <- !comp_assoc, coker_column_leg. transitivity (ses_out Y ∘ ses_middle_map u); [symmetry; apply ses_right_square |].
    symmetry. etransitivity; [apply compose_respects; [reflexivity | exact (snake_coker_in_comm w)] |].
    transitivity ((to (coker_column Y) ∘ abelian_coker (ses_in Y)) ∘ ses_middle_map u); [apply comp_assoc |].
    apply compose_respects; [apply coker_column_leg | reflexivity].
  - apply (@epic C _ _ _ (cokernel_epic (abelian_coker_is (ses_in Y)))).
    rewrite <- !comp_assoc, coker_column_leg. transitivity (ses_out Z ∘ ses_middle_map v); [symmetry; apply ses_right_square |].
    symmetry. etransitivity; [apply compose_respects; [reflexivity | exact (snake_coker_out_comm w)] |].
    transitivity ((to (coker_column Z) ∘ abelian_coker (ses_in Z)) ∘ ses_middle_map v); [apply comp_assoc |].
    apply compose_respects; [apply coker_column_leg | reflexivity].
Qed.

(** Apply the short five lemma to the first column and the kernel row
    of [v]. The middle composite must vanish in order even to form
    the middle comparison; its invertibility is the conclusion. *)
Theorem nine_middle_from_snake (t : T) (b : B) (H : ses_middle_map v ∘ ses_middle_map u ≈ zero_mor) : M.
Proof.
  pose (rows := snake_kernel_short_exact v (cokernel_epic (short_exact_cokernel t))).
  pose (l := equalizer_unique _ _ (short_exact_kernel t) (abelian_kernel_is (ses_left_map v))).
  pose (r := equalizer_unique _ _ (short_exact_kernel b) (abelian_kernel_is (ses_right_map v))).
  pose (m := kernel_desc (abelian_kernel_is (ses_middle_map v)) (ses_middle_map u) H).
  pose proof (equalizer_comparison_leg (short_exact_kernel t) (abelian_kernel_is _)) as L.
  pose proof (equalizer_comparison_leg (short_exact_kernel b) (abelian_kernel_is _)) as R.
  change (abelian_kernel (ses_left_map v) ∘ to l ≈ ses_left_map u) in L.
  change (abelian_kernel (ses_right_map v) ∘ to r ≈ ses_right_map u) in R.
  assert (F : snake_kernel_in v ∘ to l ≈ unique_obj m ∘ ses_in X).
  { apply (@monic C _ _ _ (kernel_monic (abelian_kernel_is (ses_middle_map v)))).
    rewrite !comp_assoc, (snake_kernel_in_comm v), <- (comp_assoc (ses_in Y)), L, (unique_property m). apply ses_left_square. }
  assert (G : snake_kernel_out v ∘ unique_obj m ≈ to r ∘ ses_out X).
  { apply (@monic C _ _ _ (kernel_monic (abelian_kernel_is (ses_right_map v)))).
    rewrite !comp_assoc, (snake_kernel_out_comm v), <- (comp_assoc (ses_out Y)), (unique_property m), R. apply ses_right_square. }
  pose (w := ses_ladder (X := X) (Y := ses_row rows) (to l) (unique_obj m) (to r) F G).
  pose (i := IsIsoToIso _ (short_five_lemma_iso w
    (@Build_IsIsomorphism C _ _ _ (from l) (iso_to_from l) (iso_from_to l))
    (@Build_IsIsomorphism C _ _ _ (from r) (iso_to_from r) (iso_from_to r)))).
  assert (D : abelian_kernel (ses_middle_map v) ∘ to i ≈ ses_middle_map u) by exact (unique_property m).
  split; [apply (snd (exact_at_zero_left _)) | split].
  - exact (monic_respects_equiv _ _ D (monic_compose (kernel_monic (abelian_kernel_is _)) (iso_to_monic i))).
  - pose proof (snd (short_left_exact_iff_kernel _ _) (abelian_kernel_is (ses_middle_map v))) as K.
    refine (exact_at_transport_iso (iso_sym i) iso_id iso_id _ _ (snd K)).
    + change (ses_middle_map u ∘ from i ≈ id ∘ abelian_kernel (ses_middle_map v)).
      now rewrite <- D, <- comp_assoc, iso_to_from, id_right, id_left.
    + change (ses_middle_map v ∘ id ≈ id ∘ ses_middle_map v). now rewrite id_right, id_left.
  - apply (snd (exact_at_zero_right _)), (snd (short_five_lemma v));
      [exact (cokernel_epic (short_exact_cokernel t)) | exact (cokernel_epic (short_exact_cokernel b))].
Qed.
End Grid.
