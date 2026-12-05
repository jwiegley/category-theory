Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Morphisms.
Require Import Category.Theory.Isomorphism.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Preadditive.
Require Import Category.Structure.Biproduct.
Require Import Category.Structure.Additive.
Require Import Category.Structure.Abelian.
Require Import Category.Structure.Abelian.Exact.
Require Import Category.Structure.Abelian.Member.
Require Import Category.Structure.Abelian.FiveLemma.
Require Import Category.Construction.Ses.Ladder.
Require Import Category.Instance.Sets.
Require Import Category.Instance.CMon.
Require Import Category.Instance.Ab.Character.Finite.
Require Import Category.Instance.Ab.Finite.Abelian.

Section Short.
Context {C : Category} {A : Abelian C} {X Y : Ses A} (u : X ~{Ses A}~> Y).

Example p554_cancel_middle (L : Monic (ses_left_map u)) (R : Monic (ses_right_map u))
  {t : C} (v : t ~> ses_middle X) (V : ses_middle_map u ∘ v ≈ zero_mor) : v ≈ zero_mor :=
  fst (monic_iff_kernel_pzero _) (fst (short_five_lemma u) L R) t v V.

Example p554_cover_middle (L : Epic (ses_left_map u)) (R : Epic (ses_right_map u))
  (y : Member (ses_middle Y)) : ∃ x : Member (ses_middle X), member_map (ses_middle_map u) x ≡ₘ y :=
  fst (member_epic_surjective _) (snd (short_five_lemma u) L R) y.

(** The inverse on the middle objects commutes with the inverses on
    the ends: for example its restriction to the given subobject is
    the inverse of the original left vertical. *)
Example p554_inverse_on_subobject (L : IsIsomorphism (ses_left_map u))
  (R : IsIsomorphism (ses_right_map u)) :
  from (IsIsoToIso _ (short_five_lemma_iso u L R)) ∘ ses_in Y ≈
  ses_in X ∘ from (IsIsoToIso _ L).
Proof.
  pose (M := IsIsoToIso _ (short_five_lemma_iso u L R)).
  apply (@monic C _ _ _ (iso_to_monic M)).
  change (to M ∘ (from M ∘ ses_in Y) ≈ to M ∘ (ses_in X ∘ from (IsIsoToIso _ L))).
  rewrite (comp_assoc (to M) (from M)), (iso_to_from M), id_left, comp_assoc.
  change (ses_in Y ≈ (ses_middle_map u ∘ ses_in X) ∘ from (IsIsoToIso _ L)).
  now rewrite <- (ses_left_square u), <- comp_assoc, (iso_to_from (IsIsoToIso _ L)), id_right.
Qed.
End Short.

Section Periodic.
(** In every position take B = (ℤ/2)² and the same nonzero differential
    d(x,y) = (y,0). With identities in the other columns, the middle
    shear h(x,y) = (x+y,y) makes both squares commute: h ∘ d ≈ d ≈ d ∘ h.
    Exactness is explicit: (x,0) has preimage (0,x). *)
Let T : FinAb := (ZMod2; ZMod2Finite).
Let B := finab_product T T.
Let D := FinAb_Biproduct T T.
Let d : B ~{FinAb}~> B := bi_inl D ∘ bi_exr D.
Let h : B ~{FinAb}~> B := padd id d.
Let dd : d ∘ d ≈ zero_mor.
Proof. intro z; split; reflexivity. Qed.
Let exact_d : ExactAt d d.
Proof.
  apply (snd (member_exact_at d d)); split; [exact dd |].
  intros [t y] H. exists (member ((bi_inr D ∘ bi_exl D) ∘ y)).
  apply member_parallel. intro v; split; [reflexivity |]. symmetry.
  exact (fst ((fst (member_map_zero_iff d (member y)) H) v)).
Qed.
Let left_square : d ∘ id ≈ h ∘ d.
Proof. intros [x y]; destruct x, y; split; reflexivity. Qed.
Let right_square : d ∘ h ≈ id ∘ d.
Proof. intros [x y]; destruct x, y; split; reflexivity. Qed.
Let end_square : d ∘ id ≈ id ∘ d.
Proof. now rewrite id_right, id_left. Qed.
Let I : IsIsomorphism (@id FinAb B) := abelian_balanced _ (id_monic B) (id_epic B).
Let H := five_lemma exact_d exact_d exact_d exact_d exact_d exact_d
  end_square left_square right_square end_square I I I I.

Example p554_inverse_value :
  (`1 (from (IsIsoToIso h H))) (true, true) ≈ (false, true).
Proof. exact (iso_from_to (IsIsoToIso h H) (false, true)). Qed.

Example p554_nontrivial_ladder : (d ≈ zero_mor → False) ∧ (h ≈ id → False).
Proof. split; intro E; discriminate (fst (E (false, true))). Qed.

(** Enlarge only the far source on the left and the far target on the
    right. The four-column chases still apply, though neither of these
    outer verticals is invertible. *)
Let K := FinAb_Biproduct B T.
Let pr := bi_exl K.
Let j := bi_inl K.
Let F : Epic pr.
Proof. apply retractions_are_epic; exists j; exact (bi_exl_inl K). Qed.
Let J : Monic j.
Proof. apply sections_are_monic; exists pr; exact (bi_exl_inl K). Qed.
Example p554_one_sided_ends :
  (Monic h ∧ Epic h) ∧ ((Monic pr → False) ∧ (Epic j → False)).
Proof.
  split; split.
  - refine (four_lemma_monic exact_d exact_d (f1 := pr) (p := d ∘ pr) _ left_square right_square _
      F (id_monic B) (id_monic B)).
    + symmetry; apply id_left.
    + now rewrite comp_assoc, dd, zero_mor_right.
  - refine (four_lemma_epic exact_d exact_d left_square right_square (f4 := j) (r' := j ∘ d) _ _
      (id_epic B) (id_epic B) J).
    + apply id_right.
    + now rewrite <- comp_assoc, dd, zero_mor_left.
  - intro M. pose proof (fst (monic_iff_kernel_pzero pr) M T (bi_inr K) (bi_exl_inr K)) as Z.
    discriminate (snd (Z true)).
  - intro E. pose proof (fst (epic_iff_cokernel_pzero j) E T (bi_exr K) (bi_exr_inl K)) as Z.
    discriminate (Z ((false, false), true)).
Qed.
End Periodic.
