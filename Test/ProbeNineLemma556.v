Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Morphisms.
Require Import Category.Construction.Ses.Ladder.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Additive.
Require Import Category.Structure.Biproduct.
Require Import Category.Structure.Kernel.
Require Import Category.Structure.Abelian.
Require Import Category.Structure.Abelian.Exact.
Require Import Category.Structure.Abelian.Member.
Require Import Category.Structure.Abelian.Member.Equivalence.
Require Import Category.Structure.Abelian.Member.Lift.
Require Import Category.Structure.Abelian.NineLemma.
Require Import Category.Instance.Sets.
Require Import Category.Instance.CMon.
Require Import Category.Instance.Ab.Character.Finite.
Require Import Category.Instance.Ab.Finite.Abelian.

Section Consequences.
Context {C : Category} {A : Abelian C} {X Y Z : Ses A}
  (u : X ~{Ses A}~> Y) (v : Y ~{Ses A}~> Z).
Example p556_cover_top (M : ShortExact (ses_middle_map u) (ses_middle_map v))
  (B : ShortExact (ses_right_map u) (ses_right_map v)) (y : Member (ses_left Z)) :
  ∃ x : Member (ses_left Y), member_map (ses_left_map v) x ≡ₘ y :=
  fst (member_epic_surjective _) (cokernel_epic (short_exact_cokernel (fst (nine_lemma u v) M B))) y.
Example p556_descend_bottom (T : ShortExact (ses_left_map u) (ses_left_map v))
  (M : ShortExact (ses_middle_map u) (ses_middle_map v)) {d : C}
  (h : ses_right Y ~> d) (H : h ∘ ses_right_map u ≈ zero_mor) :
  ∃! k : ses_right Z ~> d, k ∘ ses_right_map v ≈ h :=
  cokernel_desc (short_exact_cokernel (nine_bottom_from_snake u v T M)) h H.
End Consequences.

Section Composite.
Context {C : Category} {A : Abelian C} {a b c : C} (f : a ~> b) (g : b ~> c).
Example p556_lift_cycle {z : C} (y : z ~> abelian_kernel_obj g)
  (H : composite_boundary f g ∘ y ≈ zero_mor) : LocalLift (composite_kernel_out f g) y :=
  snd (fst (exact_at_local_lift _ _) (fst (snd (composite_ker_coker_sequence f g)))) z y H.
Example p556_lift_class {z : C} (y : z ~> abelian_coker_obj f)
  (H : composite_coker_in f g ∘ y ≈ zero_mor) : LocalLift (composite_boundary f g) y :=
  snd (fst (exact_at_local_lift _ _) (fst (snd (snd (composite_ker_coker_sequence f g))))) z y H.
End Composite.

Section Plane.
Let T : FinAb := (ZMod2; ZMod2Finite).
Let D := FinAb_Biproduct T T.
Local Abbreviation i := (bi_inl D).
Local Abbreviation j := (bi_inr D).
Local Abbreviation p := (bi_exl D).
Local Abbreviation q := (bi_exr D).
Local Abbreviation S := (Ses FinAb_Abelian).

(** A concrete short exact column ℤ/2 → (ℤ/2)² → ℤ/2, using the
    first axis and second projection. A cycle (a,0) lifts to a. *)
Let plane_exact : ShortExact i q.
Proof.
  split; [apply (snd (exact_at_zero_left _)), sections_are_monic; exists p; apply bi_exl_inl | split].
  - apply (snd (member_exact_at i q)); split; [apply bi_exr_inl |].
    intros [t y] H. exists (member (p ∘ y)). apply member_parallel. intro a. split; [reflexivity |].
    symmetry; exact ((fst (member_map_zero_iff q (member y)) H) a).
  - apply (snd (exact_at_zero_right _)), retractions_are_epic. exists j; apply bi_exr_inr.
Qed.
Let X : S := ses_on_right T.
Let Y : S := ses_row plane_exact.
Let Z : S := ses_on_left T.
Let u := @ses_ladder FinAb FinAb_Abelian X Y zero_mor j id
  (transitivity (zero_mor_left i) (symmetry (zero_mor_left j)))
  (transitivity (bi_exr_inr D) (symmetry (id_left id))).
Let v : Y ~{S}~> Z.
Proof.
  refine (@ses_ladder FinAb FinAb_Abelian Y Z id p zero_mor _ _).
  - etransitivity; [apply id_left | symmetry; exact (bi_exl_inl D)].
  - etransitivity; [apply zero_mor_right | symmetry; apply zero_mor_right].
Defined.

(** Apply the middle nine lemma to the given arrows. Any map into the
    plane whose first coordinate vanishes factors uniquely through its
    second axis. *)
Example p556_second_axis_kernel {z : FinAb} (h : z ~{FinAb}~> finab_product T T)
  (H : p ∘ h ≈ zero_mor) : ∃! k : z ~{FinAb}~> T, j ∘ k ≈ h :=
  kernel_desc (short_exact_kernel (nine_middle_from_snake u v (ses_exact (ses_on_right T))
    (ses_exact (ses_on_left T)) (bi_exl_inr D))) h H.

(** Changing only the middle component of v to the codiagonal preserves
    both squares and both outside exact rows, but sends the incoming
    generator to true, not zero. *)
Let shear : Y ~{S}~> Z.
Proof.
  refine (@ses_ladder FinAb FinAb_Abelian Y Z id (bi_codiag D) zero_mor _ _).
  - etransitivity; [apply id_left | symmetry; apply bi_copair_inl].
  - etransitivity; [apply zero_mor_right | symmetry; apply zero_mor_right].
Defined.
Example p556_middle_needs_complex :
  ShortExact (ses_left_map u) (ses_left_map shear) ∧ ShortExact (ses_right_map u) (ses_right_map shear) ∧
  (ShortExact (ses_middle_map u) (ses_middle_map shear) → False).
Proof.
  split; [exact (ses_exact (ses_on_right T)) | split; [exact (ses_exact (ses_on_left T)) |]].
  intro E. pose proof (kernel_comp_zero (short_exact_kernel E)) as H.
  change (bi_codiag D ∘ j ≈ zero_mor) in H.
  assert (N : id[T] ≈ zero_mor) by (etransitivity; [symmetry; apply (bi_copair_inr D id id) | exact H]).
  discriminate (N true).
Qed.

(** For the composable first inclusion i and first projection p, read
    Ker(p) and Coker(i) on the second axis. The boundary is identity
    there even though the original composite p ∘ i is also identity. *)
Let cycle := kernel_desc (abelian_kernel_is p) j (bi_exl_inr D).
Let readout := cokernel_desc (abelian_coker_is i) q (bi_exr_inl D).
Example p556_axis_boundary : unique_obj readout ∘ (composite_boundary i p ∘ unique_obj cycle) ≈ id[T].
Proof.
  unfold composite_boundary. rewrite <- (comp_assoc (abelian_coker i)), (unique_property cycle),
    comp_assoc, (unique_property readout). apply bi_exr_inr.
Qed.
Example p556_boundary_nonzero : composite_boundary i p ≈ zero_mor → False.
Proof. intro H. pose proof p556_axis_boundary as V. rewrite H, zero_mor_right, zero_mor_left in V. discriminate (V true). Qed.
End Plane.
