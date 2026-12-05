Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Morphisms.
Require Import Category.Theory.Isomorphism.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Preadditive.
Require Import Category.Structure.Additive.
Require Import Category.Structure.Biproduct.
Require Import Category.Structure.Kernel.
Require Import Category.Structure.Abelian.
Require Import Category.Structure.Abelian.Exact.
Require Import Category.Construction.Ses.
Require Import Category.Instance.Ab.Character.Finite.
Require Import Category.Instance.Ab.Finite.Abelian.

Section Rows.
Context {C : Category} {A : Abelian C} (X Y : Ses A).

(** Supply only the first square. Descent through the source quotient
    produces the third component and faithfulness gives uniqueness. *)
Example p553_complete_square (a : ses_left X ~> ses_left Y) (b : ses_middle X ~> ses_middle Y)
  (E : ses_in Y ∘ a ≈ b ∘ ses_in X) :
  ∃! u : X ~{Ses A}~> Y, (ses_left_map u ≈ a) ∧ (ses_middle_map u ≈ b).
Proof.
  assert (Z : (ses_out Y ∘ b) ∘ ses_in X ≈ zero_mor).
  { now rewrite <- comp_assoc, <- E, comp_assoc,
      (kernel_comp_zero (short_exact_kernel (ses_exact Y))), zero_mor_right. }
  destruct (cokernel_desc (short_exact_cokernel (ses_exact X)) _ Z) as [c H _].
  exists (ses_ladder a b c E (symmetry H)); [split; reflexivity |].
  intros u [_ U]; apply ses_middle_ext; symmetry; exact U.
Qed.

Example p553_difference_columns (u v : X ~{Ses A}~> Y) :
  (ses_left_map (psub u v) ≈ psub (ses_left_map u) (ses_left_map v)) ∧
  (ses_middle_map (psub u v) ≈ psub (ses_middle_map u) (ses_middle_map v)) ∧
  (ses_right_map (psub u v) ≈ psub (ses_right_map u) (ses_right_map v)).
Proof. split; [reflexivity | split; reflexivity]. Qed.

Let B := biproduct X Y.
Example p553_sum_legs :
  (ses_in (biproduct_obj B) ≈ Biproduct.bimap (biproduct _ _) (biproduct _ _) (ses_in X) (ses_in Y)) ∧
  (ses_out (biproduct_obj B) ≈ Biproduct.bimap (biproduct _ _) (biproduct _ _) (ses_out X) (ses_out Y)).
Proof. split; reflexivity. Qed.
End Rows.

Section Shear.
Let T : FinAb := (ZMod2; ZMod2Finite).
Local Notation "'S'" := (Ses FinAb_Abelian).
Let X : S := ses_on_left T.
Let Y : S := ses_on_right T.
Let B := biproduct X Y.
Let s : Y ~{S}~> X := ses_switch T.
Let shear : biproduct_obj B ~{S}~> biproduct_obj B := padd id (bi_inl B ∘ s ∘ bi_exr B).

(** The upper-right entry of the shear of the two elementary rows is
    the switch, not zero: its middle map fixes true in ℤ/2. *)
Example p553_shear_entry : bi_exl B ∘ shear ∘ bi_inr B ≈ s.
Proof.
  unfold shear. rewrite compose_padd_left, compose_padd_right, id_right, bi_exl_inr.
  rewrite <- (pzero_zero_mor (C := S)), padd_zero_left.
  now rewrite !comp_assoc, bi_exl_inl, id_left, <- comp_assoc, bi_exr_inr, id_right.
Qed.

Example p553_shear_nonzero : bi_exl B ∘ shear ∘ bi_inr B ≈ zero_mor → False.
Proof.
  intro E. assert (D : s ≈ @pzero S (@Ses_Preadditive FinAb FinAb_Abelian) Y X).
  { etransitivity; [symmetry; exact p553_shear_entry |].
    etransitivity; [exact E | symmetry; apply pzero_zero_mor]. }
  pose proof (@ses_middle_congr FinAb FinAb_Abelian Y X _ _ D) as H.
  discriminate (H true).
Qed.

Example p553_bimorphism_not_iso : Bimorphic s ∧ (IsIsomorphism s → False).
Proof.
  split; [exact (ses_switch_bimorphic T) | intro I].
  refine (ses_switch_no_right_inverse T _ _ (@is_right_inverse S Y X s I)).
  intro H; discriminate (H true).
Qed.
End Shear.
