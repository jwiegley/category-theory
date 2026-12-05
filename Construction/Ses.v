Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Morphisms.
Require Import Category.Structure.Terminal.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Preadditive.
Require Import Category.Structure.Preadditive.ZeroObject.
Require Import Category.Structure.Additive.
Require Import Category.Structure.Biproduct.
Require Import Category.Structure.Biproduct.Functor.
Require Import Category.Structure.Semiadditive.
Require Import Category.Structure.Abelian.
Require Import Category.Structure.Abelian.Exact.Biproduct.
Require Export Category.Construction.Ses.Ladder.

(** Mac Lane, CWM, §VIII.4. The zero row and the direct sum of rows
    are computed componentwise. Add and negate ladders in each column;
    bilinearity of composition gives their squares. Equality of middle
    components suffices to verify the additive laws and uniqueness. *)
Section SesAdditive.
Context {C : Category} {A : Abelian C}.
Local Notation "'S'" := (Ses A).

Definition ses_add {X Y : S} (u v : X ~{S}~> Y) : X ~{S}~> Y.
Proof.
  refine (ses_ladder (padd (ses_left_map u) (ses_left_map v))
    (padd (ses_middle_map u) (ses_middle_map v)) (padd (ses_right_map u) (ses_right_map v)) _ _).
  - now rewrite compose_padd_left, compose_padd_right, (ses_left_square u), (ses_left_square v).
  - now rewrite compose_padd_left, compose_padd_right, (ses_right_square u), (ses_right_square v).
Defined.

Definition ses_zero_arrow (X Y : S) : X ~{S}~> Y.
Proof.
  refine (@ses_ladder C A X Y pzero pzero pzero _ _);
    now rewrite compose_pzero_left, compose_pzero_right.
Defined.

Definition Ses_Preadditive : Preadditive S.
Proof.
  refine (@Build_Preadditive S (@ses_add) ses_zero_arrow _ _ _ _ _ _ _ _).
  - intros X Y f g E u v F; apply ses_middle_ext, padd_respects;
      now apply ses_middle_congr.
  - intros; apply ses_middle_ext, padd_assoc.
  - intros; apply ses_middle_ext, padd_comm.
  - intros; apply ses_middle_ext, padd_zero_left.
  - intros; apply ses_middle_ext, compose_padd_left.
  - intros; apply ses_middle_ext, compose_padd_right.
  - intros; apply ses_middle_ext, compose_pzero_left.
  - intros; apply ses_middle_ext, compose_pzero_right.
Defined.

Definition ses_neg {X Y : S} (u : X ~{S}~> Y) : X ~{S}~> Y.
Proof.
  refine (ses_ladder (pneg (ses_left_map u)) (pneg (ses_middle_map u)) (pneg (ses_right_map u)) _ _).
  - now rewrite compose_pneg_left, compose_pneg_right, (ses_left_square u).
  - now rewrite compose_pneg_left, compose_pneg_right, (ses_right_square u).
Defined.

Definition ses_zero_row : S := ses_on_right zero_obj.

Definition Ses_Terminal : @Terminal S.
Proof.
  refine (@Build_Terminal S ses_zero_row (fun X => ses_zero_arrow X ses_zero_row) _).
  intros; apply ses_middle_ext, (@one_unique C zero_terminal).
Defined.

Definition Ses_Zero : ZeroObject S := @preadditive_zero_from_terminal S Ses_Preadditive Ses_Terminal.

(** Two commuting squares induce one on the copairs. *)
Local Lemma copair_square {x y x' y' d e : C}
  (U : Biproduct x y) (V : Biproduct x' y') {i : x ~> x'} {j : y ~> y'}
  {f : x ~> d} {g : y ~> d} {f' : x' ~> e} {g' : y' ~> e} {h : d ~> e}
  (H : h ∘ f ≈ f' ∘ i) (K : h ∘ g ≈ g' ∘ j) :
  h ∘ bi_copair U f g ≈ bi_copair V f' g' ∘ Biproduct.bimap U V i j.
Proof.
  apply (bi_copair_eq U (h ∘ f) (h ∘ g)).
  - now rewrite <- comp_assoc, bi_copair_inl.
  - now rewrite <- comp_assoc, bi_copair_inr.
  - now rewrite <- comp_assoc, (bimap_inl U V i j), comp_assoc, (bi_copair_inl V f' g'), H.
  - now rewrite <- comp_assoc, (bimap_inr U V i j), comp_assoc, (bi_copair_inr V f' g'), K.
Qed.

Section Sum.
Context (X Y : S).
Let L := biproduct (ses_left X) (ses_left Y).
Let M := biproduct (ses_middle X) (ses_middle Y).
Let R := biproduct (ses_right X) (ses_right Y).

Definition ses_sum : S := ses_row (short_exact_biproduct L M R (ses_exact X) (ses_exact Y)).

Local Definition in1 : X ~{S}~> ses_sum := @ses_ladder C A X ses_sum
  (bi_inl L) (bi_inl M) (bi_inl R) (bimap_inl L M _ _) (bimap_inl M R _ _).
Local Definition in2 : Y ~{S}~> ses_sum := @ses_ladder C A Y ses_sum
  (bi_inr L) (bi_inr M) (bi_inr R) (bimap_inr L M _ _) (bimap_inr M R _ _).
Local Definition pr1 : ses_sum ~{S}~> X := @ses_ladder C A ses_sum X
  (bi_exl L) (bi_exl M) (bi_exl R) (symmetry (bimap_exl L M _ _)) (symmetry (bimap_exl M R _ _)).
Local Definition pr2 : ses_sum ~{S}~> Y := @ses_ladder C A ses_sum Y
  (bi_exr L) (bi_exr M) (bi_exr R) (symmetry (bimap_exr L M _ _)) (symmetry (bimap_exr M R _ _)).

(** Copair ladders by taking their ambient copair in every column.
    Restricting to either summand recovers the corresponding square. *)
Local Definition ses_copair {T : S} (u : X ~{S}~> T) (v : Y ~{S}~> T) : ses_sum ~{S}~> T.
Proof.
  refine (@ses_ladder C A ses_sum T (bi_copair L (ses_left_map u) (ses_left_map v))
    (bi_copair M (ses_middle_map u) (ses_middle_map v)) (bi_copair R (ses_right_map u) (ses_right_map v)) _ _).
  - exact (copair_square L M (ses_left_square u) (ses_left_square v)).
  - exact (copair_square M R (ses_right_square u) (ses_right_square v)).
Defined.

Local Lemma ses_copair_unique {T : S} (u : X ~{S}~> T) (v : Y ~{S}~> T)
  (w : ses_sum ~{S}~> T) (H : w ∘ in1 ≈ u) (K : w ∘ in2 ≈ v) : ses_copair u v ≈ w.
Proof.
  apply ses_middle_ext.
  apply (bi_copair_unique M (ses_middle_map u) (ses_middle_map v) (ses_middle_map w)).
  - exact (@ses_middle_congr C A X T (w ∘ in1) u H).
  - exact (@ses_middle_congr C A Y T (w ∘ in2) v K).
Qed.

Definition Ses_Biproduct : @Biproduct S Ses_Zero X Y.
Proof.
  apply (@CoproductBridge.biproduct_of_coproduct S Ses_Zero Ses_Preadditive X Y ses_sum in1 in2 pr1 pr2).
  - apply ses_middle_ext, bi_exl_inl.
  - apply ses_middle_ext, bi_exr_inr.
  - rewrite <- (@pzero_zero_mor S Ses_Preadditive Ses_Zero). apply ses_middle_ext.
    transitivity (@zero_mor C _ (ses_middle Y) (ses_middle X)); [apply bi_exl_inr | symmetry; apply pzero_zero_mor].
  - rewrite <- (@pzero_zero_mor S Ses_Preadditive Ses_Zero). apply ses_middle_ext.
    transitivity (@zero_mor C _ (ses_middle X) (ses_middle Y)); [apply bi_exr_inl | symmetry; apply pzero_zero_mor].
  - intros T u v. exists (ses_copair u v).
    + split; apply ses_middle_ext; [apply bi_copair_inl | apply bi_copair_inr].
    + intros w [E F]; exact (ses_copair_unique u v w E F).
Defined.
End Sum.

#[export] Instance Ses_Additive : Additive S.
Proof.
  refine (@Build_Additive S Ses_Zero Ses_Preadditive (@Build_HasBiproducts S Ses_Zero Ses_Biproduct)
    (@ses_neg) _ _).
  - intros X Y u v E; apply ses_middle_ext, pneg_respects, ses_middle_congr, E.
  - intros; apply ses_middle_ext, padd_pneg.
Defined.
End SesAdditive.

(** Exercise 7. The identity on x gives a ladder from (0,x,x) to
    (x,x,0). Its middle map is invertible, so faithfulness reflects
    monicity and epicity. But a right inverse would factor the identity
    on the left copy of x through zero. *)
Section Obstruction.
Context {C : Category} {A : Abelian C}.
Local Notation "'S'" := (Ses A).

Definition ses_switch (x : C) : ses_on_right x ~{S}~> ses_on_left x.
Proof.
  refine (@ses_ladder C A (ses_on_right x) (ses_on_left x) zero_mor id zero_mor _ _);
    reflexivity.
Defined.

Lemma ses_switch_bimorphic (x : C) : Bimorphic (ses_switch x).
Proof.
  split.
  - exact (@faithful_reflects_epic S C (@SesMiddle C A) SesMiddle_Faithful _ _ (ses_switch x) (id_epic x)).
  - exact (@faithful_reflects_monic S C (@SesMiddle C A) SesMiddle_Faithful _ _ (ses_switch x) (id_monic x)).
Qed.

Lemma ses_switch_no_right_inverse (x : C) (N : id[x] ≈ zero_mor → False)
  (r : ses_on_left x ~{S}~> ses_on_right x) : ses_switch x ∘ r ≈ id → False.
Proof.
  intro E; apply N. transitivity ((zero_mor : zero_obj ~> x) ∘ ses_left_map r).
  - symmetry; exact (fst (fst E)).
  - apply zero_mor_right.
Qed.

Theorem ses_not_abelian (x : C) (N : id[x] ≈ zero_mor → False) : Abelian S → False.
Proof.
  intros D. destruct (ses_switch_bimorphic x) as [E M].
  pose (I := @abelian_balanced S D _ _ (ses_switch x) M E).
  exact (ses_switch_no_right_inverse x N _ (@is_right_inverse S _ _ _ I)).
Qed.
End Obstruction.
