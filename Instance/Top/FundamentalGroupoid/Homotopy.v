(** Homotopies induce natural isomorphisms (#2058; Mathlib,
    FundamentalGroupoid/InducedMaps). The certificate of joint continuity
    gives both the path traced by a point and a square for each path.
    Comparing the two routes around that square proves naturality, relative
    to the endpoints. This also supplies exactly the congruence premise of
    [QuotientLift], so a homotopy equivalence acts by an equivalence via the
    existing isomorphism in [Toph]. No cylinder functor or choice is needed. *)

Require Import Stdlib.Reals.Rdefinitions.
Require Import Stdlib.Reals.Raxioms.
Require Import Stdlib.Reals.RIneq.
Require Import Stdlib.Reals.Rbasic_fun.
Require Import Stdlib.micromega.Lra.
Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Top.
Require Import Category.Instance.Top.Interval.
Require Import Category.Instance.Top.FundamentalGroupoid.
Require Import Category.Instance.Top.Homotopy.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Equivalence.
Require Import Category.Construction.Quotient.
Require Import Category.Instance.Fun.
Require Import Category.Instance.Grpd.
Require Import Category.Instance.Top.FundamentalGroupoid.Functor.
Require Import Category.Instance.Top.FundamentalGroupoid.Product.

Open Scope R_scope.

Section HomotopyTracks.
Context {X Y : TopSpace} {f g : X ~{Top}~> Y} (H : Homotopy f g).

Definition htpy_track_map (x : X) : I_Top ~{Top}~> Y.
Proof using H.
  unshelve refine (@Build_ContinuousMorphism I_Top Y
    (@Build_SetoidMorphism (top_carrier I_Top) _ (top_carrier Y) _ (fun t => H x t) _) _).
  - intros t t' et; exact (htpy_proper H x x t t' (reflexivity x) et).
  - intros V HV t ht.
    destruct (htpy_cont H V HV x t ht) as [r [rpos [U [_ [hx hball]]]]].
    exists r; split; [exact rpos|intros s hs; exact (hball x s hx hs)].
Defined.

#[export] Instance htpy_track_map_respects : Proper (equiv ==> equiv) htpy_track_map.
Proof using H.
  intros x y e t; exact (htpy_proper H x y t t e eq_refl).
Qed.

Definition htpy_track (x : X) : Path Y (f x) (g x) :=
  {| path_map := htpy_track_map x; path_src := htpy_zero H x; path_tgt := htpy_one H x |}.

Definition htpy_path_square {a b : X} (p : Path X a b) : Sq_Top ~{Top}~> Y.
Proof using H.
  unshelve refine (@Build_ContinuousMorphism Sq_Top Y
    (@Build_SetoidMorphism (top_carrier Sq_Top) _ (top_carrier Y) _
      (fun z : BS_Sq => H (path_map p (bs_fst z)) (bs_snd z)) _) _).
  - intros z w [e1 e2]; apply htpy_proper; [exact (proper_morphism (path_map p) _ _ e1)|exact e2].
  - intros V HV z hz.
    destruct (htpy_cont H V HV (path_map p (bs_fst z)) (bs_snd z) hz)
      as [r [rpos [U [HU [hx hball]]]]].
    destruct (continuity (path_map p) U HU (bs_fst z) hx) as [d [dpos hd]].
    exists (Rmin r d); split; [apply Rmin_pos; assumption|].
    intros w e; apply hball.
    + apply hd.
      eapply Rle_lt_trans; [apply Sq_t_lip|].
      eapply Rlt_le_trans; [exact e|apply Rmin_r].
    + eapply Rle_lt_trans; [apply Sq_s_lip|].
      eapply Rlt_le_trans; [exact e|apply Rmin_l].
Defined.
End HomotopyTracks.

(** At time zero run along the bottom, then up the right edge. At time
    one run up the left, then across the top. Interpolate in each coordinate. *)
Local Definition across := Sq_hmap rf_dbl rf_dbl' 2 two_pos
  rf_dbl_lo rf_dbl_hi rf_dbl'_lo rf_dbl'_hi rf_dbl_lip rf_dbl'_lip.
Local Definition upward := Sq_hmap rf_dbl' rf_dbl 2 two_pos
  rf_dbl'_lo rf_dbl'_hi rf_dbl_lo rf_dbl_hi rf_dbl'_lip rf_dbl_lip.
Local Definition sweep := ball_prod_pair BS_I BS_I across upward.

Local Lemma boundary_route {Y : TopSpace} {a b c : Y}
  (p : Path Y a b) (q : Path Y b c) (k : Ipt → Ipt → Y)
  (proper : ∀ t s t' s', ival t = ival t' → ival s = ival s' → k t s ≈ k t' s')
  (first : ∀ t, k t I_zero ≈ path_map p t) (second : ∀ s, k I_one s ≈ path_map q s)
  (t : Ipt) : k (I_dbl t) (I_dbl' t) ≈ path_map (path_concat p q) t.
Proof.
  destruct (Rle_dec (ival t) (1/2)) as [le|gt].
  - transitivity (k (I_dbl t) I_zero).
    + apply proper; [reflexivity|rewrite I_dbl'_eval, Rmax_right, ival_I_zero; lra].
    + transitivity (path_map p (I_dbl t)); [apply first|].
      symmetry; apply path_concat_first; [exact le|rewrite I_dbl_eval, Rmin_left; lra].
  - transitivity (k I_one (I_dbl' t)).
    + apply proper; [rewrite I_dbl_eval, Rmin_right, ival_I_one; lra|reflexivity].
    + transitivity (path_map q (I_dbl' t)); [apply second|].
      symmetry; apply path_concat_second; [lra|rewrite I_dbl'_eval, Rmax_left; lra].
Qed.

Lemma square_boundary {Y : TopSpace} {a b c d : Y}
  (F : Sq_Top ~{Top}~> Y) (p : Path Y a b) (q : Path Y b d)
  (r : Path Y a c) (u : Path Y c d)
  (bot : ∀ t, F (sq_pt t I_zero) ≈ path_map p t)
  (right : ∀ s, F (sq_pt I_one s) ≈ path_map q s)
  (left : ∀ s, F (sq_pt I_zero s) ≈ path_map r s)
  (top : ∀ t, F (sq_pt t I_one) ≈ path_map u t) :
  PathHomotopy (path_concat p q) (path_concat r u).
Proof.
  refine (@Build_ArrowHomotopy Y a d _ _ (F ∘[Top] sweep) _ _ _ _).
  - intro t; transitivity (F (sq_pt (I_dbl t) (I_dbl' t))).
    + change (F (sweep (sq_pt t I_zero)) ≈ F (sq_pt (I_dbl t) (I_dbl' t))).
      apply Sqap.
      * change (ival (across (sq_pt t I_zero)) = ival (I_dbl t)).
        unfold across; rewrite Sq_hmap_eval, sq_pt_t, sq_pt_s, ival_I_zero, I_dbl_eval; unfold rf_dbl; lra.
      * change (ival (upward (sq_pt t I_zero)) = ival (I_dbl' t)).
        unfold upward; rewrite Sq_hmap_eval, sq_pt_t, sq_pt_s, ival_I_zero, I_dbl'_eval; unfold rf_dbl'; lra.
    + refine (boundary_route p q (fun x y => F (sq_pt x y)) _ bot right t).
      intros; apply Sqap; rewrite ?sq_pt_t, ?sq_pt_s; assumption.
  - intro t; transitivity (F (sq_pt (I_dbl' t) (I_dbl t))).
    + change (F (sweep (sq_pt t I_one)) ≈ F (sq_pt (I_dbl' t) (I_dbl t))).
      apply Sqap.
      * change (ival (across (sq_pt t I_one)) = ival (I_dbl' t)).
        unfold across; rewrite Sq_hmap_eval, sq_pt_t, sq_pt_s, ival_I_one, I_dbl'_eval; unfold rf_dbl'; lra.
      * change (ival (upward (sq_pt t I_one)) = ival (I_dbl t)).
        unfold upward; rewrite Sq_hmap_eval, sq_pt_t, sq_pt_s, ival_I_one, I_dbl_eval; unfold rf_dbl; lra.
    + refine (boundary_route r u (fun y x => F (sq_pt x y)) _ left top t).
      intros; apply Sqap; rewrite ?sq_pt_t, ?sq_pt_s; assumption.
  - intro s; transitivity (F (sq_pt I_zero I_zero)).
    + change (F (sweep (sq_pt I_zero s)) ≈ F (sq_pt I_zero I_zero)); apply Sqap.
      * change (ival (across (sq_pt I_zero s)) = ival I_zero).
        unfold across; rewrite Sq_hmap_eval, sq_pt_t, ival_I_zero, rf_dbl_zero, rf_dbl'_zero; lra.
      * change (ival (upward (sq_pt I_zero s)) = ival I_zero).
        unfold upward; rewrite Sq_hmap_eval, sq_pt_t, ival_I_zero, rf_dbl_zero, rf_dbl'_zero; lra.
    + transitivity (path_map p I_zero); [apply bot|apply path_src].
  - intro s; transitivity (F (sq_pt I_one I_one)).
    + change (F (sweep (sq_pt I_one s)) ≈ F (sq_pt I_one I_one)); apply Sqap.
      * change (ival (across (sq_pt I_one s)) = ival I_one).
        unfold across; rewrite Sq_hmap_eval, sq_pt_t, ival_I_one, rf_dbl_one, rf_dbl'_one; lra.
      * change (ival (upward (sq_pt I_one s)) = ival I_one).
        unfold upward; rewrite Sq_hmap_eval, sq_pt_t, ival_I_one, rf_dbl_one, rf_dbl'_one; lra.
    + transitivity (path_map q I_one); [apply right|apply path_tgt].
Qed.

Lemma htpy_track_natural {X Y : TopSpace} {f g : X ~{Top}~> Y} (H : Homotopy f g)
  {a b : X} (p : Path X a b) :
  PathHomotopy (path_concat (path_push f p) (htpy_track H b))
    (path_concat (htpy_track H a) (path_push g p)).
Proof.
  apply (square_boundary (htpy_path_square H p)).
  - intro t; exact (htpy_zero H (path_map p t)).
  - intro s; exact (htpy_proper H _ _ s s (path_tgt p) eq_refl).
  - intro s; exact (htpy_proper H _ _ s s (path_src p) eq_refl).
  - intro t; exact (htpy_one H (path_map p t)).
Qed.

Definition Pi1_homotopy {X Y : TopSpace} {f g : X ~{Top}~> Y} (H : Homotopy f g) :
  Pi1_map f ≈ Pi1_map g :=
  path_natural_equiv (Pi1_map f) (Pi1_map g) (htpy_track H)
    (fun _ _ p => htpy_track_natural H p).

Definition Pi1_homotopy_iso {X Y : TopSpace} {f g : X ~{Top}~> Y} (H : Homotopy f g) :
  Pi1_map f ≅[Fun] Pi1_map g := equiv_iso (Pi1_homotopy H).

Definition Pi1_Toph : Toph ⟶ Grpd :=
  @QuotientLift Top homotopic homotopy_congruence Grpd Pi1
    (fun _ _ _ _ H => Pi1_homotopy H).

Lemma Pi1_Toph_factors : Pi1_Toph ◯ TophProj ≈ Pi1.
Proof.
  exists (fun X => @iso_id Grpd (Pi1 X)).
  intros X Y f.
  change (fmap[Pi1_Toph] (fmap[TophProj] f) ≈[Grpd]
    ((@id Grpd (Pi1 Y) ∘[Grpd] fmap[Pi1] f) ∘[Grpd] @id Grpd (Pi1 X))).
  rewrite id_left, id_right; unfold Pi1_Toph, TophProj; rewrite QuotientLift_proj; reflexivity.
Qed.

Definition Pi1_homotopy_equivalence {X Y : TopSpace} {f : X ~{Top}~> Y}
  (E : HomotopyEquivalence f) : EquivalenceOfCategories (Pi1_map f) :=
  Cat_Iso_to_Equivalence (@fobj_iso _ _ (Grpd_Incl ◯ Pi1_Toph) X Y
    (homotopy_equivalence_Toph_iso f E)).

Definition Pi1_interval_equivalence : EquivalenceOfCategories (Pi1_map (top_one I_Top)) :=
  Pi1_homotopy_equivalence interval_contractible.
