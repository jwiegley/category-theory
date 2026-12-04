Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Construction.Opposite.
Require Import Category.Functor.Opposite.
Require Import Category.Structure.Terminal.
Require Import Category.Structure.Initial.
Require Import Category.Structure.Cartesian.
Require Import Category.Structure.Cocartesian.
Require Import Category.Structure.Limit.Finite.
Require Import Category.Structure.Limit.Preservation.
Require Import Category.Structure.Limit.FromProducts.
Require Import Category.Structure.Pullback.Reduction.
Require Import Category.Structure.Equalizer.Fork.
Require Import Category.Structure.Equalizer.Difference.
Require Import Category.Structure.Coequalizer.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Preadditive.
Require Import Category.Structure.AbCategory.
Require Import Category.Structure.Additive.
Require Import Category.Structure.Biproduct.
Require Import Category.Structure.Biproduct.Cartesian.
Require Import Category.Structure.Kernel.
Require Import Category.Structure.Abelian.
Require Import Category.Structure.Abelian.Exact.
Require Import Category.Functor.Structure.Additive.
Require Import Category.Adjunction.Additive.
Require Export Category.Functor.Structure.Exact.Generators.
Require Export Category.Functor.Structure.Exact.Sequences.
Require Import Category.Functor.Structure.Exact.FiniteDiagrams.
Require Export Category.Functor.Structure.Exact.DirectSums.

(** * Left and right exactness

    Riehl §4.6: finite-limit preservation makes sense without abelian
    structure. Use the predicate already carried by a left-exact
    reflector. The colimit notion is exactly its dual, and the two
    diagram tests concern the universal properties of the mapped legs. *)

Definition LeftExactFunctor {C D : Category} (F : C ⟶ D)
  {TC : @Terminal C} {TD : @Terminal D} {PC : @Cartesian C} {PD : @Cartesian D} :=
  @PreservesFiniteLimits C D F TC TD PC PD.

Definition PreservesFiniteColimits {C D : Category} (F : C ⟶ D)
  {IC : @Initial C} {ID : @Initial D} {SC : @Cocartesian C} {SD : @Cocartesian D} :=
  @PreservesFiniteLimits (C^op) (D^op) (Opposite_Functor F) IC ID SC SD.

Definition RightExactFunctor {C D : Category} (F : C ⟶ D)
  {IC : @Initial C} {ID : @Initial D} {SC : @Cocartesian C} {SD : @Cocartesian D} :=
  @PreservesFiniteColimits C D F IC ID SC SD.

Definition left_exact_iff_finite_limits {C D : Category} (F : C ⟶ D)
  {TC : @Terminal C} {TD : @Terminal D} {PC : @Cartesian C} {PD : @Cartesian D}
  (E : HasEqualizers C) :
  @LeftExactFunctor C D F TC TD PC PD ↔
  (∀ (J : Category), FiniteCategory J → ∀ K : J ⟶ C, PreservesLimitCone K F) :=
  preserves_finite_limits_iff_diagrams F E.

Definition right_exact_iff_finite_colimits {C D : Category} (F : C ⟶ D)
  {IC : @Initial C} {ID : @Initial D} {SC : @Cocartesian C} {SD : @Cocartesian D}
  (Q : HasCoequalizers C) :
  @RightExactFunctor C D F IC ID SC SD ↔
  (∀ (J : Category), FiniteCategory J → ∀ K : J ⟶ C, PreservesColimitCocone K F).
Proof.
  split.
  - intros R J H K N U M.
    exact (pfl_finite_diagram (Opposite_Functor F) R
      (HasEqualizers_op_of_HasCoequalizers Q) (FiniteCategory_op H)
      (Opposite_Functor K) N U (cone_op_comp M)).
  - intro H; apply (finite_diagrams_to_generators (Opposite_Functor F)).
    intros J HJ K N U M.
    exact (H (J^op) (FiniteCategory_op HJ) (Opposite_Functor K) N U
      (@cone_op_comp_inv (J^op) C D (Opposite_Functor K) F M)).
Defined.

(* Replace either parallel arrow by an equivalent one without changing
   the vertex or the leg of the equalizer. *)
Local Definition equalizer_congr {C : Category} {x y q : C} {f g f' g' : x ~> y}
  (Hf : f ≈ f') (Hg : g ≈ g') {e : q ~> x} (E : IsEqualizer f g q e) :
  IsEqualizer f' g' q e.
Proof.
  constructor.
  - rewrite <- Hf, <- Hg. exact (fork_eq E).
  - intros z h H. apply (eq_desc E h). now rewrite Hf, Hg.
Defined.

Section AdditiveTests.
Context {C D : Category} {AC : AbEnriched C} {AD : AbEnriched D}
  {ZC : @ZeroObject C} {ZD : @ZeroObject D} (F : C ⟶ D) (A : AdditiveFunctor F).

Local Lemma additive_map_zero {x y : C} :
  fmap[F] (@zero_mor C ZC x y) ≈ @zero_mor D ZD (F x) (F y).
Proof using Type A.
  rewrite <- (@pzero_zero_mor C _ ZC x y), (@fmap_pzero C D AC AD F A x y).
  apply pzero_zero_mor.
Qed.

Local Lemma additive_difference {x y : C} (f g : x ~> y) :
  fmap[F] (ab_difference f g) ≈ ab_difference (fmap[F] f) (fmap[F] g).
Proof using Type A.
  unfold ab_difference; rewrite (@fmap_padd C D AC AD F A), (@fmap_abneg C D AC AD F A).
  reflexivity.
Qed.

Definition additive_equalizers_iff_kernels : PreservesEqualizers F ↔ PreservesKernels F.
Proof using Type A.
  split.
  - intros G x y k f i E.
    exact (equalizer_congr (reflexivity (fmap[F] f)) additive_map_zero
      (G x y f zero_mor k i E)).
  - intros K x y f g k i E. apply (snd (equalizer_iff_kernel_sub _ _ _)).
    exact (equalizer_congr (additive_difference f g) (reflexivity zero_mor)
      (K x y k (ab_difference f g) i (fst (equalizer_iff_kernel_sub f g i) E))).
Defined.

(** The dual expressed on the original category's coequalizer leg. *)
Definition additive_op_equalizers_iff_cokernels :
  PreservesEqualizers (Opposite_Functor F) ↔ PreservesCokernels F.
Proof using Type A.
  split.
  - intros G x y q f p E. apply IsCoequalizer_of_IsEqualizer_op.
    exact (@equalizer_congr (D^op) _ _ _ _ _ _ _ (reflexivity (fmap[F] f))
      additive_map_zero _ (G y x f (@zero_mor C ZC x y) q p (IsEqualizer_op_of_IsCoequalizer E))).
  - intros Q y x f g q p E. apply IsEqualizer_op_of_IsCoequalizer.
    apply (snd (coequalizer_iff_cokernel_sub _ _ _)), IsCoequalizer_of_IsEqualizer_op.
    exact (@equalizer_congr (D^op) _ _ _ _ _ _ _ (additive_difference f g)
      (reflexivity (@zero_mor D ZD (F x) (F y))) _ (IsEqualizer_op_of_IsCoequalizer
        (Q x y q (@ab_difference C AC x y f g) p
          (fst (@coequalizer_iff_cokernel_sub C AC ZC x y q f g p)
            (IsCoequalizer_of_IsEqualizer_op E))))).
Defined.
End AdditiveTests.

(** * Abelian specializations (Mac Lane, CWM, §VIII.3)

    Use the zero object and biproducts of the given abelian structures.
    No choice of an identification of the image of a kernel with the
    target's chosen kernel enters these criteria. *)
Section AbelianFunctors.
Context {C D : Category} {AC : Abelian C} {AD : Abelian D} (F : C ⟶ D).
Let TC := @zero_terminal C _.
Let TD := @zero_terminal D _.
Let PC := @biproduct_Cartesian C _ _.
Let PD := @biproduct_Cartesian D _ _.
Let IC := @zero_initial C _.
Let ID := @zero_initial D _.
Let SC := @biproduct_Cocartesian C _ _.
Let SD := @biproduct_Cocartesian D _ _.
Local Abbreviation Lex := (@LeftExactFunctor C D F TC TD PC PD).
Local Abbreviation Rex := (@RightExactFunctor C D F IC ID SC SD).

Definition left_exact_iff_additive_kernels :
  Lex ↔ (AdditiveFunctor F * PreservesKernels F).
Proof.
  split.
  - intro L.
    pose (A := snd (additive_iff_preserves_products F bundled_biproduct_diagrams)
      (pfl_binary_products F L)).
    exact (A, fst (additive_equalizers_iff_kernels F A) (pfl_equalizers F L)).
  - intros [A K]. apply (finite_diagrams_to_generators F). intros J H N.
    refine (@finite_diagram_preservation C D TC PC
      (equalizers_from_kernels (@abelian_kernels C AC)) F _ _ _ J H N).
    + exact (snd (additive_preserves_zero_object F A (IsTerminalObj_from_Terminal TC))).
    + intros x y. apply (additive_preserves_binary_products F A), chosen_product_legs.
    + exact (snd (additive_equalizers_iff_kernels F A) K).
Defined.

Definition right_exact_iff_additive_cokernels :
  Rex ↔ (AdditiveFunctor F * PreservesCokernels F).
Proof.
  split.
  - intro R.
    pose (A := snd (additive_iff_preserves_coproducts F bundled_biproduct_diagrams)
      (pfl_binary_products (Opposite_Functor F) R)).
    exact (A, fst (additive_op_equalizers_iff_cokernels F A)
      (pfl_equalizers (Opposite_Functor F) R)).
  - intros [A Q]. apply (finite_diagrams_to_generators (Opposite_Functor F)). intros J H N.
    refine (@finite_diagram_preservation (C^op) (D^op) IC SC
      (HasEqualizers_op_of_HasCoequalizers (coequalizers_from_cokernels (@abelian_cokernels C AC)))
      (Opposite_Functor F) _ _ _ J H N).
    + exact (snd (additive_preserves_zero_object (Opposite_Functor F)
        (AdditiveFunctor_op F A) (IsTerminalObj_from_Terminal IC))).
    + intros x y; apply (additive_preserves_binary_coproducts F A), chosen_product_legs.
    + exact (snd (additive_op_equalizers_iff_cokernels F A) Q).
Defined.

Definition left_exact_iff_direct_sums_kernels :
  Lex ↔ (PreservesFiniteDirectSums F * PreservesKernels F).
Proof.
  split.
  - intro L; destruct (fst left_exact_iff_additive_kernels L) as [A K].
    exact (fst (additive_iff_finite_direct_sums F) A, K).
  - intros [S K]. exact (snd left_exact_iff_additive_kernels
      (snd (additive_iff_finite_direct_sums F) S, K)).
Defined.

Definition right_exact_iff_direct_sums_cokernels :
  Rex ↔ (PreservesFiniteDirectSums F * PreservesCokernels F).
Proof.
  split.
  - intro R; destruct (fst right_exact_iff_additive_cokernels R) as [A Q].
    exact (fst (additive_iff_finite_direct_sums F) A, Q).
  - intros [S Q]. exact (snd right_exact_iff_additive_cokernels
      (snd (additive_iff_finite_direct_sums F) S, Q)).
Defined.

Definition ExactFunctor : Type := Lex * Rex.

Definition exact_iff_finite_limits_colimits :
  ExactFunctor ↔
    ((∀ (J : Category), FiniteCategory J → ∀ K : J ⟶ C, PreservesLimitCone K F) *
     (∀ (J : Category), FiniteCategory J → ∀ K : J ⟶ C, PreservesColimitCocone K F)).
Proof.
  pose (L := @left_exact_iff_finite_limits C D F TC TD PC PD
    (equalizers_from_kernels (@abelian_kernels C AC))).
  pose (R := @right_exact_iff_finite_colimits C D F IC ID SC SD
    (coequalizers_from_cokernels (@abelian_cokernels C AC))).
  split; intros [P Q]; [exact (fst L P, fst R Q) | exact (snd L P, snd R Q)].
Defined.

Definition exact_iff_additive_kernels_cokernels :
  ExactFunctor ↔ (AdditiveFunctor F * (PreservesKernels F * PreservesCokernels F)).
Proof.
  split.
  - intros [L R]; destruct (fst left_exact_iff_additive_kernels L) as [A K].
    exact (A, (K, snd (fst right_exact_iff_additive_cokernels R))).
  - intros [A [K Q]]. exact (snd left_exact_iff_additive_kernels (A,K),
      snd right_exact_iff_additive_cokernels (A,Q)).
Defined.

Definition left_exact_preserves_left_sequences (L : Lex) {a b c : C}
  (f : a ~> b) (g : b ~> c) : ShortLeftExact f g →
  ShortLeftExact (fmap[F] f) (fmap[F] g) :=
  kernels_preserve_left_sequences F (snd (fst left_exact_iff_additive_kernels L)) f g.

Definition right_exact_preserves_right_sequences (R : Rex) {a b c : C}
  (f : a ~> b) (g : b ~> c) (H : ShortRightExact f g) :
  ShortRightExact (fmap[F] f) (fmap[F] g) :=
  snd (short_right_exact_iff_cokernel _ _)
    (snd (fst right_exact_iff_additive_cokernels R) _ _ _ f g
      (fst (short_right_exact_iff_cokernel f g) H)).

Definition exact_preserves_sequences (E : ExactFunctor) : PreservesExactSequences F :=
  let '(A, (K, Q)) := fst exact_iff_additive_kernels_cokernels E in
  kernels_cokernels_preserve_exact F A K Q.

Definition exact_iff_preserves_SES (A : AdditiveFunctor F) :
  ExactFunctor ↔ PreservesShortExactSequences F.
Proof.
  split.
  - intro E. destruct (fst exact_iff_additive_kernels_cokernels E) as [_ [K Q]].
    exact (kernels_cokernels_preserve_SES F K Q).
  - intro H. apply (snd exact_iff_additive_kernels_cokernels).
    exact (A, (ses_preserves_kernels F H, ses_preserves_cokernels F H)).
Defined.

(* The first column of a binary product is a kernel of the second
   projection: a map with second component zero is determined by its
   first component. *)
Local Definition first_column_kernel {x y b : C} (p : b ~> x) (q : b ~> y)
  (i : x ~> b) (U : BinaryProductLegs p q) (Pi : p ∘ i ≈ id)
  (Qi : q ∘ i ≈ zero_mor) : IsKernel q i.
Proof.
  constructor.
  - rewrite zero_mor_right; exact Qi.
  - intros z h Hh; rewrite zero_mor_right in Hh. exists (p ∘ h).
    + pose (M := U z (p ∘ h) (q ∘ h)).
      transitivity (unique_obj M).
      * symmetry; apply (uniqueness M); split; rewrite comp_assoc.
        -- rewrite Pi; apply id_left.
        -- rewrite Qi, zero_mor_right; symmetry; exact Hh.
      * exact (uniqueness M h (reflexivity _, reflexivity _)).
    + intros v Hv. rewrite <- Hv, comp_assoc, Pi. apply id_left.
Defined.

Local Lemma test_difference {z b y : D} (u v : z ~> b) (p : b ~> y)
  (P : p ∘ u ≈ p ∘ v) : p ∘ ab_difference u v ≈ zero_mor.
Proof.
  transitivity (p ∘ @zero_mor D _ z b).
  - exact (snd (difference_cofork_iff u v p) P).
  - apply zero_mor_left.
Qed.

(** To recover additivity from exact pairs alone, use a split product
    diagram. The images of its two columns still satisfy the four entry
    equations. For uniqueness of a pairing, subtract two competitors:
    their difference factors through the kernel of the second projection,
    and its first component forces that factor to vanish. *)
Definition exact_pairs_additive (H : PreservesExactSequences F) : AdditiveFunctor F.
Proof.
  apply (snd (additive_iff_preserves_products F bundled_biproduct_diagrams)).
  intros x y b p q U.
  pose (l := U x id zero_mor); pose (r := U y zero_mor id).
  pose (i := unique_obj l); pose (j := unique_obj r).
  destruct (unique_property l) as [Pi Qi]; destruct (unique_property r) as [Pj Qj].
  fold i in Pi, Qi; fold j in Pj, Qj.
  pose proof (ses_preserves_kernels F (exact_pairs_preserve_SES F H) _ _ _ q i
    (first_column_kernel p q i U Pi Qi)) as K.
  assert (Ai : fmap[F] p ∘ fmap[F] i ≈ id)
    by (rewrite <- fmap_comp, Pi; apply fmap_id).
  assert (Bi : fmap[F] q ∘ fmap[F] i ≈ zero_mor)
    by (rewrite <- fmap_comp, Qi; apply (exact_pairs_map_zero F H)).
  assert (Aj : fmap[F] p ∘ fmap[F] j ≈ zero_mor)
    by (rewrite <- fmap_comp, Pj; apply (exact_pairs_map_zero F H)).
  assert (Bj : fmap[F] q ∘ fmap[F] j ≈ id)
    by (rewrite <- fmap_comp, Qj; apply fmap_id).
  intros z h k.
  pose (m := padd (fmap[F] i ∘ h) (fmap[F] j ∘ k)).
  assert (L : fmap[F] p ∘ m ≈ h).
  { unfold m. rewrite compose_padd_left, !comp_assoc, Ai, Aj, id_left, zero_mor_right.
    rewrite <- pzero_zero_mor; apply padd_zero_right. }
  assert (R : fmap[F] q ∘ m ≈ k).
  { unfold m. rewrite compose_padd_left, !comp_assoc, Bi, Bj, id_left, zero_mor_right.
    rewrite <- pzero_zero_mor; apply padd_zero_left. }
  exists m; [exact (L,R) |]. intros v [Lv Rv].
  apply (fst (ab_difference_zero_iff m v)).
  assert (Dp : fmap[F] p ∘ ab_difference m v ≈ zero_mor)
    by (apply test_difference; now rewrite L, Lv).
  assert (Dq : fmap[F] q ∘ ab_difference m v ≈ zero_mor)
    by (apply test_difference; now rewrite R, Rv).
  destruct (kernel_desc K _ Dq) as [u Hu _].
  rewrite <- Hu, comp_assoc, Ai, id_left in Dp.
  rewrite <- Hu, Dp, zero_mor_left; symmetry; apply pzero_zero_mor.
Defined.

Definition exact_iff_preserves_sequences : ExactFunctor ↔ PreservesExactSequences F :=
  (exact_preserves_sequences, fun H => snd (exact_iff_preserves_SES (exact_pairs_additive H))
    (exact_pairs_preserve_SES F H)).
End AbelianFunctors.
