Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Construction.Opposite.
Require Import Category.Functor.Opposite.
Require Import Category.Structure.Initial.
Require Import Category.Structure.Terminal.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Preadditive.
Require Import Category.Structure.Preadditive.ZeroObject.
Require Import Category.Structure.Biproduct.
Require Import Category.Structure.AbCategory.
Require Import Category.Adjunction.Additive.

(** Mac Lane VIII.2, Proposition 4. Test the universal property on the
    specified legs, at every object of the target (not just at images).
    Neither category needs a global choice of products for this test. *)
Definition BinaryProductLegs {C : Category} {x y b : C}
  (p : b ~> x) (q : b ~> y) : Type :=
  ∀ (z : C) (f : z ~> x) (g : z ~> y),
    ∃! h : z ~> b, (p ∘ h ≈ f) ∧ (q ∘ h ≈ g).

Definition BinaryCoproductLegs {C : Category} {x y b : C}
  (i : x ~> b) (j : y ~> b) : Type :=
  @BinaryProductLegs (C^op) x y b i j.

Definition PreservesBinaryProducts {C D : Category} (F : C ⟶ D) : Type :=
  ∀ (x y b : C) (p : b ~> x) (q : b ~> y),
    BinaryProductLegs p q → BinaryProductLegs (fmap[F] p) (fmap[F] q).

Definition PreservesBinaryCoproducts {C D : Category} (F : C ⟶ D) : Type :=
  @PreservesBinaryProducts (C^op) (D^op) (Opposite_Functor F).

(** The four entries can be read using the enrichment zero, even when no
    zero object has yet been chosen in the target. *)
Definition BinaryBiproductEntries {C : Category} `{P : @Preadditive C}
  {x y b : C} (p : b ~> x) (q : b ~> y) (i : x ~> b) (j : y ~> b) : Type :=
  ((p ∘ i ≈ id) ∧ (p ∘ j ≈ pzero)) ∧ ((q ∘ i ≈ pzero) ∧ (q ∘ j ≈ id)).

(** Four specified legs make a binary biproduct diagram. Only enrichment
    zeros occur in its equations: this also makes sense in a category
    with no nullary biproduct. *)
Definition BinaryBiproductLegs {C : Category} {P : @Preadditive C}
  {x y b : C} (p : b ~> x) (q : b ~> y) (i : x ~> b) (j : y ~> b) : Type :=
  BinaryBiproductEntries p q i j * (BinaryProductLegs p q * BinaryCoproductLegs i j).

Definition BinaryBiproductDiagrams (C : Category) {P : @Preadditive C} : Type :=
  ∀ x y : C, { b : C & { pq : ((b ~> x) * (b ~> y))%type &
    { ij : ((x ~> b) * (y ~> b))%type &
      BinaryBiproductLegs (fst pq) (snd pq) (fst ij) (snd ij) } } }.

Definition PreservesBinaryBiproducts {C D : Category}
  {PC : @Preadditive C} {PD : @Preadditive D} (F : C ⟶ D) : Type :=
  ∀ (x y b : C) (p : b ~> x) (q : b ~> y) (i : x ~> b) (j : y ~> b),
    BinaryBiproductLegs p q i j →
    BinaryBiproductLegs (fmap[F] p) (fmap[F] q) (fmap[F] i) (fmap[F] j).

Section Split.
Context {C : Category} `{P : @Preadditive C} {x y b : C}.
Context (p : b ~> x) (q : b ~> y) (i : x ~> b) (j : y ~> b).
Context (E : BinaryBiproductEntries p q i j).

Local Lemma sum_legs {z : C} (f : z ~> x) (g : z ~> y) :
  (p ∘ padd (i ∘ f) (j ∘ g) ≈ f) ∧ (q ∘ padd (i ∘ f) (j ∘ g) ≈ g).
Proof using Type E.
  destruct E as [[H11 H12] [H21 H22]]; split; rewrite compose_padd_left, !comp_assoc.
  - now rewrite H11, H12, id_left, compose_pzero_left, padd_zero_right.
  - now rewrite H21, H22, id_left, compose_pzero_left, padd_zero_left.
Qed.

Local Lemma sum_identity_of_product (U : BinaryProductLegs p q) :
  padd (i ∘ p) (j ∘ q) ≈ id[b].
Proof using Type E.
  transitivity (unique_obj (U b p q)).
  - symmetry; apply (uniqueness (U b p q)); apply sum_legs.
  - apply (uniqueness (U b p q)); split; apply id_right.
Qed.

Local Definition product_of_sum_identity (H : padd (i ∘ p) (j ∘ q) ≈ id[b]) :
  BinaryProductLegs p q.
Proof using Type E.
  intros z f g; refine {| unique_obj := padd (i ∘ f) (j ∘ g);
                          unique_property := sum_legs f g |}.
  intros v [Hp Hq].
  rewrite <- Hp, <- Hq, !comp_assoc, <- compose_padd_right, H. apply id_left.
Defined.

End Split.

Section MapEntries.
Context {C D : Category} `{PC : @Preadditive C} `{PD : @Preadditive D} (F : C ⟶ D).

Local Lemma fmap_entries {x y b : C}
  (p : b ~> x) (q : b ~> y) (i : x ~> b) (j : y ~> b)
  (Hz12 : fmap[F] (@pzero C PC y x) ≈ pzero)
  (Hz21 : fmap[F] (@pzero C PC x y) ≈ pzero)
  (E : BinaryBiproductEntries p q i j) :
  BinaryBiproductEntries (fmap[F] p) (fmap[F] q) (fmap[F] i) (fmap[F] j).
Proof.
  destruct E as [[H11 H12] [H21 H22]].
  repeat split; rewrite <- fmap_comp.
  - rewrite H11; apply fmap_id.
  - rewrite H12; apply Hz12.
  - rewrite H21; apply Hz21.
  - rewrite H22; apply fmap_id.
Qed.

(** A preserved fork on two copies of [x] separates identity from zero.
    A source zero composed with either projection is the same arrow. *)
Local Lemma pzero_of_image_fork {x y b : C} (p q : b ~> x)
  (U : BinaryProductLegs (fmap[F] p) (fmap[F] q)) :
  fmap[F] (@pzero C PC x y) ≈ pzero.
Proof.
  pose (h := U (F x) id pzero).
  destruct (unique_property h) as [Hp Hq].
  pose (e := @pzero C PC x y).
  assert (H : fmap[F] e ∘ fmap[F] p ≈ fmap[F] e ∘ fmap[F] q).
  { rewrite <- !fmap_comp; apply fmap_respects; unfold e.
    now rewrite !compose_pzero_left. }
  transitivity (fmap[F] e ∘ (fmap[F] p ∘ unique_obj h)).
  - rewrite Hp; symmetry; apply id_right.
  - rewrite comp_assoc, H, <- comp_assoc, Hq; apply compose_pzero_right.
Qed.
End MapEntries.

(** For a fork on two copies of [y], the codiagonal is [p + q].
    Pair [f,g] on the source. In the image its pair is the sum of the
    two reinjected components, by the image product UMP. Postcomposing
    with the mapped codiagonal reads off their sum. No image coproduct
    or zero object is needed. *)
Section Transfer.
Context {C D : Category} {PC : @Preadditive C} {PD : @Preadditive D} (F : C ⟶ D).

Local Lemma fmap_padd_of_image_fork {x y b : C} (p q : b ~> y) (i j : y ~> b)
  (E : BinaryBiproductEntries p q i j) (U : BinaryProductLegs p q)
  (V : BinaryProductLegs (fmap[F] p) (fmap[F] q)) (f g : x ~> y) :
  fmap[F] (padd f g) ≈ padd (fmap[F] f) (fmap[F] g).
Proof.
  pose (t := U x f g); destruct (unique_property t) as [Hf Hg].
  assert (H0 : fmap[F] (@pzero C PC y y) ≈ pzero)
    by exact (pzero_of_image_fork F p q V).
  pose proof (fmap_entries F p q i j H0 H0 E) as M.
  assert (Hpair : fmap[F] (unique_obj t) ≈
    padd (fmap[F] i ∘ fmap[F] f) (fmap[F] j ∘ fmap[F] g)).
  { pose (u := V (F x) (fmap[F] f) (fmap[F] g)).
    transitivity (unique_obj u).
    - symmetry; apply (uniqueness u); split; rewrite <- fmap_comp;
        apply fmap_respects; assumption.
    - apply (uniqueness u); apply (sum_legs _ _ _ _ M). }
  destruct E as [[H11 H12] [H21 H22]].
  assert (Hi : fmap[F] (padd p q) ∘ fmap[F] i ≈ id).
  { rewrite <- fmap_comp, compose_padd_right, H11, H21, padd_zero_right; apply fmap_id. }
  assert (Hj : fmap[F] (padd p q) ∘ fmap[F] j ≈ id).
  { rewrite <- fmap_comp, compose_padd_right, H12, H22, padd_zero_left; apply fmap_id. }
  transitivity (fmap[F] (padd p q ∘ unique_obj t)).
  - apply fmap_respects; now rewrite compose_padd_right, Hf, Hg.
  - now rewrite fmap_comp, Hpair, compose_padd_left, !comp_assoc, Hi, Hj, !id_left.
Qed.
End Transfer.

Section Forward.
Context {C D : Category} {AC : AbEnriched C} {AD : AbEnriched D} (F : C ⟶ D).

(** On any product cone the two Kronecker columns give a decomposition
    of its identity. Additivity carries this equation, and all four
    entries, to the image; hence the image cone has the product UMP. *)
Definition additive_preserves_binary_products (A : AdditiveFunctor F) :
  PreservesBinaryProducts F.
Proof.
  intros x y b p q U.
  pose (l := U x id pzero); pose (r := U y pzero id).
  pose (i := unique_obj l); pose (j := unique_obj r).
  destruct (unique_property l) as [H11 H21]; destruct (unique_property r) as [H12 H22].
  assert (E : BinaryBiproductEntries p q i j) by exact ((H11,H12),(H21,H22)).
  apply (product_of_sum_identity (fmap[F] p) (fmap[F] q) (fmap[F] i) (fmap[F] j)).
  - exact (fmap_entries F p q i j (@fmap_pzero C D AC AD F A y x)
             (@fmap_pzero C D AC AD F A x y) E).
  - rewrite <- !fmap_comp, <- fmap_padd, (sum_identity_of_product p q i j E U).
    apply fmap_id.
Defined.

Definition additive_preserves_zero_object (A : AdditiveFunctor F)
  {z : C} (T : IsTerminalObj z) : IsInitialObj (F z) * IsTerminalObj (F z).
Proof.
  assert (H : id[F z] ≈ pzero).
  { rewrite <- (@fmap_id C D F z), (fst (preadditive_terminal_iff_id_pzero z) T).
    exact (@fmap_pzero C D AC AD F A z z). }
  exact (snd (preadditive_initial_iff_id_pzero (F z)) H,
         snd (preadditive_terminal_iff_id_pzero (F z)) H).
Defined.
End Forward.

Definition additive_preserves_binary_coproducts {C D : Category}
  {AC : AbEnriched C} {AD : AbEnriched D} (F : C ⟶ D) (A : AdditiveFunctor F) :
  PreservesBinaryCoproducts F :=
  @additive_preserves_binary_products (C^op) (D^op) (AbEnriched_op AC)
    (AbEnriched_op AD) (Opposite_Functor F) (AdditiveFunctor_op F A).

Section Characterization.
Context {C D : Category} {AC : AbEnriched C} {AD : AbEnriched D} (F : C ⟶ D).

Definition additive_preserves_biproducts (A : AdditiveFunctor F) :
  PreservesBinaryBiproducts F.
Proof.
  intros x y b p q i j [E [U V]]; split.
  - exact (fmap_entries F p q i j (@fmap_pzero C D AC AD F A y x)
             (@fmap_pzero C D AC AD F A x y) E).
  - split.
    + exact (additive_preserves_binary_products F A x y b p q U).
    + exact (additive_preserves_binary_coproducts F A x y b i j V).
Defined.

Context (B : BinaryBiproductDiagrams C).

Definition additive_iff_preserves_biproduct :
  AdditiveFunctor F ↔ PreservesBinaryBiproducts F.
Proof using Type B.
  split; [apply additive_preserves_biproducts |].
  intro H; constructor; intros x y f g.
  destruct (B y y) as [b [[p q] [[i j] L]]].
  exact (fmap_padd_of_image_fork F p q i j (fst L) (fst (snd L))
           (fst (snd (H y y b p q i j L))) f g).
Defined.

Definition additive_iff_preserves_products :
  AdditiveFunctor F ↔ PreservesBinaryProducts F.
Proof using Type B.
  split; [apply additive_preserves_binary_products |].
  intro H; constructor; intros x y f g.
  destruct (B y y) as [b [[p q] [[i j] [E [U V]]]]].
  exact (fmap_padd_of_image_fork F p q i j E U (H y y b p q U) f g).
Defined.

Definition additive_iff_preserves_coproducts :
  AdditiveFunctor F ↔ PreservesBinaryCoproducts F.
Proof using Type B.
  split; [apply additive_preserves_binary_coproducts |].
  intro H; constructor; intros x y f g.
  destruct (B x x) as [b [[p q] [[i j] [E [U V]]]]].
  destruct E as [[H11 H12] [H21 H22]].
  exact (@fmap_padd_of_image_fork (C^op) (D^op)
           (Preadditive_op (@abenriched_preadditive C AC))
           (Preadditive_op (@abenriched_preadditive D AD)) (Opposite_Functor F)
           y x b i j p q ((H11,H21),(H12,H22)) V (H x x b i j V) f g).
Defined.
End Characterization.

(** The library's bundled [Biproduct] uses arrows through a chosen zero
    object. They agree with the enrichment zeros, so each such diagram
    supplies precisely the legs used above. *)
Section Bundled.
Context {C : Category} {P : @Preadditive C} {Z : @ZeroObject C}.

Definition bundled_biproduct_legs {x y : C} (B : Biproduct x y) :
  BinaryBiproductLegs (bi_exl B) (bi_exr B) (bi_inl B) (bi_inr B).
Proof.
  split.
  - repeat split.
    + apply bi_exl_inl.
    + rewrite bi_exl_inr; symmetry; apply pzero_zero_mor.
    + rewrite bi_exr_inl; symmetry; apply pzero_zero_mor.
    + apply bi_exr_inr.
  - exact (bi_is_product B, bi_is_coproduct B).
Defined.

Definition bundled_biproduct_diagrams {BC : @HasBiproducts C Z} :
  BinaryBiproductDiagrams C.
Proof.
  intros x y; pose (B := biproduct x y).
  exists (biproduct_obj B), (bi_exl B, bi_exr B), (bi_inl B, bi_inr B).
  exact (bundled_biproduct_legs B).
Defined.
End Bundled.

Section BundledCharacterization.
Context {C D : Category} {AC : AbEnriched C} {AD : AbEnriched D}
  {Z : @ZeroObject C} {BC : @HasBiproducts C Z} (F : C ⟶ D).

Definition additive_iff_preserves_bundled_biproduct : AdditiveFunctor F ↔
  (∀ (x y : C) (B : Biproduct x y),
    BinaryBiproductLegs (fmap[F] (bi_exl B)) (fmap[F] (bi_exr B))
                       (fmap[F] (bi_inl B)) (fmap[F] (bi_inr B))).
Proof using Type BC.
  split.
  - intros A x y B; apply (additive_preserves_biproducts F A x y (biproduct_obj B)).
    apply bundled_biproduct_legs.
  - intro H; constructor; intros x y f g; pose (B := biproduct y y).
    exact (fmap_padd_of_image_fork F (bi_exl B) (bi_exr B) (bi_inl B) (bi_inr B)
             (fst (bundled_biproduct_legs B)) (bi_is_product B) (fst (snd (H y y B))) f g).
Defined.
End BundledCharacterization.
