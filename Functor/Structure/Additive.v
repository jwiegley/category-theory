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
Require Import Category.Structure.Semiadditive.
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

Definition PreservesBinaryBiproducts {C D : Category} `{Z : @ZeroObject C}
  `{PD : @Preadditive D} (F : C ⟶ D) : Type :=
  ∀ (x y : C) (B : Biproduct x y),
    let p := fmap[F] (bi_exl B) in let q := fmap[F] (bi_exr B) in
    let i := fmap[F] (bi_inl B) in let j := fmap[F] (bi_inr B) in
    BinaryBiproductEntries p q i j * (BinaryProductLegs p q * BinaryCoproductLegs i j).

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

Local Definition coproduct_of_product {C : Category} `{P : @Preadditive C} {x y b : C}
  (p : b ~> x) (q : b ~> y) (i : x ~> b) (j : y ~> b)
  (E : BinaryBiproductEntries p q i j) (U : BinaryProductLegs p q) :
  BinaryCoproductLegs i j.
Proof.
  apply (@product_of_sum_identity (C^op) (Preadditive_op P) x y b i j p q).
  - destruct E as [[H11 H12] [H21 H22]]. exact ((H11,H21),(H12,H22)).
  - exact (sum_identity_of_product p q i j E U).
Defined.

Section MapEntries.
Context {C D : Category} `{PC : @Preadditive C} `{PD : @Preadditive D} (F : C ⟶ D).

Local Lemma fmap_entries (H0 : ∀ x y, fmap[F] (@pzero C PC x y) ≈ pzero)
  {x y b : C} (p : b ~> x) (q : b ~> y) (i : x ~> b) (j : y ~> b)
  (E : BinaryBiproductEntries p q i j) :
  BinaryBiproductEntries (fmap[F] p) (fmap[F] q) (fmap[F] i) (fmap[F] j).
Proof.
  destruct E as [[H11 H12] [H21 H22]].
  repeat split; rewrite <- fmap_comp.
  - rewrite H11; apply fmap_id.
  - rewrite H12; apply H0.
  - rewrite H21; apply H0.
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
  - exact (fmap_entries F (fun u v => @fmap_pzero C D AC AD F A u v) p q i j E).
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
Context {C D : Category} {AC : AbEnriched C} {AD : AbEnriched D}.
Context `{Z : @ZeroObject C} (F : C ⟶ D).
Local Notation "'PC'" := (@abenriched_preadditive C AC).
Local Notation "'PD'" := (@abenriched_preadditive D AD).

Local Lemma biproduct_entries {x y : C} (B : Biproduct x y) :
  BinaryBiproductEntries (bi_exl B) (bi_exr B) (bi_inl B) (bi_inr B).
Proof.
  repeat split.
  - apply bi_exl_inl.
  - rewrite bi_exl_inr; symmetry; apply pzero_zero_mor.
  - rewrite bi_exr_inl; symmetry; apply pzero_zero_mor.
  - apply bi_exr_inr.
Qed.

Definition additive_preserves_biproducts (A : AdditiveFunctor F) :
  PreservesBinaryBiproducts F.
Proof.
  intros x y B; split.
  - apply fmap_entries; [exact (fun u v => @fmap_pzero C D AC AD F A u v) | apply biproduct_entries].
  - split.
    + apply (additive_preserves_binary_products F A x y (biproduct_obj B)
               (bi_exl B) (bi_exr B)); exact (bi_is_product B).
    + apply (additive_preserves_binary_coproducts F A x y (biproduct_obj B)
               (bi_inl B) (bi_inr B)); exact (bi_is_coproduct B).
Defined.

Context `{BC : @HasBiproducts C Z}.
Local Notation "'MapZero'" := (∀ u v : C, fmap[F] (@pzero C PC u v) ≈ pzero).
Local Notation "'SelfCoprod'" := (∀ a : C,
  BinaryCoproductLegs (fmap[F] (bi_inl (biproduct a a))) (fmap[F] (bi_inr (biproduct a a)))).

Local Lemma pzero_of_image_copairs (U : SelfCoprod) : MapZero.
Proof.
  intros x y. pose (B := biproduct y y).
  exact (@pzero_of_image_fork (C^op) (D^op) (Preadditive_op PC) (Preadditive_op PD)
    (Opposite_Functor F) y x (biproduct_obj B) (bi_inl B) (bi_inr B) (U y)).
Qed.

(** With zero preservation established independently, the image of the
    source zero supplies the zero-object argument to the coproduct
    transfer lemma. No zero object is assumed in [D]. *)
Local Definition additive_from_copairs_and_zero (U : SelfCoprod) (H0 : MapZero) :
  AdditiveFunctor F.
Proof.
  pose (z := @zero_obj C Z).
  assert (Hz : id[z] ≈ pzero) by apply (one_unique (x:=z)).
  assert (HF : id[F z] ≈ pzero).
  { rewrite <- (@fmap_id C D F z), Hz; apply H0. }
  pose (ZD := @preadditive_zero_from_terminal D PD
                (Terminal_from_IsTerminalObj (snd (preadditive_terminal_iff_id_pzero (F z)) HF))).
  assert (H : ∀ u v : C, fmap[F] (@zero_mor C Z u v) ≈ @zero_mor D ZD (F u) (F v)).
  { intros u v; rewrite <- (@pzero_zero_mor C PC Z u v), H0; apply pzero_zero_mor. }
  constructor. intros a c f g.
  exact (@fmap_padd_of_preserved_coproduct D C ZD Z PD PC F a c
           (biproduct a a) H (U a) f g).
Defined.

Local Definition additive_of_image_copairs (U : SelfCoprod) : AdditiveFunctor F :=
  additive_from_copairs_and_zero U (pzero_of_image_copairs U).

Definition additive_of_preserved_products (H : PreservesBinaryProducts F) : AdditiveFunctor F.
Proof using Type BC.
  pose (U := fun a : C => let B := biproduct a a in
    H a a (biproduct_obj B) (bi_exl B) (bi_exr B) (bi_is_product B)).
  assert (H0 : MapZero).
  { intros x y; exact (pzero_of_image_fork F (bi_exl (biproduct x x))
                         (bi_exr (biproduct x x)) (y:=y) (U x)). }
  apply additive_from_copairs_and_zero; [|exact H0]. intro a; pose (B := biproduct a a).
  apply (coproduct_of_product (fmap[F] (bi_exl B)) (fmap[F] (bi_exr B))
           (fmap[F] (bi_inl B)) (fmap[F] (bi_inr B))).
  - apply fmap_entries; [exact H0 | apply biproduct_entries].
  - exact (U a).
Defined.

Definition additive_iff_preserves_biproduct :
  AdditiveFunctor F ↔ PreservesBinaryBiproducts F.
Proof using Type BC.
  split; [apply additive_preserves_biproducts |].
  intro H; apply additive_of_image_copairs. intro a; exact (snd (snd (H a a (biproduct a a)))).
Defined.

Definition additive_iff_preserves_products : AdditiveFunctor F ↔ PreservesBinaryProducts F :=
  (additive_preserves_binary_products F, additive_of_preserved_products).

Definition additive_iff_preserves_coproducts : AdditiveFunctor F ↔ PreservesBinaryCoproducts F.
Proof using Type BC.
  split; [apply additive_preserves_binary_coproducts |].
  intro H; apply additive_of_image_copairs. intro a; pose (B := biproduct a a).
  exact (H a a (biproduct_obj B) (bi_inl B) (bi_inr B) (bi_is_coproduct B)).
Defined.
End Characterization.
