From Stdlib Require Import Vectors.Fin.
Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Structure.Preadditive.
Require Import Category.Structure.AbCategory.
Require Import Category.Structure.Additive.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Biproduct.
Require Import Category.Structure.Biproduct.Finite.
Require Import Category.Structure.Limit.Product.
Require Import Category.Structure.Limit.Coproduct.
Require Import Category.Structure.Bicartesian.Matrix.
Require Export Category.Construction.Additive.Completion.Blocks.

Generalizable All Variables.

(** Additivity preserves the finite contraction, including the empty one. *)
Lemma additive_fmap_sum {C D : Category} {AC : AbEnriched C} {AD : AbEnriched D}
  (F : C ⟶ D) (AF : @AdditiveFunctor C D AC AD F) {x y : C} (n : nat) :
  ∀ u : Fin.t n → (x ~> y),
    fmap[F] (@finite_hom_sum C (@abenriched_preadditive C AC) x y n u)
      ≈ @finite_hom_sum D (@abenriched_preadditive D AD) (F x) (F y) n
          (fun i => fmap[F] (u i)).
Proof.
  induction n as [|n IH]; intro u; cbn [finite_hom_sum].
  - exact (@fmap_pzero C D AC AD F AF x y).
  - etransitivity; [apply (@fmap_padd C D AC AD F AF)|].
    apply padd_respects; [reflexivity|apply IH].
Qed.

Section Extension.
Context {C D : Category} (AC : AbEnriched C) (AD : @Additive D).
Context (F : C ⟶ D).
Local Abbreviation PC := (@abenriched_preadditive C AC).
Local Abbreviation E := (@Add C PC).
Local Abbreviation J := (@Add_inclusion C PC).
Local Abbreviation PD := (@additive_preadditive D AD).
Local Abbreviation ZD := (@additive_zero D AD).
Local Abbreviation BD := (@additive_biproducts D AD).
Local Abbreviation GD := (@Additive_AbEnriched D AD).
Context (AF : @AdditiveFunctor C D AC GD F).

Definition add_image_family (X : AddTuple C) (i : Fin.t (tuple_length X)) : D :=
  F (tuple_at X i).
Definition add_image (X : AddTuple C) : D :=
  @finite_biproduct D ZD BD _ (add_image_family X).
Definition add_image_inj (X : AddTuple C) :=
  @finite_biproduct_inj D ZD BD _ (add_image_family X).
Definition add_image_proj (X : AddTuple C) :=
  @finite_biproduct_proj D ZD BD _ (add_image_family X).
Definition add_image_coproduct (X : AddTuple C) :=
  @finite_biproduct_coproduct D ZD BD _ (add_image_family X).
Definition add_image_product (X : AddTuple C) :=
  @finite_biproduct_product D ZD BD _ (add_image_family X).

Definition add_image_mor {X Y : AddTuple C} (f : X ~{E}~> Y) :
  add_image X ~{D}~> add_image Y :=
  matrix_mor (add_image_coproduct X) (add_image_product Y)
    (fun i j => fmap[F] (f j i)).

Definition add_image_entry {X Y : AddTuple C} (u : add_image X ~{D}~> add_image Y)
  (i : Fin.t (tuple_length X)) (j : Fin.t (tuple_length Y)) :=
  mat_entry (add_image_inj X) (add_image_proj Y) u i j.

Lemma add_image_mor_entry {X Y : AddTuple C} (f : X ~{E}~> Y) i j :
  add_image_entry (add_image_mor f) i j ≈ fmap[F] (f j i).
Proof.
  exact (matrix_entry (add_image_coproduct X) (add_image_product Y)
           (fun i j => fmap[F] (f j i)) i j).
Qed.

Lemma add_image_ext {X Y : AddTuple C} (u v : add_image X ~{D}~> add_image Y) :
  (∀ i j, add_image_entry u i j ≈ add_image_entry v i j) → u ≈ v.
Proof. exact (matrix_ext (add_image_coproduct X) (add_image_product Y) u v). Qed.

Local Lemma image_id (X : AddTuple C) :
  add_image_mor (@id E X) ≈ @id D (add_image X).
Proof using AC AD AF C D F.
  apply add_image_ext; intros i j. etransitivity; [apply add_image_mor_entry|].
  change (fmap[F] (add_delta X j i) ≈
          (add_image_proj X j ∘[D] id) ∘[D] add_image_inj X i).
  rewrite id_right. destruct (Fin.eq_dec i j) as [e|ne].
  - subst j. rewrite add_delta_diag, fmap_id. symmetry; exact (@finite_biproduct_diag D ZD BD _ (add_image_family X) i).
  - rewrite (add_delta_off X j i ne), (@fmap_pzero C D AC GD F AF).
    transitivity (@zero_mor D ZD (add_image_family X i) (add_image_family X j)).
    + apply pzero_zero_mor.
    + symmetry; exact (@finite_biproduct_off D ZD BD _ (add_image_family X) i j ne).
Qed.

(** Use the given target addition, not a second addition induced by its
    biproducts. Completeness in #536 applies to every preadditive structure. *)
Local Lemma image_contract {X Y Z : AddTuple C}
  (g : add_image Y ~{D}~> add_image Z) (f : add_image X ~{D}~> add_image Y) i k :
  add_image_entry (g ∘[D] f) i k ≈ @finite_hom_sum D PD _ _ (tuple_length Y)
    (fun j => add_image_entry g j k ∘[D] add_image_entry f i j).
Proof.
  unfold add_image_entry, mat_entry.
  transitivity ((add_image_proj Z k ∘[D] g) ∘[D] (f ∘[D] add_image_inj X i)).
  - now rewrite !comp_assoc.
  - etransitivity; [apply (@finite_biproduct_contract D ZD BD PD _ (add_image_family Y))|].
    apply finite_hom_sum_respects; intro j. now rewrite !comp_assoc.
Qed.

Local Lemma image_comp {X Y Z : AddTuple C} (g : Y ~{E}~> Z) (f : X ~{E}~> Y) :
  add_image_mor (g ∘[E] f) ≈ add_image_mor g ∘[D] add_image_mor f.
Proof using AC AD AF C D F.
  apply add_image_ext; intros i k. etransitivity; [apply add_image_mor_entry|].
  transitivity (@finite_hom_sum D PD _ _ (tuple_length Y)
    (fun j => fmap[F] (g k j) ∘[D] fmap[F] (f j i))).
  - etransitivity; [apply (@additive_fmap_sum C D AC GD F AF)|].
    apply finite_hom_sum_respects; intro j; apply fmap_comp.
  - symmetry. etransitivity; [apply image_contract|].
    apply finite_hom_sum_respects; intro j. now rewrite !add_image_mor_entry.
Qed.

Definition Add_extend : E ⟶ D.
Proof using AC AD AF C D F.
  refine (@Build_Functor E D add_image (@add_image_mor) _ image_id (@image_comp)).
  intros X Y f g H. apply add_image_ext. intros i j. rewrite !add_image_mor_entry.
  exact (@fmap_respects C D F _ _ _ _ (H j i)).
Defined.

Definition Add_extend_additive :
  @AdditiveFunctor E D (@Add_AbEnriched C AC) GD Add_extend.
Proof using AC AD AF C D F.
  constructor; intros X Y f g.
  change (add_image_mor (@padd E (@Add_Preadditive C PC) X Y f g)
    ≈ @padd D PD _ _ (add_image_mor f) (add_image_mor g)).
  apply add_image_ext. intros i j. etransitivity; [apply add_image_mor_entry|].
  transitivity (@padd D PD _ _ (fmap[F] (f j i)) (fmap[F] (g j i))).
  - apply (@fmap_padd C D AC GD F AF).
  - symmetry. unfold add_image_entry, mat_entry.
    rewrite compose_padd_left, compose_padd_right.
    apply padd_respects; apply add_image_mor_entry.
Qed.

Definition add_single_iso (x : C) : F x ≅ add_image (add_single x).
Proof using AD C D F.
  refine (@Build_Isomorphism D _ _ (add_image_inj (add_single x) Fin.F1)
             (add_image_proj (add_single x) Fin.F1) _ _).
  - transitivity (@finite_hom_sum D PD _ _ 1 (fun i : Fin.t 1 =>
      add_image_inj (add_single x) i ∘[D] add_image_proj (add_single x) i)).
    + symmetry; apply padd_zero_right.
    + exact (@finite_biproduct_complete_for D ZD BD PD 1 (add_image_family (add_single x))).
  - exact (@finite_biproduct_diag D ZD BD 1 (add_image_family (add_single x)) Fin.F1).
Defined.

Lemma Add_extend_restrict : F ≈ Add_extend ◯ J.
Proof using AC AD AF C D F.
  exists add_single_iso. intros x y f. symmetry.
  exact (add_image_mor_entry (fmap[J] f) Fin.F1 Fin.F1).
Qed.
End Extension.

Section ExtensionProperty.
Context {C D : Category} (AC : AbEnriched C) (AD : @Additive D) (F : C ⟶ D).
Local Abbreviation PC := (@abenriched_preadditive C AC).
Local Abbreviation E := (@Add C PC).
Local Abbreviation J := (@Add_inclusion C PC).
Local Abbreviation AE := (@Add_AbEnriched C AC).
Local Abbreviation GD := (@Additive_AbEnriched D AD).
Local Abbreviation PD := (@additive_preadditive D AD).
Context (AF : @AdditiveFunctor C D AC GD F).
Local Abbreviation H := (Add_extend AC AD F AF).

Section Competitor.
Context (G : E ⟶ D) (AG : @AdditiveFunctor E D AE GD G).

(** An additive functor carries the resolution of the identity to a
    resolution on its own object; no chosen sums need be preserved on
    the nose. *)
Local Lemma competitor_resolution (X : AddTuple C) :
  @finite_hom_sum D PD (G X) (G X) (tuple_length X)
    (fun i => fmap[G] (add_inj X i) ∘[D] fmap[G] (add_pr X i)) ≈ @id D (G X).
Proof using AC AD AG C D G.
  transitivity (fmap[G] (@finite_hom_sum E (@Add_Preadditive C PC) X X
    (tuple_length X) (fun i => add_inj X i ∘[E] add_pr X i))).
  - etransitivity.
    + apply finite_hom_sum_respects; intro i. symmetry; apply (@fmap_comp E D G).
    + symmetry; apply (@additive_fmap_sum E D AE GD G AG).
  - etransitivity; [apply (@fmap_respects E D G X X); exact (@add_resolution C PC X)|].
    exact (@fmap_id E D G X).
Qed.

Local Lemma competitor_entry {X Y : AddTuple C} (m : X ~{E}~> Y) i j :
  (fmap[G] (add_pr Y j) ∘[D] fmap[G] m) ∘[D] fmap[G] (add_inj X i)
    ≈ fmap[G] (fmap[J] (m j i)).
Proof.
  transitivity (fmap[G] ((add_pr Y j ∘[E] m) ∘[E] add_inj X i)).
  - symmetry. etransitivity; [apply (@fmap_comp E D G)|].
    apply compose_respects; [apply (@fmap_comp E D G)|reflexivity].
  - exact (@fmap_respects E D G _ _ _ _ (@add_entry C PC X Y m j i)).
Qed.

Section Components.
Context (a : ∀ x : C, F x ≅ G (add_single x)).
Context (square : ∀ (x y : C) (u : x ~{C}~> y),
  fmap[F] u ≈ from (a y) ∘[D] fmap[G] (fmap[J] u) ∘[D] to (a x)).

Local Definition forward_desc (X : AddTuple C) :=
  icoprod_desc (add_image_coproduct AD F X)
    (fun i => fmap[G] (add_inj X i) ∘[D] to (a (tuple_at X i))).
Local Definition backward_desc (X : AddTuple C) :=
  iprod_desc (add_image_product AD F X)
    (fun i => from (a (tuple_at X i)) ∘[D] fmap[G] (add_pr X i)).

Local Definition forward (X : AddTuple C) : add_image AD F X ~{D}~> G X :=
  unique_obj (forward_desc X).
Local Definition backward (X : AddTuple C) : G X ~{D}~> add_image AD F X :=
  unique_obj (backward_desc X).

Local Lemma forward_inj (X : AddTuple C) i :
  forward X ∘[D] add_image_inj AD F X i ≈ fmap[G] (add_inj X i) ∘[D] to (a (tuple_at X i)).
Proof. exact (unique_property (forward_desc X) i). Qed.
Local Lemma backward_proj (X : AddTuple C) i :
  add_image_proj AD F X i ∘[D] backward X ≈ from (a (tuple_at X i)) ∘[D] fmap[G] (add_pr X i).
Proof. exact (unique_property (backward_desc X) i). Qed.

Local Lemma comparison_square {X Y : AddTuple C} (m : X ~{E}~> Y) :
  fmap[H] m ≈ (backward Y ∘[D] fmap[G] m) ∘[D] forward X.
Proof using AC AD AF C D F G a square.
  symmetry; apply (@add_image_ext C D AD F X Y); intros i j.
  transitivity (fmap[F] (m j i)).
  - unfold add_image_entry, mat_entry.
    transitivity (((add_image_proj AD F Y j ∘[D] backward Y) ∘[D] fmap[G] m)
      ∘[D] (forward X ∘[D] add_image_inj AD F X i)).
    + now rewrite !comp_assoc.
    + rewrite backward_proj, forward_inj.
      transitivity ((from (a (tuple_at Y j)) ∘[D]
        ((fmap[G] (add_pr Y j) ∘[D] fmap[G] m) ∘[D] fmap[G] (add_inj X i)))
        ∘[D] to (a (tuple_at X i))).
      * now rewrite !comp_assoc.
      * rewrite competitor_entry. symmetry; exact (square _ _ (m j i)).
  - symmetry; exact (add_image_mor_entry AC AD F m i j).
Qed.

Local Lemma forward_backward (X : AddTuple C) :
  forward X ∘[D] backward X ≈ @id D (G X).
Proof using AC AD AG C D F G a.
  etransitivity.
  { exact (@finite_biproduct_contract D (@additive_zero D AD) (@additive_biproducts D AD)
      PD _ (add_image_family F X) _ _ (backward X) (forward X)). }
  transitivity (@finite_hom_sum D PD _ _ (tuple_length X) (fun i =>
    fmap[G] (add_inj X i) ∘[D] fmap[G] (add_pr X i))).
  - apply finite_hom_sum_respects; intro i.
    change ((forward X ∘[D] add_image_inj AD F X i) ∘[D]
      (add_image_proj AD F X i ∘[D] backward X) ≈
      fmap[G] (add_inj X i) ∘[D] fmap[G] (add_pr X i)).
    rewrite forward_inj, backward_proj.
    transitivity ((fmap[G] (add_inj X i) ∘[D]
      (to (a (tuple_at X i)) ∘[D] from (a (tuple_at X i)))) ∘[D] fmap[G] (add_pr X i)).
    + now rewrite !comp_assoc.
    + now rewrite iso_to_from, id_right.
  - exact (competitor_resolution X).
Qed.

Local Lemma backward_forward (X : AddTuple C) :
  backward X ∘[D] forward X ≈ @id D (add_image AD F X).
Proof using AC AD AF C D F G a square.
  pose proof (comparison_square (@id E X)) as e.
  rewrite (@fmap_id E D H X), (@fmap_id E D G X), id_right in e.
  symmetry; exact e.
Qed.

Local Definition comparison_iso (X : AddTuple C) : H X ≅ G X :=
  @Build_Isomorphism D _ _ (forward X) (backward X)
    (forward_backward X) (backward_forward X).
End Components.

Theorem Add_extend_unique (p : F ≈ G ◯ J) : H ≈ G.
Proof using AC AD AF AG C D F G.
  destruct p as [a square]. exists (comparison_iso a square).
  intros X Y m. exact (comparison_square a square m).
Qed.
End Competitor.

End ExtensionProperty.

(** The universal arrow, using natural isomorphisms in the functor setoid.
    [AdditiveFunctor] uses a common hom universe; object levels may differ. *)
Theorem Add_universal {C D : Category} (AC : AbEnriched C) (AD : Additive D)
  (F : C ⟶ D) (AF : @AdditiveFunctor C D AC (@Additive_AbEnriched D AD) F) :
  ∃! G : (@Add C (@abenriched_preadditive C AC)) ⟶ D,
    (@AdditiveFunctor _ D (@Add_AbEnriched C AC) (@Additive_AbEnriched D AD) G *
     (F ≈ G ◯ (@Add_inclusion C (@abenriched_preadditive C AC))))%type.
Proof.
  unshelve eexists.
  - exact (Add_extend AC AD F AF).
  - split; [exact (Add_extend_additive AC AD F AF)|exact (Add_extend_restrict AC AD F AF)].
  - intros G [AG p]; exact (Add_extend_unique AC AD F AF G AG p).
Qed.
