Require Import Category.Lib.
Require Import Category.Theory.EckmannHilton.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Morphisms.
Require Import Category.Structure.Terminal.
Require Import Category.Structure.Initial.
Require Import Category.Structure.Cartesian.
Require Import Category.Structure.Cocartesian.
Require Import Category.Structure.Bicartesian.
Require Import Category.Construction.Opposite.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Biproduct.
Require Import Category.Structure.Preadditive.

Generalizable All Variables.

(** * Semiadditive categories *)

(* nLab:      https://ncatlab.org/nlab/show/semiadditive+category
   Wikipedia: https://en.wikipedia.org/wiki/Biproduct

   A semiadditive category is a category in which finite products and finite
   coproducts exist and coincide (as biproducts).  Its hom-setoids are then
   canonically commutative monoids, and this file proves the two theorems
   that make the slogan precise, in both directions:

   (i)  [biproduct_addition]: in a category enriched in commutative monoids
        (a [Preadditive] category in the CMon sense of
        Structure/Preadditive.v) with a zero object, biproducts express the
        enrichment: f + g ≈ ∇ ∘ (f ⊕ g) ∘ Δ. The enrichment makes each
        chosen product and each chosen coproduct a biproduct
        ([cartesian_biproduct], [cocartesian_biproduct]). If both are
        given, [can_comparison_iso] inverts the specified comparison,
        without identifying their carriers.

   (ii) [bicartesian_preadditive]: conversely, in a bicartesian category
        with a zero object where the canonical comparison morphism
        x + y ~> x × y ([can_comparison]) is invertible, the convolution

            f + g  :=  (f ▽ g) ∘ can⁻¹ ∘ ⟨id, id⟩

        makes the category preadditive.  Commutativity and associativity
        of the convolution follow from an Eckmann–Hilton argument: the
        coproduct-flavoured convolution [conv] and the product-flavoured
        convolution [conv_pr] share the unit 0 and satisfy the interchange
        law (via [fork_merge] of Structure/Bicartesian.v), hence coincide
        and are commutative and associative. *)

(** ** Theorem (i): biproducts realize the preadditive structure *)

Section BiproductAddition.

Context {C : Category}.
Context `{Z : @ZeroObject C}.
Context `{P : @Preadditive C}.

(* The identity of a biproduct decomposes as the sum of its two
   "projection-then-injection" idempotents.  Both sides mediate the product
   cone (bi_exl, bi_exr), so they agree by the uniqueness half of the
   product universal property. *)
Theorem biproduct_id_decomp {x y : C} (B : Biproduct x y) :
  padd (bi_inl B ∘ bi_exl B) (bi_inr B ∘ bi_exr B) ≈ id.
Proof.
  apply (bi_pair_eq B (bi_exl B) (bi_exr B)).
  - rewrite compose_padd_left.
    rewrite !comp_assoc.
    rewrite bi_exl_inl, bi_exl_inr.
    rewrite id_left.
    rewrite zero_mor_right.
    rewrite <- pzero_zero_mor.
    apply padd_zero_right.
  - rewrite compose_padd_left.
    rewrite !comp_assoc.
    rewrite bi_exr_inl, bi_exr_inr.
    rewrite id_left.
    rewrite zero_mor_right.
    rewrite <- pzero_zero_mor.
    apply padd_zero_left.
  - apply id_right.
  - apply id_right.
Qed.

(* Every morphism into a biproduct is the sum of its two components,
   reinjected.  This is the identity decomposition transported along the
   pairing. *)
Lemma bi_pair_decomp {x y z : C} (B : Biproduct x y)
  (f : z ~> x) (g : z ~> y) :
  bi_pair B f g ≈ padd (bi_inl B ∘ f) (bi_inr B ∘ g).
Proof.
  transitivity (id ∘ bi_pair B f g).
  - now rewrite id_left.
  - rewrite <- (biproduct_id_decomp B).
    rewrite compose_padd_right.
    apply padd_respects.
    + now rewrite <- comp_assoc, bi_exl_pair.
    + now rewrite <- comp_assoc, bi_exr_pair.
Qed.

(* Copairing against pairing computes the matrix product: a 1×2 row against
   a 2×1 column yields the sum of the diagonal composites. *)
Lemma bi_copair_pair {x y z w : C} (B : Biproduct x y)
  (u : x ~> w) (v : y ~> w) (f : z ~> x) (g : z ~> y) :
  bi_copair B u v ∘ bi_pair B f g ≈ padd (u ∘ f) (v ∘ g).
Proof.
  rewrite bi_pair_decomp.
  rewrite compose_padd_left.
  apply padd_respects.
  - now rewrite comp_assoc, bi_copair_inl.
  - now rewrite comp_assoc, bi_copair_inr.
Qed.

(* Pairing fuses with the biproduct's functorial action. *)
Lemma bimap_bi_pair {x y x' y' z : C}
  (B : Biproduct x y) (B' : Biproduct x' y')
  (f : x ~> x') (g : y ~> y') (h : z ~> x) (k : z ~> y) :
  bimap B B' f g ∘ bi_pair B h k ≈ bi_pair B' (f ∘ h) (g ∘ k).
Proof.
  symmetry.
  apply bi_pair_unique.
  - rewrite comp_assoc.
    rewrite bimap_exl.
    now rewrite <- comp_assoc, bi_exl_pair.
  - rewrite comp_assoc.
    rewrite bimap_exr.
    now rewrite <- comp_assoc, bi_exr_pair.
Qed.

(* The first canonical theorem: the enrichment addition is computed by the
   biproduct as f + g ≈ ∇ ∘ (f ⊕ g) ∘ Δ. *)
Theorem biproduct_addition {x y : C} (B : Biproduct x x) (B' : Biproduct y y)
  (f g : x ~> y) :
  padd f g ≈ bi_copair B' id id ∘ bimap B B' f g ∘ bi_pair B id id.
Proof.
  rewrite <- comp_assoc.
  rewrite bimap_bi_pair.
  rewrite bi_copair_pair.
  now rewrite !id_left, !id_right.
Qed.

End BiproductAddition.

(** ** Theorem (i), continued: products are biproducts in a preadditive
    category *)

Section CartesianBiproduct.

Context {C : Category}.
Context `{Z : @ZeroObject C}.
Context `{P : @Preadditive C}.
Context `{H : @Cartesian C}.

(* The product-side universal property, packaged for the biproduct record:
   the mediator is the fork, and uniqueness is [ump_products]. *)
Definition cartesian_bi_is_product (x y z : C) (f : z ~> x) (g : z ~> y) :
  ∃! h : z ~> x × y, (exl ∘ h ≈ f) ∧ (exr ∘ h ≈ g).
Proof.
  unshelve refine {| unique_obj := f △ g |}.
  - split.
    + apply exl_fork.
    + apply exr_fork.
  - intros v Hv.
    symmetry.
    now apply ump_products.
Defined.

(* The identity decomposition for the product equipped with the additive
   injections id △ 0 and 0 △ id.  Both sides mediate the cone (exl, exr). *)
Lemma cartesian_id_decomp {x y : C} :
  padd ((id △ zero_mor) ∘ exl) ((zero_mor △ id) ∘ exr) ≈ id[x × y].
Proof.
  rewrite <- fork_exl_exr.
  apply ump_products; split.
  - rewrite compose_padd_left.
    rewrite !comp_assoc.
    rewrite !exl_fork.
    rewrite id_left.
    rewrite zero_mor_right.
    rewrite <- pzero_zero_mor.
    apply padd_zero_right.
  - rewrite compose_padd_left.
    rewrite !comp_assoc.
    rewrite !exr_fork.
    rewrite id_left.
    rewrite zero_mor_right.
    rewrite <- pzero_zero_mor.
    apply padd_zero_left.
Qed.

(* The coproduct-side universal property of the product: the mediator out of
   x × y is the sum of the composites through the projections, and its
   uniqueness follows from [cartesian_id_decomp]. *)
Definition cartesian_bi_is_coproduct (x y z : C) (f : x ~> z) (g : y ~> z) :
  ∃! h : x × y ~> z,
    (h ∘ (id △ zero_mor) ≈ f) ∧ (h ∘ (zero_mor △ id) ≈ g).
Proof using C H P Z.
  unshelve refine {| unique_obj := padd (f ∘ exl) (g ∘ exr) |}.
  - split.
    + rewrite compose_padd_right.
      rewrite <- !comp_assoc.
      rewrite exl_fork, exr_fork.
      rewrite id_right.
      rewrite zero_mor_left.
      rewrite <- pzero_zero_mor.
      apply padd_zero_right.
    + rewrite compose_padd_right.
      rewrite <- !comp_assoc.
      rewrite exl_fork, exr_fork.
      rewrite id_right.
      rewrite zero_mor_left.
      rewrite <- pzero_zero_mor.
      apply padd_zero_left.
  - intros v Hv.
    destruct Hv as [Hl Hr].
    symmetry.
    transitivity (v ∘ padd ((id △ zero_mor) ∘ exl) ((zero_mor △ id) ∘ exr)).
    + rewrite cartesian_id_decomp.
      now rewrite id_right.
    + rewrite compose_padd_left.
      rewrite !comp_assoc.
      rewrite Hl, Hr.
      reflexivity.
Defined.

(* In a preadditive category, every binary product is a biproduct: the
   injections are id △ 0 and 0 △ id, and the four interaction laws are the
   fork computation rules. *)
Definition cartesian_biproduct (x y : C) : Biproduct x y := {|
  biproduct_obj := x × y;
  bi_inl := id △ zero_mor;
  bi_inr := zero_mor △ id;
  bi_exl := exl;
  bi_exr := exr;
  bi_exl_inl := exl_fork id zero_mor;
  bi_exr_inr := exr_fork zero_mor id;
  bi_exl_inr := exl_fork zero_mor id;
  bi_exr_inl := exr_fork id zero_mor;
  bi_is_product := cartesian_bi_is_product x y;
  bi_is_coproduct := cartesian_bi_is_coproduct x y
|}.

(* Corollary: a preadditive category with finite products has all binary
   biproducts. *)
Definition cartesian_has_biproducts : HasBiproducts C := {|
  biproduct := cartesian_biproduct
|}.

End CartesianBiproduct.

(** In a preadditive category with a zero object, a coproduct equipped
    with projections satisfying the four Kronecker equations is also a
    product. The bridge needs the universal property of this coproduct,
    not a [Cocartesian] structure on the whole category. *)
Module CoproductBridge.
(* Preserve the section dependencies of the original adjunction API. *)
Local Set Default Proof Using "All".
Section CoproductBiproduct.

Context {C : Category}.
Context `{Z : @ZeroObject C}.
Context `{P : @Preadditive C}.

Section Bridge.

Context {x y b : C}.
Context (i1 : x ~> b) (i2 : y ~> b) (p1 : b ~> x) (p2 : b ~> y).
Context (H11 : p1 ∘ i1 ≈ id) (H22 : p2 ∘ i2 ≈ id).
Context (H12 : p1 ∘ i2 ≈ zero_mor) (H21 : p2 ∘ i1 ≈ zero_mor).
Context (Hco : ∀ (z : C) (f : x ~> z) (g : y ~> z),
                 ∃! h : b ~> z, (h ∘ i1 ≈ f) ∧ (h ∘ i2 ≈ g)).

(* Two morphisms out of b that agree on both injections agree. *)
Lemma additive_coprod_ext {z : C} (u v : b ~> z) :
  u ∘ i1 ≈ v ∘ i1 → u ∘ i2 ≈ v ∘ i2 → u ≈ v.
Proof.
  intros Hl Hr.
  transitivity (unique_obj (Hco z (u ∘ i1) (u ∘ i2))).
  - symmetry.
    apply (uniqueness (Hco z (u ∘ i1) (u ∘ i2)) u).
    split; reflexivity.
  - apply (uniqueness (Hco z (u ∘ i1) (u ∘ i2)) v).
    split; [ now symmetry | now symmetry ].
Qed.

(* The identity decomposition.  Both sides restrict to i1 along i1 and
   to i2 along i2, so [additive_coprod_ext] identifies them. *)
Lemma coprod_id_decomp : padd (i1 ∘ p1) (i2 ∘ p2) ≈ id.
Proof.
  apply additive_coprod_ext.
  - rewrite compose_padd_right.
    rewrite <- !comp_assoc.
    rewrite H11, H21.
    rewrite id_right, zero_mor_left.
    rewrite <- pzero_zero_mor.
    now rewrite padd_zero_right, id_left.
  - rewrite compose_padd_right.
    rewrite <- !comp_assoc.
    rewrite H12, H22.
    rewrite id_right, zero_mor_left.
    rewrite <- pzero_zero_mor.
    now rewrite padd_zero_left, id_left.
Qed.

(* The product half: the mediator into b is the sum of the reinjected
   legs, and uniqueness is [coprod_id_decomp] applied to a competitor. *)
Definition coprod_is_product (z : C) (f : z ~> x) (g : z ~> y) :
  ∃! h : z ~> b, (p1 ∘ h ≈ f) ∧ (p2 ∘ h ≈ g).
Proof.
  unshelve refine {| unique_obj := padd (i1 ∘ f) (i2 ∘ g) |}.
  - split.
    + rewrite compose_padd_left.
      rewrite !comp_assoc.
      rewrite H11, H12.
      rewrite id_left, zero_mor_right.
      rewrite <- pzero_zero_mor.
      apply padd_zero_right.
    + rewrite compose_padd_left.
      rewrite !comp_assoc.
      rewrite H21, H22.
      rewrite id_left, zero_mor_right.
      rewrite <- pzero_zero_mor.
      apply padd_zero_left.
  - intros v [Hl Hr].
    symmetry.
    transitivity (padd (i1 ∘ p1) (i2 ∘ p2) ∘ v).
    + now rewrite coprod_id_decomp, id_left.
    + rewrite compose_padd_right.
      rewrite <- !comp_assoc.
      now rewrite Hl, Hr.
Defined.

Definition biproduct_of_coproduct : Biproduct x y := {|
  biproduct_obj := b;
  bi_inl := i1;
  bi_inr := i2;
  bi_exl := p1;
  bi_exr := p2;
  bi_exl_inl := H11;
  bi_exr_inr := H22;
  bi_exl_inr := H12;
  bi_exr_inl := H21;
  bi_is_product := coprod_is_product;
  bi_is_coproduct := Hco
|}.

(* The bridge keeps the data it was given: the object and all four
   structure maps are the supplied ones on the nose, so a consumer may
   read them back without a comparison morphism. *)
Example bridge_inl_strict : bi_inl biproduct_of_coproduct = i1.
Proof. exact eq_refl. Qed.

End Bridge.
End CoproductBiproduct.
End CoproductBridge.

Section CocartesianBiproduct.

Context {C : Category}.
Context `{Z : @ZeroObject C} `{P : @Preadditive C} `{D : @Cocartesian C}.

(** Mac Lane VIII.2, Theorem 2, coproduct direction. Retain the chosen
    object and injections; the projections are the cotuples [id ▽ zero_mor]
    and [zero_mor ▽ id]. Its coproduct property is the product UMP in [C^op]. *)
Definition cocartesian_biproduct (x y : C) : Biproduct x y :=
  @CoproductBridge.biproduct_of_coproduct C Z P x y (x + y)%object
    inl inr (id ▽ zero_mor) (zero_mor ▽ id)
    (inl_merge id zero_mor) (inr_merge zero_mor id)
    (inr_merge id zero_mor) (inl_merge zero_mor id)
    (@cartesian_bi_is_product (C^op) D x y).

Definition cocartesian_has_biproducts : HasBiproducts C :=
  {| biproduct := cocartesian_biproduct |}.

End CocartesianBiproduct.

(** ** Theorem (ii): semiadditivity from a bicartesian category with an
    invertible canonical comparison *)

Section BicartesianSemiadditive.

Context {C : Category}.
Context `{Z : @ZeroObject C}.
Context `{HC : @Cartesian C}.
Context `{HD : @Cocartesian C}.

(* Two morphisms into a product agree when their projections agree. *)
Lemma fork_ext {x y z : C} (u v : x ~> y × z) :
  exl ∘ u ≈ exl ∘ v → exr ∘ u ≈ exr ∘ v → u ≈ v.
Proof.
  intros Hl Hr.
  transitivity ((exl ∘ u) △ (exr ∘ u)).
  - rewrite fork_comp, fork_exl_exr.
    now rewrite id_left.
  - rewrite Hl, Hr.
    rewrite fork_comp, fork_exl_exr.
    now rewrite id_left.
Qed.

(* Dually, two morphisms out of a coproduct agree when their restrictions
   along the injections agree. *)
Lemma merge_ext {x y z : C} (u v : x + y ~{C}~> z) :
  u ∘ inl ≈ v ∘ inl → u ∘ inr ≈ v ∘ inr → u ≈ v.
Proof.
  intros Hl Hr.
  transitivity ((u ∘ inl) ▽ (u ∘ inr)).
  - rewrite merge_comp, merge_inl_inr.
    now rewrite id_right.
  - rewrite Hl, Hr.
    rewrite merge_comp, merge_inl_inr.
    now rewrite id_right.
Qed.

(* The canonical comparison morphism from the coproduct to the product,
   the "identity matrix" ((id, 0), (0, id)). *)
Definition can_comparison (x y : C) : x + y ~{C}~> x × y :=
  (id △ zero_mor) ▽ (zero_mor △ id).

(* The two column computations... *)
Lemma can_inl {x y : C} : can_comparison x y ∘ inl ≈ id △ zero_mor.
Proof. apply inl_merge. Qed.

Lemma can_inr {x y : C} : can_comparison x y ∘ inr ≈ zero_mor △ id.
Proof. apply inr_merge. Qed.

(* ...and the four matrix entries of the comparison. *)
Lemma exl_can_inl {x y : C} : exl ∘ can_comparison x y ∘ inl ≈ id.
Proof.
  rewrite <- comp_assoc, can_inl.
  apply exl_fork.
Qed.

Lemma exr_can_inl {x y : C} : exr ∘ can_comparison x y ∘ inl ≈ zero_mor.
Proof.
  rewrite <- comp_assoc, can_inl.
  apply exr_fork.
Qed.

Lemma exl_can_inr {x y : C} : exl ∘ can_comparison x y ∘ inr ≈ zero_mor.
Proof.
  rewrite <- comp_assoc, can_inr.
  apply exl_fork.
Qed.

Lemma exr_can_inr {x y : C} : exr ∘ can_comparison x y ∘ inr ≈ id.
Proof.
  rewrite <- comp_assoc, can_inr.
  apply exr_fork.
Qed.

(** Mac Lane VIII.2, Exercise 1. The inverse sends the two biproduct
    injections into the product back to the chosen coproduct injections.
    Uniqueness out of these two coproducts gives the inverse laws. *)
Definition can_comparison_iso `{P : @Preadditive C} (x y : C) :
  IsIsomorphism (can_comparison x y).
Proof.
  pose (B := @cartesian_biproduct C Z P HC x y).
  pose (v := bi_copair B (@inl C HD x y) (@inr C HD x y)).
  assert (vl : v ∘ bi_inl B ≈ inl) by apply bi_copair_inl.
  assert (vr : v ∘ bi_inr B ≈ inr) by apply bi_copair_inr.
  refine (@Build_IsIsomorphism C _ _ (can_comparison x y) v _ _).
  - apply (bi_copair_eq B (bi_inl B) (bi_inr B)).
    + transitivity (can_comparison x y ∘ (v ∘ bi_inl B)).
      * apply comp_assoc_sym.
      * rewrite vl. apply can_inl.
    + transitivity (can_comparison x y ∘ (v ∘ bi_inr B)).
      * apply comp_assoc_sym.
      * rewrite vr. apply can_inr.
    + apply id_left.
    + apply id_left.
  - apply merge_ext.
    + transitivity (v ∘ (can_comparison x y ∘ inl)).
      * apply comp_assoc_sym.
      * rewrite can_inl, id_left. exact vl.
    + transitivity (v ∘ (can_comparison x y ∘ inr)).
      * apply comp_assoc_sym.
      * rewrite can_inr, id_left. exact vr.
Defined.

(* Converse direction: here no enrichment is given, so invertibility is a hypothesis. *)
Context (E : ∀ x y : C, IsIsomorphism (can_comparison x y)).

Definition can_inv (x y : C) : x × y ~{C}~> x + y :=
  @two_sided_inverse C _ _ (can_comparison x y) (E x y).

Lemma can_can_inv {x y : C} : can_comparison x y ∘ can_inv x y ≈ id.
Proof. exact (@is_right_inverse C _ _ (can_comparison x y) (E x y)). Qed.

Lemma can_inv_can {x y : C} : can_inv x y ∘ can_comparison x y ≈ id.
Proof. exact (@is_left_inverse C _ _ (can_comparison x y) (E x y)). Qed.

(* Cancellation forms of the inverse laws, shaped for rewriting inside
   right-associated composites. *)
Lemma can_can_inv_cancel {x y z : C} (h : z ~> x × y) :
  can_comparison x y ∘ (can_inv x y ∘ h) ≈ h.
Proof.
  rewrite comp_assoc, can_can_inv.
  now rewrite id_left.
Qed.

Lemma can_inv_can_cancel {x y z : C} (h : z ~> x + y) :
  can_inv x y ∘ (can_comparison x y ∘ h) ≈ h.
Proof.
  rewrite comp_assoc, can_inv_can.
  now rewrite id_left.
Qed.

(* The inverse sends the additive injections of the product back to the
   coproduct injections. *)
Lemma can_inv_fork_inl {x y : C} : can_inv x y ∘ (id △ zero_mor) ≈ inl.
Proof.
  rewrite <- can_inl.
  apply can_inv_can_cancel.
Qed.

Lemma can_inv_fork_inr {x y : C} : can_inv x y ∘ (zero_mor △ id) ≈ inr.
Proof.
  rewrite <- can_inr.
  apply can_inv_can_cancel.
Qed.

(* The convolution addition on hom-setoids, in its coproduct-flavoured form
   (sum after the coproduct copairing)...

       x --⟨id,id⟩--> x × x --can⁻¹--> x + x --f ▽ g--> y            *)
Definition conv {x y : C} (f g : x ~> y) : x ~> y :=
  (f ▽ g) ∘ can_inv x x ∘ (id △ id).

(* ...and in its product-flavoured form (sum before the product pairing):

       x --f △ g--> y × y --can⁻¹--> y + y --[id,id]--> y            *)
Definition conv_pr {x y : C} (f g : x ~> y) : x ~> y :=
  (id ▽ id) ∘ can_inv y y ∘ (f △ g).

#[local] Instance conv_respects {x y : C} :
  Proper (equiv ==> equiv ==> equiv) (@conv x y).
Proof.
  intros f1 f2 Hf g1 g2 Hg.
  unfold conv.
  now rewrite Hf, Hg.
Qed.

#[local] Instance conv_pr_respects {x y : C} :
  Proper (equiv ==> equiv ==> equiv) (@conv_pr x y).
Proof.
  intros f1 f2 Hf g1 g2 Hg.
  unfold conv_pr.
  now rewrite Hf, Hg.
Qed.

(* Copairing with a zero component factors through a single projection. *)
Lemma merge_zero_left {x y : C} (f : x ~> y) :
  zero_mor ▽ f ≈ (f ∘ exr) ∘ can_comparison x x.
Proof.
  apply merge_ext.
  - rewrite inl_merge.
    rewrite <- !comp_assoc.
    rewrite can_inl.
    rewrite exr_fork.
    now rewrite zero_mor_left.
  - rewrite inr_merge.
    rewrite <- !comp_assoc.
    rewrite can_inr.
    rewrite exr_fork.
    now rewrite id_right.
Qed.

Lemma merge_zero_right {x y : C} (f : x ~> y) :
  f ▽ zero_mor ≈ (f ∘ exl) ∘ can_comparison x x.
Proof.
  apply merge_ext.
  - rewrite inl_merge.
    rewrite <- !comp_assoc.
    rewrite can_inl.
    rewrite exl_fork.
    now rewrite id_right.
  - rewrite inr_merge.
    rewrite <- !comp_assoc.
    rewrite can_inr.
    rewrite exl_fork.
    now rewrite zero_mor_left.
Qed.

(* Dually, pairing with a zero component factors through a single
   injection. *)
Lemma fork_zero_left {x y : C} (f : x ~> y) :
  zero_mor △ f ≈ can_comparison y y ∘ (inr ∘ f).
Proof.
  apply fork_ext.
  - rewrite exl_fork.
    rewrite !comp_assoc.
    rewrite exl_can_inr.
    now rewrite zero_mor_right.
  - rewrite exr_fork.
    rewrite !comp_assoc.
    rewrite exr_can_inr.
    now rewrite id_left.
Qed.

Lemma fork_zero_right {x y : C} (f : x ~> y) :
  f △ zero_mor ≈ can_comparison y y ∘ (inl ∘ f).
Proof.
  apply fork_ext.
  - rewrite exl_fork.
    rewrite !comp_assoc.
    rewrite exl_can_inl.
    now rewrite id_left.
  - rewrite exr_fork.
    rewrite !comp_assoc.
    rewrite exr_can_inl.
    now rewrite zero_mor_right.
Qed.

(* The zero morphism is a two-sided unit for both convolutions. *)
Lemma conv_zero_left {x y : C} (f : x ~> y) : conv zero_mor f ≈ f.
Proof.
  unfold conv.
  rewrite merge_zero_left.
  rewrite <- !comp_assoc.
  rewrite can_can_inv_cancel.
  rewrite exr_fork.
  now rewrite id_right.
Qed.

Lemma conv_zero_right {x y : C} (f : x ~> y) : conv f zero_mor ≈ f.
Proof.
  unfold conv.
  rewrite merge_zero_right.
  rewrite <- !comp_assoc.
  rewrite can_can_inv_cancel.
  rewrite exl_fork.
  now rewrite id_right.
Qed.

Lemma conv_pr_zero_left {x y : C} (f : x ~> y) : conv_pr zero_mor f ≈ f.
Proof.
  unfold conv_pr.
  rewrite fork_zero_left.
  rewrite <- !comp_assoc.
  rewrite can_inv_can_cancel.
  rewrite comp_assoc.
  rewrite inr_merge.
  now rewrite id_left.
Qed.

Lemma conv_pr_zero_right {x y : C} (f : x ~> y) : conv_pr f zero_mor ≈ f.
Proof.
  unfold conv_pr.
  rewrite fork_zero_right.
  rewrite <- !comp_assoc.
  rewrite can_inv_can_cancel.
  rewrite comp_assoc.
  rewrite inl_merge.
  now rewrite id_left.
Qed.

(* The Eckmann–Hilton interchange law between the two convolutions.  It is
   exactly the bicartesian interchange [fork_merge] of
   Structure/Bicartesian.v, conjugated by can⁻¹ on both sides. *)
Lemma conv_interchange {x y : C} (a b c d : x ~> y) :
  conv (conv_pr a b) (conv_pr c d) ≈ conv_pr (conv a c) (conv b d).
Proof.
  unfold conv, conv_pr.
  rewrite merge_comp.
  rewrite fork_merge.
  rewrite !fork_comp.
  rewrite !comp_assoc.
  reflexivity.
Qed.

(* The three consequences below are the abstract Eckmann–Hilton argument of
   Theory/EckmannHilton.v, read at the hom-setoid [x ~> y] with [conv] and
   [conv_pr] as the two operations.  Everything that argument asks for is
   already in hand: respectfulness is [conv_respects]/[conv_pr_respects],
   the four unit laws are the [conv_*_zero_*] lemmas above, and interchange
   is [conv_interchange].  Note that BOTH units are [zero_mor] here, so the
   abstract theorem's first conclusion ([eh_units], that the two units
   coincide) is [reflexivity] in this instance and is never invoked
   directly (the abstract proofs still route through it internally). *)

(* Eckmann–Hilton, first consequence: the two convolutions coincide.  Via
   the abstract [eh_ops] of Theory/EckmannHilton.v. *)
Lemma conv_conv_pr {x y : C} (f g : x ~> y) : conv f g ≈ conv_pr f g.
Proof.
  exact (eh_ops (@conv x y) (@conv_pr x y) zero_mor zero_mor
                (@conv_respects x y) (@conv_pr_respects x y)
                (@conv_zero_left x y) (@conv_zero_right x y)
                (@conv_pr_zero_left x y) (@conv_pr_zero_right x y)
                (@conv_interchange x y) f g).
Qed.

(* Eckmann–Hilton, second consequence: convolution is commutative.  Via the
   abstract [eh_comm] of Theory/EckmannHilton.v. *)
Lemma conv_comm {x y : C} (f g : x ~> y) : conv f g ≈ conv g f.
Proof.
  exact (eh_comm (@conv x y) (@conv_pr x y) zero_mor zero_mor
                 (@conv_respects x y) (@conv_pr_respects x y)
                 (@conv_zero_left x y) (@conv_zero_right x y)
                 (@conv_pr_zero_left x y) (@conv_pr_zero_right x y)
                 (@conv_interchange x y) f g).
Qed.

(* Eckmann–Hilton, third consequence: convolution is associative.  Via the
   abstract [eh_assoc] of Theory/EckmannHilton.v. *)
Lemma conv_assoc {x y : C} (f g h : x ~> y) :
  conv (conv f g) h ≈ conv f (conv g h).
Proof.
  exact (eh_assoc (@conv x y) (@conv_pr x y) zero_mor zero_mor
                  (@conv_respects x y) (@conv_pr_respects x y)
                  (@conv_zero_left x y) (@conv_zero_right x y)
                  (@conv_pr_zero_left x y) (@conv_pr_zero_right x y)
                  (@conv_interchange x y) f g h).
Qed.

(* Composition distributes over convolution on the left (computed in the
   coproduct-flavoured form)... *)
Lemma conv_compose_left {x y z : C} (h : y ~> z) (f g : x ~> y) :
  h ∘ conv f g ≈ conv (h ∘ f) (h ∘ g).
Proof.
  unfold conv.
  rewrite !comp_assoc.
  rewrite <- merge_comp.
  reflexivity.
Qed.

(* ...and on the right (computed in the product-flavoured form). *)
Lemma conv_compose_right {x y z : C} (f g : y ~> z) (h : x ~> y) :
  conv f g ∘ h ≈ conv (f ∘ h) (g ∘ h).
Proof.
  rewrite !conv_conv_pr.
  unfold conv_pr.
  rewrite <- !comp_assoc.
  rewrite <- fork_comp.
  reflexivity.
Qed.

(* The second canonical theorem: a bicartesian category with a zero object
   in which the canonical comparison x + y ~> x × y is invertible is
   preadditive (CMon-enriched), with convolution as addition and the zero
   morphism as unit.  Together with [cartesian_biproduct] this closes the
   loop: such a category is semiadditive, i.e. its products and coproducts
   are biproducts. *)
Definition bicartesian_preadditive : Preadditive C := {|
  padd := @conv;
  pzero := @zero_mor C Z;
  padd_respects := @conv_respects;
  padd_assoc := @conv_assoc;
  padd_comm := @conv_comm;
  padd_zero_left := @conv_zero_left;
  compose_padd_left := @conv_compose_left;
  compose_padd_right := @conv_compose_right;
  compose_pzero_left := @zero_mor_right C Z;
  compose_pzero_right := @zero_mor_left C Z
|}.

End BicartesianSemiadditive.
