Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Morphisms.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Construction.Product.
Require Import Category.Instance.Fun.
Require Import Category.Instance.Two.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Preadditive.
Require Import Category.Structure.Biproduct.
Require Import Category.Structure.Additive.
Require Import Category.Structure.Kernel.
Require Import Category.Structure.Abelian.
Require Import Category.Instance.Fun.Additive.
Require Import Category.Instance.Fun.Kernels.
Require Import Category.Instance.Fun.Abelian.
Require Import Category.Construction.Product.Abelian.

Section Diagrams.
Context {J C : Category} {AC : Abelian C}.

Example p543_fun_group {F G : J ⟶ C} (a b : F ⟹ G) (j : J) :
  transform[@padd ([J, C]) _ F G a b] j ≈ padd (transform[a] j) (transform[b] j)
  ∧ transform[@pneg ([J, C]) _ F G a] j ≈ pneg (transform[a] j)
  ∧ transform[@pzero ([J, C]) _ F G] j ≈ pzero.
Proof. repeat split; reflexivity. Qed.

Example p543_fun_null_arrow {x y : J} (u : x ~> y) :
  fmap[@zero_obj ([J, C]) _] u ≈ @id C zero_obj.
Proof. reflexivity. Qed.

Example p543_fun_biproduct (F G : J ⟶ C) (j : J) :
  let B := @biproduct ([J, C]) _ _ F G in
  let b := biproduct (F j) (G j) in
  transform[bi_exl B] j ≈ bi_exl b ∧ transform[bi_exr B] j ≈ bi_exr b
  ∧ transform[bi_inl B] j ≈ bi_inl b ∧ transform[bi_inr B] j ≈ bi_inr b.
Proof.
  intros B b. split; [reflexivity |]. split; [reflexivity |]. split.
  - apply (bi_pair_eq b id zero_mor).
    + etransitivity; [exact (bi_exl_inl B j) | apply fmap_id].
    + etransitivity; [exact (bi_exr_inl B j) | exact (@fun_zero_component J C _ F G j)].
    + apply bi_exl_inl.
    + apply bi_exr_inl.
  - apply (bi_pair_eq b zero_mor id).
    + etransitivity; [exact (bi_exl_inr B j) | exact (@fun_zero_component J C _ G F j)].
    + etransitivity; [exact (bi_exr_inr B j) | apply fmap_id].
    + apply bi_exl_inr.
    + apply bi_exr_inr.
Qed.

(** A componentwise vanishing hypothesis must yield a unique *natural*
    mediator through the specified monic or epic transformation. *)
Example p543_fun_normal_lift {X F G : J ⟶ C} (m : F ⟹ G)
  (M : @Monic ([J, C]) F G m) (h : X ⟹ G)
  (Hh : ∀ j : J, abelian_coker (transform[m] j) ∘ transform[h] j ≈ zero_mor) :
  ∃! u : X ~{[J, C]}~> F, m ∙ u ≈[Fun] h.
Proof.
  apply (kernel_desc (@abelian_monic_is_kernel ([J, C]) _ F G m M) h).
  intro j. etransitivity; [exact (Hh j) |].
  symmetry. exact (@fun_zero_component J C _ X (Fun_cokernel m) j).
Qed.

Example p543_fun_normal_desc {F G X : J ⟶ C} (e : F ⟹ G)
  (E : @Epic ([J, C]) F G e) (h : F ⟹ X)
  (Hh : ∀ j : J, transform[h] j ∘ abelian_kernel (transform[e] j) ≈ zero_mor) :
  ∃! u : G ~{[J, C]}~> X, u ∙ e ≈[Fun] h.
Proof.
  apply (cokernel_desc (@abelian_epic_is_cokernel ([J, C]) _ F G e E) h).
  intro j. etransitivity; [exact (Hh j) |].
  symmetry. exact (@fun_zero_component J C _ (Fun_kernel e) X j).
Qed.
End Diagrams.

Section WalkingArrow.
(** [Fun] requires its shape and target to share a hom/proof level.
    Since [_2] has Set-sized homs, [C] uses [Set] for that level. *)
Universe walk_obj.
Context {C : Category@{walk_obj Set Set}} {AC : Abelian C} {F G : _2 ⟶ C} (a : F ⟹ G).

Example p543_kernel_arrow :
  abelian_kernel (transform[a] TwoY) ∘ fmap[@abelian_kernel_obj ([_2, C]) _ F G a] TwoXY
  ≈[C] fmap[F] TwoXY ∘ abelian_kernel (transform[a] TwoX) :=
  fun_kernel_map_commutes a TwoXY.

Example p543_cokernel_arrow :
  fmap[@abelian_coker_obj ([_2, C]) _ F G a] TwoXY ∘ abelian_coker (transform[a] TwoX)
  ≈[C] abelian_coker (transform[a] TwoY) ∘ fmap[G] TwoXY :=
  fun_cokernel_map_commutes a TwoXY.
End WalkingArrow.

Section Products.
Context {C D : Category} {AC : Abelian C} {AD : Abelian D}.

Example p543_product_difference {x y : C ∏ D} (f g : x ~{C ∏ D}~> y) :
  let d := @psub (C ∏ D) _ x y f g in
  fst d ≈ psub (fst f) (fst g) ∧ snd d ≈ psub (snd f) (snd g).
Proof. split; reflexivity. Qed.

Example p543_product_injection (x y : C ∏ D) :
  let B := @biproduct (C ∏ D) _ _ x y in
  fst (bi_inl B) ≈ bi_inl (biproduct (fst x) (fst y))
  ∧ snd (bi_inl B) ≈ bi_inl (biproduct (snd x) (snd y)).
Proof.
  intro B. split.
  - apply (bi_pair_eq (biproduct (fst x) (fst y)) id zero_mor).
    + exact (fst (bi_exl_inl B)).
    + exact (fst (bi_exr_inl B)).
    + apply bi_exl_inl.
    + apply bi_exr_inl.
  - apply (bi_pair_eq (biproduct (snd x) (snd y)) id zero_mor).
    + exact (snd (bi_exl_inl B)).
    + exact (snd (bi_exr_inl B)).
    + apply bi_exl_inl.
    + apply bi_exr_inl.
Qed.

Example p543_product_legs {x y : C ∏ D} (f : x ~{C ∏ D}~> y) :
  let i := @abelian_kernel (C ∏ D) _ x y f in
  let e := @abelian_coker (C ∏ D) _ x y f in
  fst i ≈ abelian_kernel (fst f) ∧ snd i ≈ abelian_kernel (snd f)
  ∧ fst e ≈ abelian_coker (fst f) ∧ snd e ≈ abelian_coker (snd f).
Proof. repeat split; reflexivity. Qed.

Example p543_product_normal_lift {z x y : C ∏ D} (m : x ~{C ∏ D}~> y) (M : Monic m)
  (h : z ~{C ∏ D}~> y)
  (H1 : abelian_coker (fst m) ∘ fst h ≈ zero_mor)
  (H2 : abelian_coker (snd m) ∘ snd h ≈ zero_mor) :
  ∃! u : z ~{C ∏ D}~> x, fst m ∘ fst u ≈ fst h ∧ snd m ∘ snd u ≈ snd h :=
  kernel_desc (@abelian_monic_is_kernel (C ∏ D) _ x y m M) h (H1, H2).

Example p543_product_normal_desc {x y z : C ∏ D} (e : x ~{C ∏ D}~> y) (E : Epic e)
  (h : x ~{C ∏ D}~> z)
  (H1 : fst h ∘ abelian_kernel (fst e) ≈ zero_mor)
  (H2 : snd h ∘ abelian_kernel (snd e) ≈ zero_mor) :
  ∃! u : y ~{C ∏ D}~> z, fst u ∘ fst e ≈ fst h ∧ snd u ∘ snd e ≈ snd h :=
  cokernel_desc (@abelian_epic_is_cokernel (C ∏ D) _ x y e E) h (H1, H2).
End Products.

(** The bracket category itself uses a shared hom/proof level; it does
    not require the two object levels to coincide. Products also allow
    distinct hom levels in the two factors. *)
Section FunSizes.
Universes jo co h.
Constraint jo < co.
Context {J : Category@{jo h h}} {C : Category@{co h h}} {AC : Abelian C}.
Example p543_fun_sizes : Abelian ([J, C]) := @Fun_Abelian J C AC.
End FunSizes.

Section ProductSizes.
Universes co dob ch dh.
Constraint co < dob.
Constraint dh < ch.
Context {C : Category@{co ch ch}} {D : Category@{dob dh dh}}
  {AC : Abelian C} {AD : Abelian D}.
Example p543_product_sizes : Abelian (C ∏ D) := @Product_Abelian C D AC AD.
End ProductSizes.
