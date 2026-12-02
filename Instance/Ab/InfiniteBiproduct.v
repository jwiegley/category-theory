Require Import Category.Lib.
Require Import Category.Lib.Setoid.Propositional.
Require Import Category.Theory.Category.
Require Import Category.Theory.Morphisms.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Algebra.Rig.
Require Import Category.Instance.Sets.
Require Import Category.Instance.CMon.
Require Import Category.Instance.Ab.
Require Import Category.Instance.Rng.
Require Import Category.Instance.Mod.
Require Import Category.Instance.Ab.Monoidal.
Require Import Category.Instance.Ab.Coproduct.
Require Import Category.Instance.Mod.Cogenerator.
Require Import Category.Instance.Mod.Free.
Require Import Category.Instance.Mod.FreeMonad.
Require Import Category.Instance.Mod.FreeMonad.FinSupp.
Require Import Category.Instance.Mod.Product.
Require Import Category.Instance.Mod.Representable.
Require Import Category.Structure.Limit.Product.
Require Import Category.Structure.Limit.Coproduct.
Require Import Category.Structure.Bicartesian.Matrix.
Require Import Category.Structure.Additive.
Require Import Category.Structure.AbCategory.
From Stdlib Require Import ZArith PeanoNat List Lia.

(** * The countable comparison in Ab

    For countably many copies of the additive group of integers, the
    comparison takes a finite linear combination to its coefficient
    sequence. Coefficients determine the combination, but no finite
    combination has every coefficient equal to one.
    Mac Lane, Categories for the Working Mathematician, §VIII.2, Exercise 2. *)

(** Bundle Ab's existing hom-group enrichment and binary biproducts. No
    new instance search path is needed to form the comparison. *)
Definition Ab_countable_comparison_additive : @Additive Ab :=
  @Build_Additive Ab Ab_Zero Ab_Preadditive Ab_Biproducts
    (@abneg Ab Ab_AbEnriched) (@abneg_respects Ab Ab_AbEnriched)
    (@padd_abneg Ab Ab_AbEnriched).

Definition integer_indices : Sets :=
  {| carrier := nat; is_setoid := eq_Setoid nat |}.

Definition integer_copies (_ : nat) : Ab := ZAb.

Local Lemma hom_from_integers {B : AbObject} (f : AbHom ZAb B) (n : Z) :
  cmon_map f n ≈ zsmul B n (cmon_map f ZAb_one).
Proof.
  pose proof (zsmul_hom f n ZAb_one) as H.
  now rewrite zsmul_int_one in H.
Qed.

(** Fix the point, not the scalar. At a basis vector this is the injection;
    at an arbitrary point it detects preservation of integer scalars. *)
Local Definition scalar_at (M : RModObject Int_Ring) (t : carrier (cmon_setoid M)) :
  AbHom ZAb (rm_ab M) := rm_hom (@rmod_by_element Int_Ring M t).

Local Definition ab_hom_as_Z_linear {M : RModObject Int_Ring} {B : Ab}
  (g : AbHom (rm_ab M) B) : RModHom M (AbZMod B).
Proof.
  refine (@Build_RModHom Int_Ring M (AbZMod B) g _). intros n t.
  pose proof (hom_from_integers (g ∘[Ab] scalar_at M t) n) as H.
  change (cmon_map g (rm_smul M n t) ≈
          zsmul B n (cmon_map g (rm_smul M ZAb_one t))) in H.
  refine (transitivity H _).
  apply zsmul_respects. now rewrite (rm_smul_one M t).
Defined.

Local Definition basis_module := @FreeModObject Int_Ring integer_indices.

Definition integer_direct_sum : Ab := rm_ab basis_module.

Definition integer_injection (i : nat) :
  integer_copies i ~{Ab}~> integer_direct_sum :=
  scalar_at basis_module (@fv_gen Int_Ring integer_indices i).

Local Definition basis_values {B : Ab} (k : ∀ i : nat, integer_copies i ~{Ab}~> B) :
  integer_indices ~{Sets}~> cmon_setoid B.
Proof.
  exact (@Build_SetoidMorphism _ (is_setoid integer_indices)
           _ (is_setoid (cmon_setoid B)) (fun i => cmon_map (k i) ZAb_one)
           ltac:(intros i j e; change (i = j) in e; destruct e; reflexivity)).
Defined.

Definition integer_direct_sum_coproduct :
  @IsIndexedCoproduct Ab nat integer_copies integer_direct_sum integer_injection.
Proof.
  apply Build_IsIndexedCoproduct. intros B k.
  pose (h := basis_values k).
  exists (rm_hom (fv_extend (R:=Int_Ring) (X:=integer_indices) (W:=AbZMod B) h)).
  - intros i n. change (zsmul B n (cmon_map (k i) ZAb_one) ≈ cmon_map (k i) n).
    symmetry. apply hom_from_integers.
  - intros g H t. symmetry.
    refine (fv_extend_unique (AbZMod B) h (ab_hom_as_Z_linear g) _ t).
    intro i.
    transitivity (cmon_map g (rm_smul basis_module ZAb_one (@fv_gen Int_Ring integer_indices i))).
    + now rewrite (rm_smul_one basis_module).
    + exact (H i ZAb_one).
Defined.

(** The product uses all sequences, with pointwise equality. Its
    universal property here ranges over homomorphisms in Ab. *)
Local Definition integer_modules (_ : nat) := Ring_RMod Int_Ring.

Definition integer_product : Ab := modprod_ab integer_modules.

Definition integer_projection (i : nat) :
  integer_product ~{Ab}~> integer_copies i := rm_hom (prod_proj integer_modules i).

Definition integer_tuple {B : Ab} (k : ∀ i : nat, B ~{Ab}~> integer_copies i) :
  B ~{Ab}~> integer_product.
Proof.
  exact (@Build_CMonHom (ab_cmon B) (ab_cmon integer_product)
    (@Build_SetoidMorphism _ (is_setoid (cmon_setoid B))
      _ (is_setoid (cmon_setoid integer_product)) (fun b i => cmon_map (k i) b)
      (fun b c e i => proper_morphism (cmon_map (k i)) b c e))
    (fun i => cmon_map_zero (k i)) (fun b c i => cmon_map_plus (k i) b c)).
Defined.

Definition integer_product_ump :
  @IsIndexedProduct Ab nat integer_copies integer_product integer_projection.
Proof.
  constructor; intros B k. exists (integer_tuple k).
  - intros i x. reflexivity.
  - intros g H x i. symmetry. exact (H i x).
Defined.

(** The arrow under test is the library's identity/zero matrix, not a
    separately chosen embedding of carriers. *)
Definition infinite_can : integer_direct_sum ~{Ab}~> integer_product :=
  can_matrix (Z:=@additive_zero Ab Ab_countable_comparison_additive)
    integer_copies Nat.eq_dec
    integer_direct_sum_coproduct integer_product_ump.

Definition integer_index_dec (i j : carrier integer_indices) :
  ((i ≈ j) + (i ≈ j → False))%type :=
  match Nat.eq_dec i j with left e => inl e | right n => inr n end.

Local Definition coefficient_arrow (i : nat) :
  integer_direct_sum ~{Ab}~> integer_copies i :=
  rm_hom (fv_extend (W:=Ring_RMod Int_Ring)
            (fv_probe_at Int_Ring integer_indices integer_index_dec i)).

Lemma integer_coefficients_canonical : integer_tuple coefficient_arrow ≈ infinite_can.
Proof.
  apply (can_matrix_unique (Z:=Ab_Zero) integer_copies Nat.eq_dec
           integer_direct_sum_coproduct integer_product_ump).
  - intros i n.
    change ((n * match integer_index_dec i i with inl _ => 1 | inr _ => 0 end)%Z = n).
    destruct (integer_index_dec i i) as [_|bad].
    + apply Z.mul_1_r.
    + destruct (bad (reflexivity i)).
  - intros i j ne n. transitivity (cmon_zero (integer_copies j)).
    + change ((n * match integer_index_dec j i with inl _ => 1 | inr _ => 0 end)%Z = 0%Z).
      destruct (integer_index_dec j i) as [e|_].
      * change (j = i) in e. congruence.
      * apply Z.mul_0_r.
    + symmetry. apply ab_zero_mor_value.
Qed.

Theorem infinite_can_coefficient (t : carrier (cmon_setoid integer_direct_sum)) (i : nat) :
  cmon_map infinite_can t i ≈ fv_coef Int_Ring integer_index_dec i t.
Proof. symmetry. exact (integer_coefficients_canonical t i). Qed.

Theorem infinite_can_monic : Monic infinite_can.
Proof.
  apply ab_injective_monic. intros s t H.
  apply (fv_coef_injective Int_Ring integer_indices integer_index_dec).
  intro i. exact (transitivity (symmetry (infinite_can_coefficient s i))
                    (transitivity (H i) (infinite_can_coefficient t i))).
Qed.

Local Lemma support_bound (l : list nat) (i : nat) :
  fs_mem integer_indices i l → (i <= fold_right Nat.max O l)%nat.
Proof.
  induction l as [|x l IH]; cbn [fs_mem fold_right]; intro m.
  - destruct m.
  - destruct m as [e|m].
    + change (i = x) in e. subst x. apply Nat.le_max_l.
    + eapply Nat.le_trans; [exact (IH m) | apply Nat.le_max_r].
Qed.

Theorem infinite_can_eventually_zero (t : carrier (cmon_setoid integer_direct_sum)) :
  { N : nat & ∀ i : nat, (N <= i)%nat →
      cmon_map infinite_can t i ≈ cmon_zero (integer_copies i) }.
Proof.
  set (l := fv_gens Int_Ring integer_indices t).
  exists (S (fold_right Nat.max O l)); intros i Hi.
  refine (transitivity (infinite_can_coefficient t i) _).
  apply (fv_coef_gens_support Int_Ring integer_indices integer_index_dec).
  intro m. pose proof (support_bound l i m). lia.
Defined.

Definition integer_ones : carrier (cmon_setoid integer_product) := fun _ => ZAb_one.

Lemma infinite_can_misses_ones (t : carrier (cmon_setoid integer_direct_sum)) :
  cmon_map infinite_can t ≈ integer_ones → False.
Proof.
  intro H. destruct (infinite_can_eventually_zero t) as [i Hi].
  pose proof (transitivity (symmetry (Hi i (Nat.le_refl i))) (H i)) as bad.
  change (0%Z = 1%Z) in bad. discriminate.
Qed.

Theorem infinite_can_not_epic : Epic infinite_can → False.
Proof.
  intro H. destruct (ab_epic_surjective infinite_can H integer_ones) as [t Ht].
  apply (infinite_can_misses_ones t).
  exact (@pequiv_to _ _ (cmon_prop integer_product) _ _ Ht).
Qed.

Theorem infinite_can_not_iso : IsIsomorphism infinite_can → False.
Proof.
  intro H. exact (infinite_can_not_epic (iso_to_epic (IsIsoToIso infinite_can H))).
Qed.
