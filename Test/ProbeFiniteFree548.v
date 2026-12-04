Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Morphisms.
Require Import Category.Instance.Sets.
Require Import Category.Instance.CMon.
Require Import Category.Instance.Ab.
Require Import Category.Instance.Ab.Coproduct.
Require Import Category.Instance.Ab.Character.Finite.
Require Import Category.Instance.Ab.Finite.Abelian.
Require Import Category.Instance.Ab.Free.NonAbelian.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Kernel.
Require Import Category.Structure.Abelian.

Section FiniteConsumers.
Let T : FinAb := (ZMod2; ZMod2Finite).
Let D := finab_product T T.
Let i : T ~{FinAb}~> D := @finab_arrow T D (Ab_inl ZMod2 ZMod2).
Let j : T ~{FinAb}~> D := @finab_arrow T D (Ab_inr ZMod2 ZMod2).
Let p : D ~{FinAb}~> T := @finab_arrow D T (Ab_exr ZMod2 ZMod2).
Let annihilates : p ∘ i ≈ @zero_mor FinAb FinAb_Zero T T := Ab_exr_inl ZMod2 ZMod2.

(** The left summand of (Z/2)^2 lifts through the kernel of the right
    projection; dually the right projection descends to the quotient. *)
Example p548_kernel_lift :
  ∃! u : T ~{FinAb}~> finab_kernel_obj p, finab_kernel p ∘ u ≈ i :=
  kernel_desc (finab_kernel_is p) i annihilates.

Example p548_quotient_descent :
  ∃! u : finab_coker_obj i ~{FinAb}~> T, u ∘ finab_coker i ≈ p :=
  cokernel_desc (finab_coker_is i) p annihilates.

(** The quotient is not trivial: the descended right coordinate still
    distinguishes the right-hand generator from zero. *)
Example p548_right_survives :
  finab_coker i ∘ j ≈ @zero_mor FinAb FinAb_Zero T (finab_coker_obj i) -> False.
Proof.
  intro E; pose (u := unique_obj p548_quotient_descent).
  pose proof (unique_property p548_quotient_descent (cmon_map (`1 j) true)) as F.
  assert (K : true = false).
  { etransitivity; [symmetry; exact F |].
    etransitivity; [exact (proper_morphism (cmon_map (`1 u)) _ _ (E true)) |
                    exact (cmon_map_zero (`1 u))]. }
  discriminate.
Qed.

Example p548_inclusion_normal :
  @IsKernel FinAb FinAb_Zero D (finab_coker_obj i) T (finab_coker i) i.
Proof.
  apply (@abelian_monic_normal FinAb FinAb_Abelian T D i).
  constructor; intros B h k E b.
  exact (proper_morphism (cmon_map (Ab_exl ZMod2 ZMod2)) _ _ (E b)).
Defined.
End FiniteConsumers.

Section FreeConsumers.
Let d := free_ab_doubling free_ab_rank_one.

Example p548_epic_test (B : FreeAbGroups)
  (h k : free_ab_rank_one ~{FreeAbGroups}~> B) : h ∘ d ≈ k ∘ d -> h ≈ k :=
  @epic _ _ _ d (free_ab_doubling_epic free_ab_rank_one) B h k.

Example p548_not_kernel (Z : ZeroObject FreeAbGroups) (B : FreeAbGroups)
  (f : free_ab_rank_one ~{FreeAbGroups}~> B) : @IsKernel _ Z _ _ _ f d -> False :=
  free_ab_double_not_equalizer f (@zero_mor _ Z _ _).

(** For any free target, a map out of rank one that kills doubling
    factors uniquely through the free group on the empty basis. *)
Example p548_relative_descent (B : FreeAbGroups)
  (h : free_ab_rank_one ~{FreeAbGroups}~> B)
  (H : h ∘ d ≈ @zero_mor _ FreeAbGroups_Zero _ _) :
  ∃! u : free_ab_rank_zero ~{FreeAbGroups}~> B,
    u ∘ @zero_mor _ FreeAbGroups_Zero free_ab_rank_one free_ab_rank_zero ≈ h :=
  cokernel_desc (free_ab_double_cokernel free_ab_rank_one) h H.
End FreeConsumers.
