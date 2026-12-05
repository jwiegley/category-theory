Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Morphisms.
Require Import Category.Theory.Morphisms.Duality.
Require Import Category.Theory.Morphisms.Stability.
Require Import Category.Construction.Opposite.
Require Import Category.Structure.Cartesian.
Require Import Category.Structure.Preadditive.
Require Import Category.Structure.AbCategory.
Require Import Category.Structure.Additive.
Require Import Category.Structure.Biproduct.Cartesian.
Require Import Category.Structure.Equalizer.Fork.
Require Import Category.Structure.Equalizer.Difference.
Require Import Category.Structure.Coequalizer.
Require Import Category.Structure.Regular.
Require Import Category.Structure.Kernel.
Require Import Category.Structure.Abelian.
Require Import Category.Structure.Pullback.Reduction.
Require Import Category.Adjunction.Additive.

(** * Stability in Proposition VIII.4.2

    The difference [d = e π₁ − g π₂] is epic: on the first axis it
    restricts to [e]. A map that kills the new projection must vanish:
    its composite with [π₂] descends across [d], and that descent kills
    [e]. Regularity is needed only to present [d] as a coequalizer, not
    as a pullback-stability assumption. The same proof in the opposite
    category applies to pushouts of monomorphisms. *)

Section Difference.
Context {C : Category} {A : AbEnriched C}.

Context {P : @Cartesian C}.
Context (regular : ∀ (x y : C) (d : x ~> y), Epic d → RegularEpi d).
Context {x y z p : C} {e : x ~> z} {g : y ~> z} {l : p ~> x} {r : p ~> y}
  (S : IsPullback e g p l r) (E : Epic e).

Local Lemma pullback_snd_zero_test {t : C} (h : y ~> t) (Z : h ∘ r ≈ pzero) : h ≈ pzero.
Proof using Type P regular E S.
  pose (d := ab_difference (e ∘ exl) (g ∘ exr)).
  pose (i := (@id C x △ (@pzero C _ x y))).
  assert (row : d ∘ i ≈ e).
  { unfold d, i. rewrite ab_difference_precompose, <- !comp_assoc, exl_fork, exr_fork,
        id_right, compose_pzero_right. unfold ab_difference. now rewrite abneg_pzero, padd_zero_right. }
  assert (D : Epic d).
  { apply (@epic_cancel C _ _ _ d i). constructor; intros w u v H.
    apply (@epic C _ _ e E). now rewrite <- row. }
  destruct (regular _ _ d D) as [w a b Q].
  pose (j := ab_difference a b).
  assert (equalizes : (e ∘ exl) ∘ j ≈ (g ∘ exr) ∘ j).
  { apply (fst (ab_difference_zero_iff _ _)).
    rewrite <- ab_difference_precompose. change (d ∘ ab_difference a b ≈ pzero).
    rewrite ab_difference_postcompose. exact (snd (ab_difference_zero_iff _ _) (cofork Q)). }
  pose proof (eq_desc (equalizer_of_pullback S) j equalizes) as lift.
  assert (kills : (h ∘ exr) ∘ j ≈ pzero).
  { rewrite <- (unique_property lift), <- !comp_assoc, exr_fork_comp, comp_assoc, Z.
    apply compose_pzero_left. }
  assert (coeq : (h ∘ exr) ∘ a ≈ (h ∘ exr) ∘ b).
  { apply (fst (ab_difference_zero_iff _ _)). now rewrite <- ab_difference_postcompose. }
  pose proof (coeq_desc Q (h ∘ exr) coeq) as U.
  assert (vanishes : unique_obj U ≈ pzero).
  { apply (@epic C _ _ e E). rewrite compose_pzero_left, <- row, comp_assoc, (unique_property U).
    unfold i. rewrite <- comp_assoc, exr_fork. apply compose_pzero_right. }
  transitivity ((h ∘ exr) ∘ ((@pzero C _ y x) △ @id C y)).
  - now rewrite <- comp_assoc, exr_fork, id_right.
  - rewrite <- (unique_property U), vanishes, !compose_pzero_left. reflexivity.
Qed.

Lemma pullback_epi_of_epics_regular : Epic r.
Proof using Type A P regular E S.
  constructor; intros t a b H. apply (fst (ab_difference_zero_iff _ _)).
  apply pullback_snd_zero_test. rewrite ab_difference_precompose. now apply (snd (ab_difference_zero_iff _ _)).
Qed.
End Difference.

Section AbelianStability.
Context {C : Category} {A : Abelian C}.

Theorem abelian_pullback_epi {x y z p : C} {e : x ~> z} {g : y ~> z}
  {l : p ~> x} {r : p ~> y} (S : IsPullback e g p l r) (E : Epic e) : Epic r.
Proof using Type A.
  exact (@pullback_epi_of_epics_regular C (Additive_AbEnriched abelian_additive)
    (@biproduct_Cartesian C _ _) (fun _ _ f F => cokernel_regular_epi (abelian_epic_is_cokernel f F))
    x y z p e g l r S E).
Qed.

Theorem abelian_pushout_monic {x y z p : C} {m : z ~> x} {g : z ~> y}
  {l : x ~> p} {r : y ~> p} (S : @IsPullback (C^op) x y z m g p l r) (M : Monic m) : Monic r.
Proof using Type A.
  apply (Monic_of_op_Epic r).
  refine (@pullback_epi_of_epics_regular (C^op) (AbEnriched_op (Additive_AbEnriched abelian_additive))
    (@biproduct_Cocartesian C _ _) _ x y z p m g l r S (op_Epic_of_Monic m M)).
  intros a b f F. refine {| regepi_is_coeq := @IsCoequalizer_of_IsEqualizer_op (C^op) _ _ _ _ _ _ _ |}.
  exact (abelian_monic_is_kernel (f : b ~{C}~> a) (@Monic_of_op_Epic C b a f F)).
Qed.
End AbelianStability.
