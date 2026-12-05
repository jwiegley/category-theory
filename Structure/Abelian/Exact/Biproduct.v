Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Morphisms.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Additive.
Require Import Category.Structure.Biproduct.
Require Import Category.Structure.Biproduct.Functor.
Require Import Category.Structure.Semiadditive.
Require Import Category.Structure.Equalizer.Fork.
Require Import Category.Structure.Kernel.
Require Import Category.Structure.Abelian.
Require Import Category.Structure.Abelian.Exact.

(** A direct sum of two short exact sequences is short exact on its
    block-diagonal arrows. For the kernel, project a vanishing test to
    each summand, lift there, and pair the lifts. For the epimorphism,
    restrict a cancellation test to each summand. No splitting of either
    sequence is required. *)
Section DirectSum.
Context {C : Category} {A : Abelian C} {x y z x' y' z' : C}.
Context (L : Biproduct x x') (M : Biproduct y y') (R : Biproduct z z').
Context {i : x ~> y} {p : y ~> z} {j : x' ~> y'} {q : y' ~> z'}.
Context (S : ShortExact i p) (T : ShortExact j q).
Local Notation "'I'" := (Biproduct.bimap L M i j).
Local Notation "'P'" := (Biproduct.bimap M R p q).

Lemma short_exact_biproduct : ShortExact I P.
Proof using Type S T.
  pose (K := short_exact_kernel S); pose (J := short_exact_kernel T).
  pose proof (bimap_exl L M i j) as L1; pose proof (bimap_exr L M i j) as L2.
  pose proof (bimap_exl M R p q) as R1; pose proof (bimap_exr M R p q) as R2.
  assert (H : IsKernel P I).
  { constructor.
    - rewrite zero_mor_right. apply (bi_pair_eq R zero_mor zero_mor).
      + now rewrite comp_assoc, R1, <- comp_assoc, L1, comp_assoc, (kernel_comp_zero K), zero_mor_right.
      + now rewrite comp_assoc, R2, <- comp_assoc, L2, comp_assoc, (kernel_comp_zero J), zero_mor_right.
      + apply zero_mor_left.
      + apply zero_mor_left.
    - intros d h E. rewrite zero_mor_right in E.
      assert (E1 : p ∘ (bi_exl M ∘ h) ≈ zero_mor) by now rewrite comp_assoc, <- R1, <- comp_assoc, E, zero_mor_left.
      assert (E2 : q ∘ (bi_exr M ∘ h) ≈ zero_mor) by now rewrite comp_assoc, <- R2, <- comp_assoc, E, zero_mor_left.
      destruct (kernel_desc K _ E1) as [u U Uuniq].
      destruct (kernel_desc J _ E2) as [v V Vuniq].
      exists (bi_pair L u v).
      + rewrite bimap_bi_pair, U, V. apply bi_pair_unique; reflexivity.
      + intros w W. apply bi_pair_unique.
        * symmetry; apply Uuniq. now rewrite comp_assoc, <- L1, <- comp_assoc, W.
        * symmetry; apply Vuniq. now rewrite comp_assoc, <- L2, <- comp_assoc, W. }
  assert (E : Epic P).
  { constructor; intros d u v W.
    apply (bi_copair_eq R (v ∘ bi_inl R) (v ∘ bi_inr R)); try reflexivity.
    - apply (@epic C _ _ p (cokernel_epic (short_exact_cokernel S))).
      now rewrite <- !comp_assoc, <- (bimap_inl M R p q), !comp_assoc, W.
    - apply (@epic C _ _ q (cokernel_epic (short_exact_cokernel T))).
      now rewrite <- !comp_assoc, <- (bimap_inr M R p q), !comp_assoc, W. }
  destruct (snd (short_left_exact_iff_kernel I P) H) as [Hl Hm].
  exact (Hl, (Hm, snd (exact_at_zero_right P) E)).
Qed.
End DirectSum.
