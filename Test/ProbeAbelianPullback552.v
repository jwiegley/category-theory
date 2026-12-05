Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Morphisms.
Require Import Category.Theory.Morphisms.Stability.
Require Import Category.Construction.Opposite.
Require Import Category.Structure.Additive.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Kernel.
Require Import Category.Structure.Kernel.Universal.
Require Import Category.Structure.Pullback.
Require Import Category.Structure.Pushout.
Require Import Category.Structure.Abelian.
Require Import Category.Structure.Abelian.Exact.
Require Import Category.Structure.Abelian.Pullback.
Require Import Category.Instance.Sets.
Require Import Category.Instance.CMon.
Require Import Category.Instance.Ab.
Require Import Category.Instance.Ab.Character.Finite.
Require Import Category.Instance.Ab.Coproduct.
Require Import Category.Instance.Ab.Finite.Abelian.

Section Transport.
Context {C : Category} {A : Abelian C} {a b c : C} (k : a ~> b) (e : b ~> c)
  (H : ShortExact k e).
Local Abbreviation zeros := (ZeroMorphisms_of_ZeroObject (@additive_zero C abelian_additive)).

Section Pull.
Context {y : C} (g : y ~> c).
Local Abbreviation P := (abelian_pullback e g).
Local Abbreviation S := (pullback_is_pullback e g P).
Local Abbreviation k' := (pullback_kernel_lift (ZM := zeros) S (short_exact_kernel H)).

(** A cycle in the new middle object lifts uniquely to the old left
    endpoint. Its image in the old middle object is the prescribed one. *)
Example p552_cycle_lift {t : C} (h : t ~> Pull e g P) (Z : pullback_snd e g P ∘ h ≈ zero_mor) :
  ∃! u : t ~> a, k' ∘ u ≈ h ∧ k ∘ u ≈ pullback_fst e g P ∘ h.
Proof.
  pose (V := kernel_desc (short_exact_kernel (abelian_pullback_SES S H)) h Z).
  refine {| unique_obj := unique_obj V |}.
  - split; [exact (unique_property V) |].
    rewrite <- (fst (pullback_kernel_legs (ZM := zeros) S (short_exact_kernel H))), <- comp_assoc.
    now rewrite (unique_property V).
  - intros v [F _]. exact (uniqueness V v F).
Qed.
End Pull.

Section Push.
Context {y : C} (g : a ~> y).
Local Abbreviation P := (abelian_pushout k g).
Local Abbreviation S := (@pullback_is_pullback (C^op) b y a k g P).
Local Abbreviation e' := (pushout_cokernel_desc S (short_exact_cokernel H)).

Example p552_quotient_descent {t : C} (h : pushout_apex P ~> t) (Z : h ∘ pushout_in2 P ≈ zero_mor) :
  ∃! u : c ~> t, u ∘ e' ≈ h ∧ u ∘ e ≈ h ∘ pushout_in1 P.
Proof.
  pose (V := cokernel_desc (short_exact_cokernel (abelian_pushout_SES S H)) h Z).
  refine {| unique_obj := unique_obj V |}.
  - split; [exact (unique_property V) |].
    rewrite <- (fst (pushout_cokernel_legs S (short_exact_cokernel H))), comp_assoc.
    now rewrite (unique_property V).
  - intros v [F _]. exact (uniqueness V v F).
Qed.
End Push.
End Transport.

(** Pull the quotient of (Z/2)² by the first summand back along the zero
    map from Z/2. Both the lifted inclusion and the new projection are
    nonzero, even though the base map is zero. *)
Section Finite.
Let T : FinAb := (ZMod2; ZMod2Finite).
Let D := finab_product T T.
Let i : T ~{FinAb}~> D := @finab_arrow T D (Ab_inl ZMod2 ZMod2).
Let q := finab_coker i.
Let I : @IsKernel FinAb FinAb_Zero _ _ _ q i.
Proof.
  apply (finab_monic_normal i). constructor; intros B h h' E b.
  exact (proper_morphism (cmon_map (Ab_exl ZMod2 ZMod2)) _ _ (E b)).
Defined.
Local Abbreviation g := (@zero_mor FinAb FinAb_Zero T (finab_coker_obj i)).
Local Abbreviation P := (abelian_pullback (A := FinAb_Abelian) q g).
Local Abbreviation S := (pullback_is_pullback q g P).
Local Abbreviation zeros := (ZeroMorphisms_of_ZeroObject FinAb_Zero).

Example p552_lift_nonzero : pullback_kernel_lift (ZM := zeros) S I ≈ @zero_mor FinAb FinAb_Zero _ _ -> False.
Proof.
  intro E. pose proof (fst (pullback_kernel_legs (ZM := zeros) S I)) as F.
  assert (Z : i ≈ @zero_mor FinAb FinAb_Zero T D).
  { rewrite <- F, E. apply zero_mor_left. }
  discriminate (fst (Z true)).
Qed.

Example p552_projection_nonzero : pullback_snd q g P ≈ @zero_mor FinAb FinAb_Zero _ _ -> False.
Proof.
  intro Z. pose proof (abelian_pullback_epi (A := FinAb_Abelian) S
    (cokernel_epic (finab_coker_is i))) as E.
  assert (H : @id FinAb T ≈ @zero_mor FinAb FinAb_Zero T T).
  { apply (@epic _ _ _ _ E). now rewrite id_left, zero_mor_right. }
  discriminate (H true).
Qed.
End Finite.
