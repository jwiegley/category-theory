Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Morphisms.Stability.
Require Import Category.Theory.Equivalence.Pullback.
Require Import Category.Construction.Opposite.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Equalizer.Fork.
Require Import Category.Structure.Kernel.
Require Import Category.Structure.Kernel.Universal.
Require Import Category.Structure.Pullback.
Require Import Category.Structure.Pushout.
Require Import Category.Structure.Pullback.Reduction.
Require Import Category.Structure.Limit.Finite.
Require Import Category.Structure.Additive.
Require Import Category.Structure.Abelian.
Require Import Category.Structure.Additive.
Require Import Category.Structure.Abelian.Exact.
Require Import Category.Structure.Additive.
Require Import Category.Structure.Abelian.Limits.
Require Export Category.Structure.Abelian.Pullback.Stability.

(** * Base change of short exact sequences (Mac Lane, CWM, §VIII.4, Prop. 2)

    Pulling back [k, e] along an arrow into its right end changes the
    middle object but not the kernel object: the new inclusion is the
    unique arrow over [(k, 0)]. Pushing out along an arrow from the left
    end dually preserves the cokernel object. These constructions act on
    sequences themselves; passage to extension classes and the bifunctor
    [Ext(c,a)] is deferred, as in Mac Lane's following remark. *)

Section KernelLift.
Context {C : Category} {ZM : ZeroMorphisms C}.
Context {x y z p a : C} {e : x ~> z} {g : y ~> z} {l : p ~> x} {r : p ~> y}
  (S : IsPullback e g p l r) {k : a ~> x} (K : IsKernelOf e k).

Local Definition kernel_cone : e ∘ k ≈ g ∘ zmor :=
  transitivity (fork_kill e (fork_eq K)) (symmetry (zmor_absorb_l g)).

Definition pullback_kernel_lift : a ~> p :=
  unique_obj (is_pullback_ump S a k zmor kernel_cone).

Lemma pullback_kernel_legs : l ∘ pullback_kernel_lift ≈ k ∧ r ∘ pullback_kernel_lift ≈ zmor.
Proof. exact (unique_property (is_pullback_ump S a k zmor kernel_cone)). Qed.

Definition pullback_kernel_is : IsKernelOf r pullback_kernel_lift.
Proof using Type K S.
  destruct pullback_kernel_legs as [L R].
  constructor; [exact (kill_fork r R) |]. intros t h H. pose proof (fork_kill r H) as Rh.
  assert (Z : e ∘ (l ∘ h) ≈ zmor).
  { rewrite comp_assoc, (is_pullback_commutes S), <- comp_assoc, Rh. apply zmor_absorb_l. }
  pose proof (eq_desc K (l ∘ h) (kill_fork e Z)) as V.
  refine {| unique_obj := unique_obj V |}.
  - apply (is_pullback_jointly_monic S).
    + rewrite comp_assoc, L. exact (unique_property V).
    + rewrite comp_assoc, R, Rh. apply zmor_absorb_r.
  - intros v Hv. apply (uniqueness V). now rewrite <- L, <- comp_assoc, Hv.
Defined.
End KernelLift.

Section CokernelDescent.
Context {C : Category} {Z : @ZeroObject C}.
(* Opposing the existing zero maps preserves them on the nose. No choice
   of a new zero object, nor any additive structure, is needed here. *)
Local Abbreviation dual_zeros := (ZeroMorphisms_op (ZeroMorphisms_of_ZeroObject Z)).
Context {x y z p c : C} {m : z ~> x} {g : z ~> y} {l : x ~> p} {r : y ~> p}
  (S : @IsPullback (C^op) x y z m g p l r) {q : x ~> c} (Q : IsCokernel m q).

Local Abbreviation Qop := (IsEqualizer_op_of_IsCoequalizer Q).

Definition pushout_cokernel_desc : p ~> c :=
  pullback_kernel_lift (ZM := dual_zeros) S Qop.

Lemma pushout_cokernel_legs :
  pushout_cokernel_desc ∘ l ≈ q ∧ pushout_cokernel_desc ∘ r ≈ zero_mor.
Proof. exact (pullback_kernel_legs (ZM := dual_zeros) S Qop). Qed.

Definition pushout_cokernel_is : IsCokernel r pushout_cokernel_desc :=
  IsCoequalizer_of_IsEqualizer_op (pullback_kernel_is (ZM := dual_zeros) S Qop).
End CokernelDescent.

Section ShortSequences.
Context {C : Category} {A : Abelian C}.

(* Proposition 2 applies to any pullback square. These two choices,
   from finite limits and colimits, give a square for every base map. *)
Definition abelian_pullback {x y z : C} (e : x ~> z) (g : y ~> z) : Pullback e g :=
  @pullback C (FinitelyComplete_HasPullbacks (abelian_finitely_complete A)) _ _ _ e g.
Definition abelian_pushout {x y z : C} (m : z ~> x) (g : z ~> y) : IsPushout m g :=
  @pushout C (FinitelyCocomplete_HasPushouts (abelian_finitely_cocomplete A)) _ _ _ m g.

Theorem abelian_pullback_SES {a b c y p : C} {k : a ~> b} {e : b ~> c} {g : y ~> c}
  {l : p ~> b} {r : p ~> y} (S : IsPullback e g p l r) (H : ShortExact k e) :
  ShortExact (pullback_kernel_lift S (short_exact_kernel H)) r.
Proof using Type A.
  pose proof (pullback_kernel_is S (short_exact_kernel H)) as K.
  pose proof (abelian_pullback_epi S (cokernel_epic (short_exact_cokernel H))) as E.
  apply (snd (short_exact_char _ _)).
  exact (kernel_monic K, (E, (K, cokernel_of_any_kernel (abelian_epic_is_cokernel r E) K))).
Qed.

Theorem abelian_pushout_SES {a b c y p : C} {k : a ~> b} {e : b ~> c} {g : a ~> y}
  {l : b ~> p} {r : y ~> p} (S : @IsPullback (C^op) b y a k g p l r) (H : ShortExact k e) :
  ShortExact r (pushout_cokernel_desc S (short_exact_cokernel H)).
Proof using Type A.
  pose proof (pushout_cokernel_is S (short_exact_cokernel H)) as Q.
  pose proof (abelian_pushout_monic S (kernel_monic (short_exact_kernel H))) as M.
  apply (snd (short_exact_char _ _)).
  exact (M, (cokernel_epic Q, (kernel_of_any_cokernel (abelian_monic_is_kernel r M) Q, Q))).
Qed.
End ShortSequences.
