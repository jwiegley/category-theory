Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Morphisms.Stability.
Require Import Category.Construction.Opposite.
Require Import Category.Functor.Opposite.
Require Import Category.Functor.Structure.Terminal.
Require Import Category.Functor.Structure.Cartesian.
Require Import Category.Functor.Structure.Additive.
Require Import Category.Functor.Structure.Exact.FiniteDiagrams.
Require Import Category.Instance.Discrete.
Require Import Category.Structure.Terminal.
Require Import Category.Structure.Initial.
Require Import Category.Structure.Cartesian.
Require Import Category.Structure.Cocartesian.
Require Import Category.Structure.Span.
Require Import Category.Structure.Cone.
Require Import Category.Structure.Limit.
Require Import Category.Structure.Limit.Comparison.
Require Import Category.Structure.Limit.FromProducts.
Require Import Category.Structure.Limit.Finite.
Require Import Category.Structure.Limit.Preservation.
Require Import Category.Structure.Equalizer.Fork.
Require Import Category.Structure.Coequalizer.
Require Import Category.Structure.Pullback.Limit.
Require Import Category.Structure.Pullback.Reduction.
From Stdlib Require Import Vectors.Vector Vectors.Fin.

(** * From finite-limit generators to arbitrary finite diagrams

    Riehl, Category Theory in Context, §4.6. The generator record is the
    one used by left-exact reflectors. The equivalence below tests the
    mapped legs of any limiting cone, rather than just its apex. *)

Section Products.
Context {C : Category} {P : @Cartesian C}.

Definition chosen_product_legs (x y : C) :
  BinaryProductLegs (@exl C P x y) (@exr C P x y).
Proof.
  intros z f g. exists (f △ g).
  - split; [apply exl_fork | apply exr_fork].
  - intros h H; symmetry; exact (snd (ump_products f g h) H).
Defined.

(* The graph arrows <1,f> and <1,g> turn an arbitrary equalizer leg
   into BOTH projections of a pullback. *)
Local Definition graph_square {x y k : C} (f g : x ~> y) (e : k ~> x)
  (E : IsEqualizer f g k e) : IsPullback (id △ f) (id △ g) k e e.
Proof.
  constructor.
  - rewrite <- !fork_comp, !id_left, (fork_eq E); reflexivity.
  - intros z a b H.
    assert (L : a ≈ b).
    { assert (V : exl ∘ ((id △ f) ∘ a) ≈ exl ∘ ((id △ g) ∘ b)) by now rewrite H.
      now rewrite !comp_assoc, !exl_fork, !id_left in V. }
    assert (R : f ∘ a ≈ g ∘ a).
    { assert (V : exr ∘ ((id △ f) ∘ a) ≈ exr ∘ ((id △ g) ∘ b)) by now rewrite H.
      rewrite !comp_assoc, !exr_fork in V. now rewrite <- L in V. }
    destruct (eq_desc E a R) as [u Hu Huniq]. exists u.
    + split; [exact Hu | now rewrite Hu].
    + intros v [Hv _]; exact (Huniq v Hv).
Defined.
End Products.

Local Lemma binary_leg_ext {C : Category} {x y b : C}
  {p : b ~> x} {q : b ~> y} (P : BinaryProductLegs p q) {z : C} (u v : z ~> b) :
  p ∘ u ≈ p ∘ v → q ∘ u ≈ q ∘ v → u ≈ v.
Proof.
  intros H K. pose (U := P z (p ∘ v) (q ∘ v)).
  transitivity (unique_obj U).
  - symmetry; exact (uniqueness U u (H, K)).
  - exact (uniqueness U v (reflexivity _, reflexivity _)).
Qed.

Section Generators.
Context {C D : Category} (F : C ⟶ D)
  {TC : @Terminal C} {TD : @Terminal D} {PC : @Cartesian C} {PD : @Cartesian D}.
Context (L : @PreservesFiniteLimits C D F TC TD PC PD).

Definition pfl_terminal_object : IsTerminalObj (F (@terminal_obj C TC)) :=
  IsTerminalObj_from_Terminal
    (Terminal_iso TD _ (@fobj_one_iso C D F TC TD (pfl_terminal L))).

Definition pfl_pullback_square {x y z k : C} (f : x ~> z) (g : y ~> z)
  {p : k ~> x} {q : k ~> y} (U : IsPullback f g k p q) :
  IsPullback (fmap[F] f) (fmap[F] g) (F k) (fmap[F] p) (fmap[F] q).
Proof using Type L.
  pose (K := Opposite_Functor (@ASpan (C^op) z x y f g)).
  pose (N := Pullback_from_Universal f g (is_pullback_pullback U)).
  pose (M := limitcone_limit _ (pfl_cospan L K _ (limit_limitcone N))).
  exact (pullback_is_pullback _ _ (Pullback_to_Universal (F ◯ K) M)).
Defined.

(** A binary product is a pullback over the terminal object. This gives
    preservation for *any* pair of product projections, not just the
    chosen pair in the cartesian structure. *)
Definition pfl_binary_products : PreservesBinaryProducts F.
Proof using Type L.
  intros x y b p q U z a d.
  assert (V : IsPullback (@one C TC x) (@one C TC y) b p q).
  { constructor; [apply one_unique | intros k h j _; exact (U k h j)]. }
  exact (is_pullback_ump (pfl_pullback_square _ _ V) z a d
    (is_terminal_unique pfl_terminal_object _ _)).
Defined.

Definition pfl_equalizers : PreservesEqualizers F.
Proof using Type L.
  intros x y f g k e E.
  pose (P := pfl_pullback_square _ _ (graph_square f g e E)).
  constructor.
  - rewrite <- !fmap_comp; apply fmap_respects; exact (fork_eq E).
  - intros z h H.
    assert (V : fmap[F] (id △ f) ∘ h ≈ fmap[F] (id △ g) ∘ h).
    { apply (binary_leg_ext (pfl_binary_products x y _ _ _ (chosen_product_legs x y))).
      - rewrite !comp_assoc, <- !fmap_comp, !exl_fork; reflexivity.
      - now rewrite !comp_assoc, <- !fmap_comp, !exr_fork. }
    destruct (is_pullback_ump P z h h V) as [u [Hu _] Huniq].
    exists u; [exact Hu | intros v Hv; exact (Huniq v (Hv, Hv))].
Defined.

Definition pfl_finite_diagram (E : HasEqualizers C) {J : Category} (HJ : FiniteCategory J)
  (K : J ⟶ C) : PreservesLimitCone K F :=
  finite_diagram_preservation E F pfl_terminal_object
    (fun x y => pfl_binary_products x y _ _ _ (chosen_product_legs x y))
    pfl_equalizers HJ K.
End Generators.

(** The binary discrete shape has just its two identity arrows. *)
Definition BinaryShape_FiniteCategory@{o h u +} :
  FiniteCategory@{o h u} (DiscreteCat@{o h h} bool).
Proof.
  pose (J := DiscreteCat@{o h h} bool).
  unshelve refine {| fc_size := 2; fc_arr := Vector.nth (Vector.of_list
     (@mk_arrow J true true eq_refl :: @mk_arrow J false false eq_refl :: Datatypes.nil)%list) |}.
  intros x y f; change (x = y) in f; destruct f; destruct x.
  - exists Fin.F1. unshelve econstructor; [exact eq_refl | exact eq_refl | reflexivity].
  - exists (Fin.FS Fin.F1). unshelve econstructor; [exact eq_refl | exact eq_refl | reflexivity].
Defined.

Section FiniteCharacterization.
Context {C D : Category} (F : C ⟶ D) {TC : @Terminal C} {TD : @Terminal D}
  {PC : @Cartesian C} {PD : @Cartesian D}.

Definition finite_diagrams_to_generators
  (H : ∀ (J : Category), FiniteCategory J → ∀ K : J ⟶ C, PreservesLimitCone K F) :
  @PreservesFiniteLimits C D F TC TD PC PD :=
  {| pfl_terminal := snd (terminal_functor_iff_preserves_terminal F)
       (H _ EmptyShape_FiniteCategory _);
     pfl_cartesian := snd (cartesian_functor_iff_preserves_binary_products F)
       (fun x y => H _ BinaryShape_FiniteCategory _);
     pfl_cospan := H _ Cospan_FiniteCategory |}.

Definition preserves_finite_limits_iff_diagrams (E : HasEqualizers C) :
  @PreservesFiniteLimits C D F TC TD PC PD ↔
  (∀ (J : Category), FiniteCategory J → ∀ K : J ⟶ C, PreservesLimitCone K F) :=
  (fun L J HJ K => pfl_finite_diagram F L E HJ K, finite_diagrams_to_generators).
End FiniteCharacterization.
