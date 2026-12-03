Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Morphisms.
Require Import Category.Theory.Isomorphism.
Require Import Category.Structure.Cone.
Require Import Category.Structure.Limit.
Require Import Category.Structure.Limit.Finite.
Require Import Category.Structure.Initial.
Require Import Category.Structure.Terminal.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Pullback.
Require Import Category.Structure.Pushout.
Require Import Category.Structure.Kernel.
Require Import Category.Structure.Additive.
Require Import Category.Structure.Abelian.
Require Import Category.Structure.Abelian.Limits.

(** The limit needs kernels but not cokernels; the colimit needs
    cokernels but not kernels. Read both mediators in the ambient
    category, retaining uniqueness and all leg equations. *)
Section OneSided.
Context {C : Category} (A : @Additive C)
        {J : Category} (HJ : FiniteCategory J) (F : J ⟶ C).

Example p542_limit_ump (K : @HasKernels C (@additive_zero C A)) (N : Cone F) :
  let L := @limit_cone _ _ _ (additive_finitely_complete A K J HJ F) in
  ∃! u : vertex_obj[N] ~{C}~> vertex_obj[L], ∀ j : J,
    @vertex_map _ _ _ _ (@coneFrom _ _ _ L) j ∘ u
      ≈ @vertex_map _ _ _ _ (@coneFrom _ _ _ N) j.
Proof. intro L; exact (@ump_limits _ _ _ (additive_finitely_complete A K J HJ F) N). Qed.

Example p542_colimit_ump (K : @HasCokernels C (@additive_zero C A)) (N : Cocone F) :
  let L := @limit_cone _ _ _ (additive_finitely_cocomplete A K J HJ F) in
  ∃! u : vertex_obj[L] ~{C}~> vertex_obj[N], ∀ j : J,
    u ∘[C] @vertex_map _ _ _ _ (@coneFrom _ _ _ L) j
      ≈ @vertex_map _ _ _ _ (@coneFrom _ _ _ N) j.
Proof. intro L; exact (@ump_limits _ _ _ (additive_finitely_cocomplete A K J HJ F) N). Qed.
End OneSided.

Section AbelianShapes.
Context {C : Category} (A : Abelian C).
Let Z := @additive_zero C (@abelian_additive C A).

(** The two empty shapes recover the corresponding zero-object choices
    up to isomorphism, not by equality of records. *)
Example p542_empty_limit :
  @terminal_obj C (FinitelyComplete_Terminal (abelian_finitely_complete A))
    ≅ @terminal_obj C (@zero_terminal C Z) :=
  terminal_unique _ _.

Example p542_empty_colimit :
  @initial_obj C (FinitelyCocomplete_Initial (abelian_finitely_cocomplete A))
    ≅ @initial_obj C (@zero_initial C Z) :=
  initial_unique _ _.

(** A cospan and a span exercise nonidentity arrows in the finite
    indexing category. Both chosen squares allow unique descent. *)
Example p542_pullback_lift {x y z q : C} (f : x ~> z) (g : y ~> z)
  (a : q ~> x) (b : q ~> y) (H : f ∘ a ≈ g ∘ b) :
  let P := @pullback C (FinitelyComplete_HasPullbacks (abelian_finitely_complete A))
              x y z f g in
  ∃! u : q ~> @Pull C x y z f g P,
    @pullback_fst C x y z f g P ∘ u ≈ a ∧ @pullback_snd C x y z f g P ∘ u ≈ b.
Proof. intro P; exact (@ump_pullbacks C x y z f g P q a b H). Qed.

Example p542_pushout_desc {x y z q : C} (f : x ~> y) (g : x ~> z)
  (a : y ~> q) (b : z ~> q) (H : a ∘ f ≈ b ∘ g) :
  let P := @pushout C (FinitelyCocomplete_HasPushouts (abelian_finitely_cocomplete A))
              x y z f g in
  ∃! u : pushout_apex P ~> q,
    u ∘ pushout_in1 P ≈ a ∧ u ∘ pushout_in2 P ≈ b.
Proof. intro P; exact (pushout_ump P q a b H). Qed.

Example p542_balanced_inverse {x y : C} (f : x ~> y) (m : Monic f) (e : Epic f) :
  let I := @abelian_balanced C A x y f m e in
  let g := @two_sided_inverse C x y f I in
  g ∘ f ≈ id[x] ∧ f ∘ g ≈ id[y].
Proof.
  intros I g; split.
  - exact (@is_left_inverse C x y f I).
  - exact (@is_right_inverse C x y f I).
Qed.

(** For a supplied isomorphism the inverse obtained from balancedness
    agrees with the given reverse arrow, without assuming that agreement. *)
Example p542_existing_inverse {x y : C} (i : x ≅ y) :
  let I := @abelian_balanced C A x y (to i) (iso_to_monic i) (iso_to_epic i) in
  @two_sided_inverse C x y (to i) I ≈ from i.
Proof.
  intro I; apply (comp_inverse_unique (to i)).
  - exact (@is_right_inverse C x y (to i) I).
  - exact (iso_from_to i).
Qed.
End AbelianShapes.
