Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Construction.Product.
Require Import Category.Construction.Opposite.
Require Import Category.Functor.Bifunctor.
Require Import Category.Functor.Bifunctor.Partial.
Require Import Category.Functor.Opposite.
Require Import Category.Instance.Fun.
Require Import Category.Instance.Fun.Eval.
Require Import Category.Structure.End.Pointwise.
Require Import Category.Structure.End.Preservation.
Require Import Category.Structure.Wedge.
Require Import Category.Structure.End.
Require Import Category.Structure.Coend.
Require Import Category.Structure.End.Functorial.

(** * Ends with parameters (Mac Lane IX.7)

    Categories for the Working Mathematician, 2nd ed., Theorems 2–3
    and Exercise 2 (pp. 228–229). Slice the integrand at each parameter
    and use [end_fmap] on the parameter arrows. The same legs are the
    components of the universal wedge on the transposed integrand.
    [Pointwise] supplies the universality check and the coend dual. *)
Section Params.
Context {P C X : Category} (T : P ∏ (C^op ∏ C) ⟶ X).
Definition fibre (p : P) : C^op ∏ C ⟶ X := Partial_r T p.
Definition fibre_change {p q : P} (f : p ~> q) : fibre p ⟹ fibre q.
Proof.
  refine (Build_Transform' (F := fibre p) (G := fibre q)
    (fun z => bimap[T] f id) _).
  intros x y g; unfold fibre; simpl.
  rewrite <- !bimap_comp.
  apply (@bimap_respects _ _ _ T); [rewrite id_left, id_right|rewrite id_left, id_right]; reflexivity.
Defined.
Definition parameter_transpose_map {z z' : C^op ∏ C} (g : z ~> z') :
  Partial_l T z ⟹ Partial_l T z'.
Proof.
  refine (Build_Transform' (F := Partial_l T z) (G := Partial_l T z')
    (fun p => bimap[T] id g) _).
  intros p q f; change (bimap[T] f id ∘ bimap[T] id g ≈ bimap[T] id g ∘ bimap[T] f id).
  rewrite <- !bimap_comp.
  apply (@bimap_respects _ _ _ T); [rewrite id_left, id_right|rewrite id_left, id_right]; reflexivity.
Defined.

Definition parameter_transpose : C^op ∏ C ⟶ [P, X].
Proof using Type T.
  refine {| fobj := fun z => (Partial_l T z : [P, X]); fmap := @parameter_transpose_map |}.
  - intros z z' f g h p; apply (@bimap_respects _ _ _ T); [reflexivity|exact h].
  - intros z p; reflexivity.
  - intros x y z g f p.
    change (bimap[T] (@id P p) (g ∘ f) ≈ bimap[T] id g ∘ bimap[T] id f).
    rewrite <- bimap_comp, id_left; reflexivity.
Defined.

Context (E : ∀ p : P, End (fibre p)).
Definition end_parameter_functor : P ⟶ X.
Proof using Type E.
  refine {| fobj := fun p => E p;
            fmap := fun p q f => end_fmap (fibre_change f) (E p) (E q) |}.
  - intros p q f g h; apply (end_fmap_respects (E p) (E q)); intro z.
    apply (@bimap_respects _ _ _ T); [exact h|reflexivity].
  - intro p; transitivity (end_fmap nat_id (E p) (E p)); [|apply end_fmap_id].
    apply (end_fmap_respects (E p) (E p)); intro z; reflexivity.
  - intros p q r g f.
    transitivity (end_fmap (nat_compose (fibre_change g) (fibre_change f)) (E p) (E r)).
    + apply (end_fmap_respects (E p) (E r)); intro z.
      change (bimap[T] (g ∘ f) (@id (C^op ∏ C) z) ≈
        bimap[T] g (@id (C^op ∏ C) z) ∘ bimap[T] f (@id (C^op ∏ C) z)).
      rewrite <- bimap_comp, id_left; reflexivity.
    + apply end_fmap_comp.
Defined.
Local Abbreviation U := end_parameter_functor.
Local Abbreviation leg p c := (@wedge_map _ _ _ (@end_wedge _ _ _ (E p)) c).

Lemma end_parameter_leg {p q : P} (f : p ~> q) (c : C) :
  leg q c ∘ fmap[U] f ≈ bimap[T] f (@id (C^op ∏ C) (c,c)) ∘ leg p c.
Proof. exact (end_fmap_leg (fibre_change f) (E p) (E q) c). Qed.

Lemma end_parameter_unique {p q : P} (f : p ~> q) (u : E p ~{X}~> E q) :
  (∀ c : C, leg q c ∘ u ≈ bimap[T] f (@id (C^op ∏ C) (c,c)) ∘ leg p c) →
  u ≈ fmap[U] f.
Proof. exact (end_fmap_unique (fibre_change f) (E p) (E q) u). Qed.

Definition end_parameter_projection (c : C) : U ⟹ parameter_transpose (c,c).
Proof.
  refine (Build_Transform' (F := U) (G := parameter_transpose (c,c)) (fun p => leg p c) _).
  intros p q f; symmetry; exact (end_parameter_leg f c).
Defined.

Definition end_parameter_wedge : Wedge parameter_transpose.
Proof using Type E.
  refine (@Build_Wedge C [P, X] parameter_transpose U end_parameter_projection _).
  intros a b f p; exact (@ump_wedges _ _ _ (@end_wedge _ _ _ (E p)) a b f).
Defined.

Definition end_in_functor_category : End parameter_transpose.
Proof using Type E.
  refine (@Build_End _ _ _ end_parameter_wedge (pointwise_wedge_is_end _ _ _)).
  intros p V; exact (@ump_ends _ _ _ (E p) (@Build_Wedge C X (fibre p)
    (Wedge_to_obj _ V) (fun c => @wedge_map _ _ _ V c) (fun a b f => @ump_wedges _ _ _ V a b f))).
Defined.
End Params.

(** * Coends with parameters (Exercise 2) *)
Section CoendParams.
Context {P C X : Category} (T : P ∏ (C^op ∏ C) ⟶ X).
Context (E : ∀ p : P, Coend (fibre T p)).
Local Abbreviation D := (parameter_transpose T).

Definition coend_parameter_fibre (p : P) : Coend ((Eval p) ◯ D).
Proof using Type E.
  pose (W := @end_wedge (C^op) (X^op) ((fibre T p)^op) (E p)).
  pose (F := ((Eval p) ◯ D)^op).
  refine (@Build_End (C^op) (X^op) F
    (@Build_Wedge (C^op) (X^op) F (Wedge_to_obj _ W)
      (fun c => @wedge_map _ _ _ W c) (fun a b f => @ump_wedges _ _ _ W a b f)) _).
  intro V; exact (@ump_ends _ _ _ (E p)
    (@Build_Wedge (C^op) (X^op) ((fibre T p)^op) (Wedge_to_obj _ V)
      (fun c => @wedge_map _ _ _ V c) (fun a b f => @ump_wedges _ _ _ V a b f))).
Defined.

Definition coend_in_functor_category : Coend D := pointwise_coend D coend_parameter_fibre.
Definition coend_parameter_functor : P ⟶ X := coend_obj coend_in_functor_category.
Definition coend_parameter_injection (c : C) : D (c,c) ⟹ coend_parameter_functor :=
  @coend_inj _ _ _ coend_in_functor_category c.

Lemma coend_parameter_leg {p q : P} (f : p ~> q) (c : C) :
  fmap[coend_parameter_functor] f ∘ @coend_inj _ _ _ (E p) c ≈
  @coend_inj _ _ _ (E q) c ∘ bimap[T] f (@id (C^op ∏ C) (c,c)).
Proof. exact (naturality (coend_parameter_injection c) p q f). Qed.

Lemma coend_parameter_unique {p q : P} (f : p ~> q)
  (u : coend_obj (E p) ~{X}~> coend_obj (E q)) :
  (∀ c : C, u ∘ @coend_inj _ _ _ (E p) c ≈
    @coend_inj _ _ _ (E q) c ∘ bimap[T] f (@id (C^op ∏ C) (c,c))) →
  u ≈ fmap[coend_parameter_functor] f.
Proof.
  intro h; symmetry.
  apply (@end_leg_ext (C^op) (X^op) ((fibre T p)^op) (@end_wedge (C^op) (X^op) ((fibre T p)^op) (E p)) (@ump_ends (C^op) (X^op) ((fibre T p)^op) (E p))).
  intro c; transitivity (@coend_inj _ _ _ (E q) c ∘ bimap[T] f (@id (C^op ∏ C) (c,c))).
  - exact (coend_parameter_leg f c).
  - symmetry; exact (h c).
Qed.
End CoendParams.
