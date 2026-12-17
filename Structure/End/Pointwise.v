Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Construction.Product.
Require Import Category.Construction.Opposite.
Require Import Category.Instance.Fun.
Require Import Category.Instance.Fun.Eval.
Require Import Category.Instance.Fun.Colimit.
Require Import Category.Functor.Opposite.
Require Import Category.Natural.Transformation.Opposite.
Require Import Category.Structure.Wedge.
Require Import Category.Structure.End.
Require Import Category.Structure.End.Functorial.
Require Import Category.Structure.End.Preservation.

(** * Pointwise ends and coends in a functor category

    Universality can be checked at each parameter: the pointwise
    mediators are natural because their composites with the end legs
    agree. To assemble the pointwise end, use the functoriality of ends
    on the natural transformations between evaluations. *)
Section PointwiseEnds.
Context {P C X : Category} (D : C^op ∏ C ⟶ [P, X]).
Definition eval_wedge (W : Wedge D) (p : P) : Wedge ((@Eval P X p) ◯ D) := FWedge D (Eval p) W.
Definition eval_change {p q : P} (f : p ~> q) : ((@Eval P X p) ◯ D) ⟹ ((Eval q) ◯ D) := Eval_nat f ⊲ D.

Definition pointwise_wedge_is_end (W : Wedge D) (H : ∀ p : P, IsEnd (eval_wedge W p)) : IsEnd W.
Proof.
  intro V; pose (m := fun p => H p (eval_wedge V p)).
  assert (nat : ∀ (p q : P) (f : p ~> q),
    fmap[Wedge_to_obj _ W] f ∘ unique_obj (m p) ≈ unique_obj (m q) ∘ fmap[Wedge_to_obj _ V] f).
  { intros p q f; apply (end_leg_ext (eval_wedge W q) (H q)); intro c.
    change (transform[@wedge_map _ _ _ W c] q ∘ (fmap[Wedge_to_obj _ W] f ∘ unique_obj (m p)) ≈
            transform[@wedge_map _ _ _ W c] q ∘ (unique_obj (m q) ∘ fmap[Wedge_to_obj _ V] f)).
    rewrite !comp_assoc, (naturality_sym (@wedge_map _ _ _ W c) p q f).
    rewrite <- (comp_assoc (fmap[D (c,c)] f)).
    pose proof (unique_property (m p) c) as hp.
    pose proof (unique_property (m q) c) as hq.
    change (transform[@wedge_map _ _ _ W c] p ∘ unique_obj (m p) ≈ transform[@wedge_map _ _ _ V c] p) in hp.
    change (transform[@wedge_map _ _ _ W c] q ∘ unique_obj (m q) ≈ transform[@wedge_map _ _ _ V c] q) in hq.
    rewrite hp, hq; exact (naturality (@wedge_map _ _ _ V c) p q f). }
  refine (Build_Unique _ _ _ (Build_Transform' (F:=Wedge_to_obj _ V) (G:=Wedge_to_obj _ W)
    (fun p => unique_obj (m p)) nat) _ _).
  - intros c p; exact (unique_property (m p) c).
  - intros u h p; exact (uniqueness (m p) (transform[u] p) (fun c => h c p)).
Defined.

Context (E : ∀ p : P, End ((@Eval P X p) ◯ D)).
Definition pointwise_end_functor : P ⟶ X.
Proof using Type E.
  refine {| fobj := fun p => (E p : X);
    fmap := fun p q f => end_fmap (eval_change f) (E p) (E q) |}.
  - intros p q f g h; apply (end_fmap_respects (E p) (E q)); intro c.
    exact (@fmap_respects _ _ (D c) _ _ f g h).
  - intro p; transitivity (end_fmap nat_id (E p) (E p)); [|apply end_fmap_id].
    apply (end_fmap_respects (E p) (E p)); intro c.
    change (fmap[D c] id ≈ transform[fmap[D] id] p).
    symmetry; exact (@fmap_id _ _ D c p).
  - intros p q r g f; transitivity (end_fmap (nat_compose (eval_change g) (eval_change f)) (E p) (E r)).
    + apply (end_fmap_respects (E p) (E r)); intro c; exact (@fmap_comp _ _ (D c) _ _ _ g f).
    + exact (end_fmap_comp (E p) (E q) (E r) (eval_change f) (eval_change g)).
Defined.

Definition pointwise_end_projection (c : C) : pointwise_end_functor ⟹ D (c,c).
Proof.
  refine (Build_Transform' (F:=pointwise_end_functor) (G:=D (c,c))
    (fun p => @wedge_map _ _ _ (@end_wedge _ _ _ (E p)) c) _).
  intros p q f; symmetry; exact (end_fmap_leg (eval_change f) (E p) (E q) c).
Defined.

Definition pointwise_end_wedge : Wedge D.
Proof using Type E.
  refine (@Build_Wedge C [P, X] D pointwise_end_functor pointwise_end_projection _).
  intros a b f p; exact (@ump_wedges _ _ _ (@end_wedge _ _ _ (E p)) a b f).
Defined.

Definition pointwise_end : End D.
Proof using Type E.
  refine (@Build_End _ _ _ pointwise_end_wedge (pointwise_wedge_is_end pointwise_end_wedge _)).
  intros p V; exact (@ump_ends _ _ _ (E p) V).
Defined.
End PointwiseEnds.

(** The dual uses [pointwise_op_diagram], not a conversion between
    the opposite of a functor category and the functor category of
    opposites. Rebuilding a wedge keeps its data while changing its
    integrand's law fields. *)
Section PointwiseDual.
Context {P C X : Category} (D : C^op ∏ C ⟶ [P, X]).
Local Abbreviation DT := (pointwise_op_diagram D).

Definition eval_cowedge (W : Cowedge D) (p : P) : @Cowedge C X ((@Eval P X p) ◯ D) :=
  @Build_Wedge (C^op) (X^op) (((@Eval P X p) ◯ D)^op) (Wedge_to_obj _ W p)
    (fun c => transform[@wedge_map _ _ _ W c] p)
    (fun a b f => @ump_wedges _ _ _ W a b f p).

Definition cowedge_as_pointwise_op (W : Cowedge D) : @Wedge (C^op) [P^op, X^op] DT.
Proof.
  refine (@Build_Wedge (C^op) [P^op, X^op] DT (Opposite_Functor (Wedge_to_obj _ W))
    (fun c => Opposite_Transform (@wedge_map _ _ _ W c)) _).
  intros a b f p; exact (@ump_wedges _ _ _ W a b f p).
Defined.

Definition pointwise_op_as_cowedge (W : @Wedge (C^op) [P^op, X^op] DT) : Cowedge D.
Proof.
  refine (@Build_Wedge (C^op) ([P, X]^op) (D^op) (Opposite_Functor (Wedge_to_obj _ W))
    (fun c => Opposite_Transform (@wedge_map _ _ _ W c)) _).
  intros a b f p; exact (@ump_wedges _ _ _ W a b f p).
Defined.

Definition pointwise_cowedge_is_coend (W : Cowedge D) (H : ∀ p : P, IsEnd (eval_cowedge W p)) : IsEnd W.
Proof.
  intro V.
  assert (h : ∀ p, IsEnd (@eval_wedge (P^op) (C^op) (X^op) DT (cowedge_as_pointwise_op W) p)).
  { intros p U; exact (H p (@Build_Wedge (C^op) (X^op) (((@Eval P X p) ◯ D)^op)
      (Wedge_to_obj _ U) (fun c => @wedge_map _ _ _ U c) (fun a b f => @ump_wedges _ _ _ U a b f))). }
  pose (m := @pointwise_wedge_is_end (P^op) (C^op) (X^op) DT (cowedge_as_pointwise_op W) h
    (cowedge_as_pointwise_op V)).
  refine (Build_Unique _ _ _ (Opposite_Transform (unique_obj m)) _ _).
  - intros c p; exact (unique_property m c p).
  - intros u hu p; exact (uniqueness m (Opposite_Transform u) (fun c q => hu c q) p).
Defined.

Context (E : ∀ p : P, Coend ((@Eval P X p) ◯ D)).
Definition pointwise_dual_fibre (p : P) : @End (C^op) (X^op) ((@Eval (P^op) (X^op) p) ◯ DT).
Proof using Type E.
  pose (W := @end_wedge (C^op) (X^op) (((Eval p) ◯ D)^op) (E p)).
  pose (F := (@Eval (P^op) (X^op) p) ◯ DT).
  refine (@Build_End (C^op) (X^op) F
    (@Build_Wedge (C^op) (X^op) F (Wedge_to_obj _ W)
      (fun c => @wedge_map _ _ _ W c) (fun a b f => @ump_wedges _ _ _ W a b f)) _).
  intro V; exact (@ump_ends _ _ _ (E p) (@Build_Wedge (C^op) (X^op) (((Eval p) ◯ D)^op)
    (Wedge_to_obj _ V) (fun c => @wedge_map _ _ _ V c) (fun a b f => @ump_wedges _ _ _ V a b f))).
Defined.

Definition pointwise_coend_wedge : Cowedge D :=
  pointwise_op_as_cowedge (@pointwise_end_wedge (P^op) (C^op) (X^op) DT pointwise_dual_fibre).

Definition pointwise_coend : Coend D :=
  @Build_End (C^op) ([P, X]^op) (D^op) pointwise_coend_wedge
    (pointwise_cowedge_is_coend pointwise_coend_wedge (fun p => @ump_ends _ _ _ (E p))).
End PointwiseDual.
