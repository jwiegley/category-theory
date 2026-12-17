Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Construction.Opposite.
Require Import Category.Functor.Opposite.
Require Import Category.Structure.Cone.
Require Import Category.Structure.Limit.
Require Import Category.Structure.Limit.Preservation.
Require Import Category.Instance.Fun.
Require Import Category.Instance.Fun.Eval.
Require Import Category.Instance.Proset.
Require Import Category.Instance.Two.
Require Import Category.Instance.Two.Discrete.

From Stdlib Require Import Classes.RelationClasses.

(** * Limits in a functor category that are not pointwise

    Mac Lane, CWM 2nd ed., §IX.7 Exercise 1 (p. 229), after Dubuc, and
    Riehl, Category Theory in Context, 2nd ed., Example 3.4.10 (p. 108).

    X is the poset with n, s below both w and e. Its arrow category
    [_2, X] has the product of n → w and n → e, namely n → n. At the
    target, w and e have two lower bounds and no product. Dually, the
    coproduct of n → e and s → e is e → e, while n and s have no
    coproduct. The diagram shape is Mac Lane's discrete category 2:
    a limit over the walking arrow is its value at the initial object. *)

Inductive Diamond : Set := DN | DW | DE | DS.

Definition diamond_le (x y : Diamond) : Prop :=
  match x, y with
  | DN, DN | DN, DW | DN, DE
  | DW, DW | DE, DE
  | DS, DW | DS, DE | DS, DS => True
  | _, _ => False
  end.

Lemma diamond_preorder : PreOrder diamond_le.
Proof.
  split.
  - intros []; exact I.
  - intros [] [] [] h k; simpl in *; tauto.
Qed.

Definition DiamondCat : Category := Proset diamond_preorder.

Definition diamond_arrow (a b : Diamond) (h : diamond_le a b) : _2 ⟶ DiamondCat.
Proof.
  unshelve refine {| fobj := fun t : _2 => (match t with TwoX => a | TwoY => b end : DiamondCat) |}.
  1: { intros [] [] f; simpl.
       - exact (@PreOrder_Reflexive _ _ diamond_preorder a).
       - exact h.
       - exact (False_rect _ (TwoHom_Y_X_absurd f)).
       - exact (@PreOrder_Reflexive _ _ diamond_preorder b). }
  all: intros; exact I.
Defined.

Local Abbreviation Arrow := ([_2, DiamondCat])%category.

Definition arrow_nw : Arrow := diamond_arrow DN DW I.
Definition arrow_ne : Arrow := diamond_arrow DN DE I.
Definition arrow_se : Arrow := diamond_arrow DS DE I.
Definition arrow_nn : Arrow := diamond_arrow DN DN I.
Definition arrow_ee : Arrow := diamond_arrow DE DE I.

(** In a thin category every family of components is natural. *)
Program Definition thin_transform (F G : Arrow)
  (h : ∀ t, diamond_le (F t) (G t)) : F ⟹ G := {| transform := h |}.

Definition product_diagram : Two_Discrete ⟶ Arrow := Pick_Two arrow_nw arrow_ne.
Definition coproduct_diagram : Two_Discrete ⟶ Arrow := Pick_Two arrow_ne arrow_se.

Lemma lower_bounds_meet_n (a b : Diamond) :
  diamond_le a b → diamond_le a DN → diamond_le b DW → diamond_le b DE →
  diamond_le b DN.
Proof. destruct a, b; simpl; tauto. Qed.

Lemma upper_bounds_join_e (a b : Diamond) :
  diamond_le a b → diamond_le DE b → diamond_le DN a → diamond_le DS a →
  diamond_le DE a.
Proof. destruct a, b; simpl; tauto. Qed.

Program Definition product_cone : Cone product_diagram := {|
  vertex_obj := arrow_nn;
  coneFrom := {| vertex_map := fun j =>
    match j with
    | TwoDX => thin_transform arrow_nn arrow_nw (fun t => match t with TwoX => I | TwoY => I end)
    | TwoDY => thin_transform arrow_nn arrow_ne (fun t => match t with TwoX => I | TwoY => I end)
    end |}
|}.

Definition product_mediator (M : Cone product_diagram) : vertex_obj[M] ~{Arrow}~> arrow_nn.
Proof.
  refine (thin_transform _ _ _); intros [].
  - exact (transform[cone_leg M TwoDX] TwoX).
  - exact (lower_bounds_meet_n _ _ (fmap[vertex_obj[M]] TwoXY)
      (transform[cone_leg M TwoDX] TwoX) (transform[cone_leg M TwoDX] TwoY)
      (transform[cone_leg M TwoDY] TwoY)).
Defined.

Definition product_is_limit : IsLimitCone product_cone.
Proof.
  intro M; refine (Build_Unique _ _ _ (product_mediator M) _ _);
    intros; intro; exact I.
Defined.

(** At the target, w and e have no product, so no pointwise limit exists. *)
Local Abbreviation target_diagram := ((@Eval _2 DiamondCat TwoY) ◯ product_diagram).

Definition below_w_and_e (a : Diamond) (hw : diamond_le a DW) (he : diamond_le a DE) :
  Cone target_diagram.
Proof.
  refine (@Build_Cone _ _ target_diagram (a : DiamondCat)
    (@Build_ACone _ _ (a : DiamondCat) target_diagram
      (fun j => match j with TwoDX => hw | TwoDY => he end) _)).
  intros; exact I.
Defined.

Definition target_product_absent (L : Limit target_diagram) : False.
Proof.
  pose (apex := vertex_obj[@limit_cone _ _ _ L]).
  pose proof (unique_obj (@ump_limits _ _ _ L (below_w_and_e DN I I))) as n_le.
  pose proof (unique_obj (@ump_limits _ _ _ L (below_w_and_e DS I I))) as s_le.
  pose proof (cone_leg (@limit_cone _ _ _ L) TwoDX) as to_w.
  change (diamond_le DN apex) in n_le.
  change (diamond_le DS apex) in s_le.
  pose proof (cone_leg (@limit_cone _ _ _ L) TwoDY) as to_e.
  change (diamond_le apex DW) in to_w.
  change (diamond_le apex DE) in to_e.
  destruct apex; simpl in *; tauto.
Qed.

Definition dubuc_non_pointwise_limit : Limit product_diagram * (Limit ((@Eval _2 DiamondCat TwoY) ◯ product_diagram) → False) :=
  (limitcone_limit product_cone product_is_limit, target_product_absent).

(** ** The colimit side (Riehl's second computation) *)
Local Abbreviation CD := (coproduct_diagram^op)%functor.

Definition coproduct_cocone : Cocone coproduct_diagram.
Proof.
  refine (@Build_Cone (Two_Discrete^op) (Arrow^op) CD arrow_ee
    (@Build_ACone (Two_Discrete^op) (Arrow^op) arrow_ee CD
      (fun j => match j with
        | TwoDX => thin_transform arrow_ne arrow_ee (fun t => match t with TwoX => I | TwoY => I end)
        | TwoDY => thin_transform arrow_se arrow_ee (fun t => match t with TwoX => I | TwoY => I end)
        end) _)).
  intros; intro; exact I.
Defined.

Definition coproduct_mediator (M : Cocone coproduct_diagram) :
  arrow_ee ~{Arrow}~> vertex_obj[M].
Proof.
  refine (thin_transform _ _ _); intros [].
  - exact (upper_bounds_join_e _ _ (fmap[vertex_obj[M]] TwoXY)
      (transform[cone_leg M TwoDX] TwoY) (transform[cone_leg M TwoDX] TwoX)
      (transform[cone_leg M TwoDY] TwoX)).
  - exact (transform[cone_leg M TwoDX] TwoY).
Defined.

Definition coproduct_is_colimit : IsLimitCone coproduct_cocone.
Proof.
  intro M; refine (Build_Unique _ _ _ (coproduct_mediator M) _ _);
    intros; intro; exact I.
Defined.

(** At the source, n and s have no coproduct, so no pointwise colimit exists. *)
Local Abbreviation source_diagram := ((@Eval _2 DiamondCat TwoX) ◯ coproduct_diagram).

Definition above_n_and_s (a : Diamond) (hn : diamond_le DN a) (hs : diamond_le DS a) :
  Cocone source_diagram.
Proof.
  refine (@Build_Cone (Two_Discrete^op) (DiamondCat^op) (source_diagram^op) (a : DiamondCat)
    (@Build_ACone (Two_Discrete^op) (DiamondCat^op) (a : DiamondCat) (source_diagram^op)
      (fun j => match j with TwoDX => hn | TwoDY => hs end) _)).
  intros; exact I.
Defined.

Definition source_coproduct_absent (L : Colimit source_diagram) : False.
Proof.
  pose (apex := vertex_obj[@limit_cone _ _ _ L]).
  pose proof (unique_obj (@ump_limits _ _ _ L (above_n_and_s DW I I))) as w_ge.
  pose proof (unique_obj (@ump_limits _ _ _ L (above_n_and_s DE I I))) as e_ge.
  pose proof (cone_leg (@limit_cone _ _ _ L) TwoDX) as from_n.
  pose proof (cone_leg (@limit_cone _ _ _ L) TwoDY) as from_s.
  change (diamond_le apex DW) in w_ge.
  change (diamond_le apex DE) in e_ge.
  change (diamond_le DN apex) in from_n.
  change (diamond_le DS apex) in from_s.
  destruct apex; simpl in *; tauto.
Qed.

Definition riehl_non_pointwise_colimit :
  Colimit coproduct_diagram * (Colimit source_diagram → False) :=
  (limitcone_limit coproduct_cocone coproduct_is_colimit, source_coproduct_absent).
