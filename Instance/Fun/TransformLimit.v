Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Construction.Product.
Require Import Category.Construction.Opposite.
Require Import Category.Functor.Opposite.
Require Import Category.Functor.Construction.Product.
Require Import Category.Functor.Hom.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Fun.
Require Import Category.Structure.Cone.
Require Import Category.Structure.Limit.
Require Import Category.Structure.Limit.Preservation.
Require Import Category.Structure.Wedge.
Require Import Category.Structure.End.
Require Import Category.Structure.End.Limit.

(** * Natural transformations as a small limit (Riehl §3.2.iv)

    Start with the actual hom-setoid of the functor category. Evaluation
    at each object is a wedge: after removing the two actions on
    identities, its equation is naturality. The same argument backwards
    assembles an element of any wedge into a transformation. Mac Lane's
    subdivision keeps the object node separate from the identity-arrow
    node; the latter's leg is forced by the former. *)
Section TransformationLimit.
Context {J C : Category} (F G : J ⟶ C).
Local Abbreviation H := (Hom C ◯ (F^op ∏⟶ G)).
Local Abbreviation N := ([[[J,C]]](F,G)).

Definition transformation_diagram : Subdivision J ⟶ Sets := SubdivisionFunctor H.

Program Definition transformation_component (x : J) : N ~{Sets}~> H (x,x) :=
  {| morphism := fun t => transform[t] x |}.

Definition transformation_wedge : Wedge H.
Proof.
  refine (@Build_Wedge J Sets H N transformation_component _).
  intros x y f t; simpl.
  rewrite !fmap_id, id_right, id_left; apply naturality.
Defined.

Definition transformation_of_wedge (W : Wedge H) (e : Wedge_to_obj H W) : F ⟹ G.
Proof.
  refine (@Build_Transform' _ _ F G (fun x => @wedge_map _ _ H W x e) _).
  intros x y f; pose proof (@ump_wedges _ _ H W x y f e) as h.
  simpl in h; rewrite !fmap_id, id_right, id_left in h; exact h.
Defined.

Program Definition transformation_mediator (W : Wedge H) : Wedge_to_obj H W ~{Sets}~> N :=
  {| morphism := transformation_of_wedge W |}.
Next Obligation.
  apply proper_morphism; assumption.
Qed.

Definition transformation_end : End H.
Proof.
  refine (@Build_End J Sets H transformation_wedge _); intro W.
  refine (Build_Unique _ _ _ (transformation_mediator W) _ _).
  - intros x e; reflexivity.
  - intros v h e x; symmetry; exact (h x e).
Defined.

Definition transformation_limit : Limit transformation_diagram :=
  end_diagram_limit (subdivision_end_diagram H) transformation_end.

Definition transformation_limit_iso (L : Limit transformation_diagram) :
  N ≅[Sets] vertex_obj[@limit_cone _ _ _ L] := end_is_limit H transformation_end L.

Lemma transformation_limit_component (L : Limit transformation_diagram) (t : F ⟹ G) (x : J) :
  cone_leg (@limit_cone _ _ _ L) (sub_point x) (to (transformation_limit_iso L) t) ≈
  transform[t] x.
Proof. exact (end_limit_iso_legs (subdivision_end_diagram H) transformation_end L (sub_point x) t). Qed.
End TransformationLimit.
