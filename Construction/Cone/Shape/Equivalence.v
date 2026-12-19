Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Natural.Transformation.Opposite.
Require Import Category.Functor.Opposite.
Require Import Category.Construction.Opposite.
Require Import Category.Instance.Cat.Opposite.
Require Import Category.Functor.Diagonal.
Require Import Category.Structure.Cone.
Require Import Category.Structure.Cone.Const.
Require Import Category.Construction.Comma.
Require Import Category.Instance.Fun.
Require Import Category.Instance.Cat.
Require Import Category.Construction.Cone.Shape.

(** * Diagrams with cones as diagrams on augmented shapes

    [DiagramCones J C] is the existing comma category [Diagonal ↓ Id]: its
    objects are a J-diagram together with a natural transformation from a
    constant diagram, i.e. the existing cone notion by
    [Cone_Natural_Transform].  [augmented_comma_iso] builds the comparison
    functors and their inverse natural isomorphisms, yielding an isomorphism
    in this library's [Cat], not Leibniz equality of category records.

    The cocone category is defined by duality, and
    [augmented_cocones_iso] follows from the cone result and the explicit
    functor-category/opposite isomorphism.  The construction preserves the
    distinction between natural-transformation equality and natural
    isomorphism of functors; no functional extensionality is assumed. *)

Section Equiv.
Context (J C : Category).
Definition DiagramCones : Category := (@Diagonal C J ↓ @Id [J,C]).

Definition augmented_restrict (E : WithInitial J ⟶ C) : J ⟶ C := E ◯ with_initial_include J.

Definition restrict_transform {E G : WithInitial J ⟶ C} (t : E ⟹ G) :
  augmented_restrict E ⟹ augmented_restrict G.
Proof.
  unshelve refine (@Build_Transform J C (augmented_restrict E) (augmented_restrict G)
    (fun j => @transform _ _ _ _ t (Some j)) _ _).
  - intros x y f; exact (@naturality _ _ _ _ t (Some x) (Some y) f).
  - intros x y f; exact (@naturality_sym _ _ _ _ t (Some x) (Some y) f).
Defined.

Definition augmented_to_comma : [WithInitial J,C] ⟶ DiagramCones.
Proof.
  functor; simpl; intros.
  - exists (X None, augmented_restrict X).
    exact (cone_extension_natural (cone_extract X)).
  - exists (@transform _ _ _ _ f None, restrict_transform f).
    simpl; intro j; cbn.
    exact (@naturality _ _ _ _ f None (Some j) ttt).
  - abstract proper.
  - simpl; split.
    + change (fmap[x] (@id (WithInitial J) None) ≈ id); apply fmap_id.
    + intro j; reflexivity.
  - simpl; split.
    + reflexivity.
    + intro j; reflexivity.
Defined.

Definition comma_cone (X : DiagramCones) : Cone (snd (`1 X)) :=
  @Build_Cone J C (snd (`1 X)) (fst (`1 X))
    (fst (Cone_Natural_Transform (snd (`1 X)) (fst (`1 X))) (`2 X)).

Definition comma_to_augmented_obj (X : DiagramCones) : WithInitial J ⟶ C :=
  cone_extension (comma_cone X).

Definition comma_to_augmented_map {X Y : DiagramCones} (f : X ~> Y) :
  comma_to_augmented_obj X ⟹ comma_to_augmented_obj Y.
Proof.
  unshelve refine (@Build_Transform (WithInitial J) C _ _ _ _ _).
  - intros [j|].
    + exact (@transform _ _ _ _ (snd (`1 f)) j).
    + exact (fst (`1 f)).
  - intros [x|] [y|] g; simpl in *; try contradiction.
    + exact (@naturality _ _ _ _ (snd (`1 f)) x y g).
    + pose proof (`2 f) as H; simpl in H.
      exact (H y).
    + destruct g; simpl; cat.
  - intros [x|] [y|] g; simpl in *; try contradiction.
    + exact (@naturality_sym _ _ _ _ (snd (`1 f)) x y g).
    + pose proof (`2 f) as H; simpl in H.
      symmetry; exact (H y).
    + destruct g; simpl; cat.
Defined.

Definition comma_to_augmented : DiagramCones ⟶ [WithInitial J,C].
Proof.
  functor; simpl; intros.
  - exact (comma_to_augmented_obj X).
  - exact (comma_to_augmented_map f).
  - unfold Proper, respectful; intros f g [e1 e2] [j|]; simpl; [apply e2 | exact e1].
  - destruct x0 as [j|]; reflexivity.
  - destruct x0 as [j|]; reflexivity.
Defined.

Definition restriction_forward (X : DiagramCones) :
  augmented_restrict (comma_to_augmented_obj X) ⟹ snd (`1 X).
Proof. transform; simpl; intros; cat. Defined.

Definition restriction_backward (X : DiagramCones) :
  snd (`1 X) ⟹ augmented_restrict (comma_to_augmented_obj X).
Proof. transform; simpl; intros; cat. Defined.

Theorem augmented_comma_iso : [WithInitial J,C] ≅[Cat] DiagramCones.
Proof.
  isomorphism; simpl; intros.
  - exact augmented_to_comma.
  - exact comma_to_augmented.
  - constructive.
    + exists (id, restriction_forward x); abstract (simpl; intros; cat).
    + exists (id, restriction_backward x); abstract (simpl; intros; cat).
    + abstract (simpl; split; [cat | intros; cat]).
    + abstract (simpl; split; [cat | intros; cat]).
    + abstract (simpl; split; [cat | intros; cat]).
  - constructive.
    + transform; simpl; intros.
      * destruct x0; exact id.
      * destruct x0 as [a|], y as [b|]; simpl in *; try contradiction; try destruct f; cat.
      * destruct x0 as [a|], y as [b|]; simpl in *; try contradiction; try destruct f; cat.
    + transform; simpl; intros.
      * destruct x0; exact id.
      * destruct x0 as [a|], y as [b|]; simpl in *; try contradiction; try destruct f; cat.
      * destruct x0 as [a|], y as [b|]; simpl in *; try contradiction; try destruct f; cat.
    + abstract (simpl; intros; destruct x0; cat).
    + abstract (simpl; intros; destruct x0 as [j|]; try cat;
        change (id ≈ fmap[x] (@id (WithInitial J) (Some j)));
        symmetry; apply fmap_id).
    + abstract (simpl; intros; destruct x0; cat).
Qed.
End Equiv.

Definition FunctorCategoryOpposite (A B : Category) : (Opposite [A,B]) ⟶ [Opposite A,Opposite B].
Proof.
  functor; simpl; intros.
  - exact (Opposite_Functor X).
  - exact (Opposite_Transform f).
  - abstract (proper).
  - abstract reflexivity.
  - abstract reflexivity.
Defined.

Definition FunctorCategoryOpposite_iso (A B : Category) : (Opposite [A,B]) ≅[Cat] [Opposite A,Opposite B].
Proof.
  isomorphism; simpl; intros.
  - exact (FunctorCategoryOpposite A B).
  - exact (Opposite_Functor (FunctorCategoryOpposite (Opposite A) (Opposite B))).
  - exists (fun x => @iso_id [Opposite A,Opposite B] x).
    simpl; intros.
    pose proof (@fmap_id (Opposite A) (Opposite B) x x0) as Hx.
    pose proof (@fmap_id (Opposite A) (Opposite B) y x0) as Hy.
    cbn in Hx, Hy; rewrite Hx, Hy; cat.
  - exists (fun x => @iso_id (Opposite [A,B]) x).
    simpl; intros.
    pose proof (@fmap_id A B x x0) as Hx.
    pose proof (@fmap_id A B y x0) as Hy.
    cbn in Hx, Hy; rewrite Hx, Hy; cat.
Qed.

Definition DiagramCocones (J C : Category) : Category :=
  Opposite (DiagramCones (Opposite J) (Opposite C)).

Definition augmented_cocones_iso (J C : Category) :
  [WithTerminal J,C] ≅[Cat] DiagramCocones J C :=
  iso_compose
    (@fobj_iso Cat Cat Op _ _ (augmented_comma_iso (Opposite J) (Opposite C)))
    (iso_sym (FunctorCategoryOpposite_iso (WithInitial (Opposite J)) (Opposite C))).
