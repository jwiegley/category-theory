Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Shapes.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Construction.Opposite.
Require Import Category.Construction.Cylinder.
Require Import Category.Functor.Opposite.
Require Import Category.Construction.Quotient.
Require Import Category.Instance.StrictCat.
Require Import Category.Instance.Sets.
Require Import Category.Instance.One.
Require Import Category.Instance.Two.
Require Import Category.Structure.Initial.
Require Import Category.Structure.Terminal.
Require Import Category.Structure.Cone.
Require Import Category.Structure.Cone.Const.
Require Import Category.Structure.Limit.Preservation.
Require Import Category.Functor.Diagonal.
Require Import Category.Instance.Fun.

(** * Adjoining an initial or terminal object to a shape

    Riehl, Category Theory in Context, Remark 3.1.8 and Exercise 3.6.vi
    (https://emilyriehl.github.io/files/context.pdf): a cone over a diagram
    is a diagram on the shape with an initial vertex adjoined; a cocone is
    the dual construction.  [WithInitial J] retains J's homs and adds one
    arrow from [None] to every object; [WithTerminal] is its literal dual.
    [cone_extension] and [cone_extract] use the existing [Cone] API, and the
    round trips are strict functor equivalence in one direction and agreement
    of legs in the other.  [cone_extension_natural] uses the existing
    [Cone_Natural_Transform] conversion, rather than a second cone notion.

    The category-level isomorphisms live in [Shape/Equivalence.v].  The
    shape is constructed directly, not asserted to be a pushout in the
    library's weak [Cat]; [Instance/Cat/Pushout.v] proves the relevant
    general pushout assertion false.  No unconditional strict pushout
    presentation is claimed here.  The shape accepts [Category@{o h h}]
    and preserves these levels, subject to the eliminator constraints shown
    by Rocq's [About WithInitial]. *)

Section InitialShape.
Context (J : Category).

Definition aug_hom (x y : option J) : Type :=
  match x,y with
  | Some a, Some b => a ~{J}~> b
  | None, _ => poly_unit
  | Some _, None => False
  end.

Definition aug_setoid (x y : option J) : Setoid (aug_hom x y).
Proof.
  destruct x as [x|], y as [y|]; simpl.
  - exact (@homset J x y).
  - exact False_Setoid.
  - exact Unit_Setoid.
  - exact Unit_Setoid.
Defined.

Definition aug_id (x : option J) : aug_hom x x :=
  match x with Some x => @id J x | None => ttt end.

Definition aug_compose (x y z : option J) : aug_hom y z → aug_hom x y → aug_hom x z.
Proof.
  destruct x as [x|], y as [y|], z as [z|]; simpl; intros f g; try contradiction.
  - exact (f ∘[J] g).
  - exact ttt.
  - exact ttt.
  - exact ttt.
Defined.

Definition aug_compose_respects (x y z : option J) :
  Proper (@equiv _ (aug_setoid y z) ==> @equiv _ (aug_setoid x y) ==> @equiv _ (aug_setoid x z))
    (aug_compose x y z).
Proof.
  destruct x as [x|], y as [y|], z as [z|]; simpl; intros f f' ef g g' eg; try contradiction.
  - apply compose_respects; assumption.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Definition WithInitial : Category.
Proof using J.
  refine {| obj := option J; hom := aug_hom; homset := aug_setoid;
            id := aug_id; compose := aug_compose; compose_respects := aug_compose_respects |}.
  - intros [x|] [y|] f; simpl in *; try contradiction.
    + apply id_left.
    + destruct f; reflexivity.
    + destruct f; reflexivity.
  - intros [x|] [y|] f; simpl in *; try contradiction.
    + apply id_right.
    + destruct f; reflexivity.
    + destruct f; reflexivity.
  - intros [w|] [x|] [y|] [z|] f g h; simpl in *; try contradiction.
    all: try apply comp_assoc.
    all: repeat match goal with H : poly_unit |- _ => destruct H end; reflexivity.
  - intros [w|] [x|] [y|] [z|] f g h; simpl in *; try contradiction.
    all: try apply comp_assoc_sym.
    all: repeat match goal with H : poly_unit |- _ => destruct H end; reflexivity.
Defined.
End InitialShape.

Definition WithTerminal (J : Category) : Category := (WithInitial (J^op))^op.

Program Definition with_initial_include (J : Category) : J ⟶ WithInitial J := {|
  fobj := fun j => Some j;
  fmap := fun _ _ f => f
|}.

Definition with_initial_apex (J : Category) : @Initial (WithInitial J).
Proof.
  refine (@Build_Terminal ((WithInitial J)^op) None (fun _ => ttt) _).
  intros [x|] f g; simpl in *; destruct f, g; reflexivity.
Defined.

Definition with_terminal_apex (J : Category) : @Terminal (WithTerminal J) :=
  with_initial_apex (J^op).

Definition with_terminal_include (J : Category) : J ⟶ WithTerminal J :=
  (with_initial_include (J^op))^op.

Section ConeExtension.
Context {J C : Category} {F : J ⟶ C} (L : Cone F).
Definition cone_extension_obj (x : WithInitial J) : C :=
  match x with Some j => F j | None => @vertex_obj _ _ _ L end.
Definition cone_extension_map (x y : WithInitial J) :
  x ~{WithInitial J}~> y → cone_extension_obj x ~{C}~> cone_extension_obj y.
Proof.
  destruct x as [x|], y as [y|]; simpl.
  - exact (@fmap _ _ F x y).
  - contradiction.
  - intro z; exact (@vertex_map _ _ _ _ (@coneFrom _ _ _ L) y).
  - intro z; exact id.
Defined.

Definition cone_extension : WithInitial J ⟶ C.
Proof using L.
  refine (@Build_Functor (WithInitial J) C cone_extension_obj cone_extension_map _ _ _).
  - intros [x|] [y|] f g e; simpl in *; try contradiction.
    + exact (@fmap_respects _ _ F x y f g e).
    + reflexivity.
    + reflexivity.
  - intros [x|]; simpl.
    + exact (@fmap_id _ _ F x).
    + reflexivity.
  - intros [x|] [y|] [z|] f g; simpl in *; try contradiction.
    + exact (@fmap_comp _ _ F x y z f g).
    + symmetry; exact (@cone_coherence _ _ _ _ (@coneFrom _ _ _ L) y z f).
    + symmetry; apply id_right.
    + symmetry; apply id_left.
Defined.
End ConeExtension.

Definition cone_extract {J C : Category} (E : WithInitial J ⟶ C) :
  Cone (E ◯ with_initial_include J).
Proof.
  unshelve refine (@Build_Cone J C (E ◯ with_initial_include J) (E None) _).
  refine (@Build_ACone J C (E None) (E ◯ with_initial_include J)
    (fun j => @fmap _ _ E None (Some j) ttt) _).
  intros x y f; simpl.
  rewrite <- fmap_comp; reflexivity.
Defined.

Lemma cone_extend_extract_strict {J C : Category} (E : WithInitial J ⟶ C) :
  cone_extension (cone_extract E) ≈[StrictCat] E.
Proof.
  unshelve eapply (strict_of_hom_cast _ _ _ _).
  - intros [j|]; reflexivity.
  - intros [x|] [y|] f; simpl in *; try contradiction.
    + reflexivity.
    + destruct f; reflexivity.
    + destruct f; symmetry; exact (@fmap_id _ _ E None).
Qed.

Lemma cone_extract_extend_legs {J C : Category} {F : J ⟶ C} (L : Cone F) (j : J) :
  @vertex_map _ _ _ _ (@coneFrom _ _ _ (cone_extract (cone_extension L))) j ≈
  @vertex_map _ _ _ _ (@coneFrom _ _ _ L) j.
Proof. reflexivity. Qed.

Definition cocone_extension {J C : Category} {F : J ⟶ C} (L : Cocone F) :
  WithTerminal J ⟶ C := (cone_extension L)^op.

Definition cocone_extract {J C : Category} (E : WithTerminal J ⟶ C) :
  Cocone (E ◯ with_terminal_include J).
Proof.
  unfold Cocone.
  unshelve refine (@Build_Cone (J^op) (C^op) ((E ◯ with_terminal_include J)^op) (E None) _).
  refine (@Build_ACone (J^op) (C^op) (E None) ((E ◯ with_terminal_include J)^op)
    (fun j => @fmap _ _ E (Some j) None ttt) _).
  intros x y f; simpl.
  rewrite <- fmap_comp; reflexivity.
Defined.

Lemma cocone_extend_extract_strict {J C : Category} (E : WithTerminal J ⟶ C) :
  cocone_extension (cocone_extract E) ≈[StrictCat] E.
Proof.
  unshelve eapply (strict_of_hom_cast _ _ _ _).
  - intros [j|]; reflexivity.
  - intros [x|] [y|] f; simpl in *; try contradiction.
    + reflexivity.
    + destruct f; reflexivity.
    + destruct f; symmetry; exact (@fmap_id _ _ E None).
Qed.

Lemma cocone_extract_extend_legs {J C : Category} {F : J ⟶ C} (L : Cocone F) (j : J) :
  @vertex_map _ _ _ _ (@coneFrom _ _ _ (cocone_extract (cocone_extension L))) j ≈
  @vertex_map _ _ _ _ (@coneFrom _ _ _ L) j.
Proof. reflexivity. Qed.

Definition cone_extension_natural {J C : Category} {F : J ⟶ C} (L : Cone F) :
  Δ[J](@vertex_obj _ _ _ L) ⟹ F :=
  snd (Cone_Natural_Transform F (@vertex_obj _ _ _ L)) (@coneFrom _ _ _ L).

Lemma cone_extension_natural_component {J C : Category} {F : J ⟶ C} (L : Cone F) (j : J) :
  transform (cone_extension_natural L) j ≈
  @fmap _ _ (cone_extension L) None (Some j) ttt.
Proof. reflexivity. Qed.

Definition LimitDiagram (J C : Category) : Type :=
  { F : J ⟶ C & { L : Cone F & IsLimitCone L } }.
Definition ColimitDiagram (J C : Category) : Type :=
  { F : J ⟶ C & { L : Cocone F & IsColimitCocone L } }.

Definition IsLimitDiagram {J C : Category} (E : WithInitial J ⟶ C) : Type :=
  IsLimitCone (cone_extract E).
Definition IsColimitDiagram {J C : Category} (E : WithTerminal J ⟶ C) : Type :=
  IsColimitCocone (cocone_extract E).

(** ** The two cylinder cocones

    The classifying functor of the universal cone (respectively cocone)
    supplies the requested cocone over [J -> 1] and the corresponding end
    of [J × 2].  These are strict comparison equations, not a claim that
    the cocone satisfies the strict pushout universal property. *)

Definition initial_shape_transform (J : Category) :
  (@Diagonal (WithInitial J) J) None ⟹ with_initial_include J.
Proof.
  unshelve refine (@Build_Transform J (WithInitial J) ((@Diagonal (WithInitial J) J) None) (with_initial_include J) (fun _ => ttt) _ _).
  - intros; reflexivity.
  - intros; reflexivity.
Defined.

Definition terminal_shape_transform (J : Category) :
  with_terminal_include J ⟹ (@Diagonal (WithTerminal J) J) None.
Proof.
  unshelve refine (@Build_Transform J (WithTerminal J) (with_terminal_include J) ((@Diagonal (WithTerminal J) J) None) (fun _ => ttt) _ _).
  - intros; reflexivity.
  - intros; reflexivity.
Defined.

Definition initial_shape_cylinder (J : Category) := Cyl_functor (initial_shape_transform J).
Definition terminal_shape_cylinder (J : Category) := Cyl_functor (terminal_shape_transform J).

Lemma initial_cylinder_at0 (J : Category) :
  initial_shape_cylinder J ◯ Cyl_incl0 ≈[StrictCat] (@Diagonal (WithInitial J) J) None.
Proof.
  unshelve eapply (strict_of_hom_cast _ _ _ _).
  - intro x; reflexivity.
  - intros x y f; reflexivity.
Qed.
Lemma initial_cylinder_at1 (J : Category) :
  initial_shape_cylinder J ◯ Cyl_incl1 ≈[StrictCat] with_initial_include J.
Proof.
  unshelve eapply (strict_of_hom_cast _ _ _ _).
  - intro x; reflexivity.
  - intros x y f; reflexivity.
Qed.
Lemma terminal_cylinder_at0 (J : Category) :
  terminal_shape_cylinder J ◯ Cyl_incl0 ≈[StrictCat] with_terminal_include J.
Proof.
  unshelve eapply (strict_of_hom_cast _ _ _ _).
  - intro x; reflexivity.
  - intros x y f; reflexivity.
Qed.
Lemma terminal_cylinder_at1 (J : Category) :
  terminal_shape_cylinder J ◯ Cyl_incl1 ≈[StrictCat] (@Diagonal (WithTerminal J) J) None.
Proof.
  unshelve eapply (strict_of_hom_cast _ _ _ _).
  - intro x; reflexivity.
  - intros x y f; reflexivity.
Qed.

Lemma initial_cylinder_cross (J : Category) (j : J) :
  fmap[initial_shape_cylinder J] (@transform _ _ _ _ (@Cyl_mu J) j) ≈ ttt.
Proof. reflexivity. Qed.
Lemma terminal_cylinder_cross (J : Category) (j : J) :
  fmap[terminal_shape_cylinder J] (@transform _ _ _ _ (@Cyl_mu J) j) ≈ ttt.
Proof. reflexivity. Qed.

Definition initial_shape_cylinder_cocone (J : Category) :
  (@Point (WithInitial J) None) ◯ Erase J ≈[StrictCat]
  initial_shape_cylinder J ◯ Cyl_incl0.
Proof.
  unshelve eapply (strict_of_hom_cast _ _ _ _).
  - intro x; reflexivity.
  - intros x y f; reflexivity.
Defined.
Definition terminal_shape_cylinder_cocone (J : Category) :
  (@Point (WithTerminal J) None) ◯ Erase J ≈[StrictCat]
  terminal_shape_cylinder J ◯ Cyl_incl1.
Proof.
  unshelve eapply (strict_of_hom_cast _ _ _ _).
  - intro x; reflexivity.
  - intros x y f; reflexivity.
Defined.
