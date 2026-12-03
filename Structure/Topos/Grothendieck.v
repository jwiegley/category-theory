Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Adjunction.
Require Import Category.Theory.Sheaf.
Require Import Category.Construction.Opposite.
Require Import Category.Construction.Subcategory.
Require Import Category.Construction.Reflective.
Require Import Category.Structure.Terminal.
Require Import Category.Structure.Cartesian.
Require Import Category.Structure.Limit.Finite.
Require Import Category.Functor.Structure.Terminal.
Require Import Category.Functor.Structure.Cartesian.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Cartesian.
Require Import Category.Instance.Fun.Terminal.
Require Import Category.Instance.Fun.Cartesian.
Require Import Category.Adjunction.Continuity.

Generalizable All Variables.
Open Scope category_scope.

(** * Grothendieck toposes as left-exact localizations

    Riehl, [Category Theory in Context], Epilogue §E.4, printed p. 256.
    This is a presentation: the subcategory of presheaves is full, its
    inclusion has a left adjoint, and that reflector preserves finite
    limits. No choice of a topology or of sheafification is required.
    Smallness is relative to the value universe: the objects and homs of
    the indexing category fit in the universe of the setoid carriers. *)

Record GrothendieckTopos@{i h so + | i <= h, h < so +} := {
  gt_index : Category@{i h h};
  gt_subcategory : Subcategory (@Presheaves gt_index Sets@{h so});
  gt_reflection : Reflective gt_subcategory;
  gt_category := Sub _ gt_subcategory;
  gt_inclusion := Incl _ gt_subcategory;
  gt_full := reflective_full gt_reflection;
  gt_reflector := reflector gt_reflection;
  gt_adjunction := reflective_adj gt_reflection;
  gt_terminal : @Terminal gt_category;
  gt_products : @Cartesian gt_category;
  gt_lex : @PreservesFiniteLimits _ _ gt_reflector
    (@Functor_Category_Terminal (gt_index^op) Sets Sets_Terminal) gt_terminal
    (Functor_Category_Cartesian (gt_index^op) Sets Sets_Cartesian) gt_products
}.

(** ** The identity reflection

    The whole subcategory tags each object and each arrow with a trivial
    membership witness. Its inclusion removes that tag. Both transposes
    below are the identity on underlying arrows; the second adjunction
    gives preservation of the mapped limiting cones by RAPL. *)
Section Whole.
Context (C : Category).

Local Definition whole : Subcategory C :=
  @Build_Subcategory C (fun _ => True) (fun _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ _ _ _ _ => I) (fun _ _ => I).

Local Definition tag : C ⟶ Sub C whole.
Proof.
  unshelve refine (@Build_Functor C (Sub C whole)
    (fun x => (x; I)) (fun x y f => (f; I)) _ _ _).
  - intros x y f g H; exact H.
  - intros; reflexivity.
  - intros; reflexivity.
Defined.

Local Definition forget_hom (x y : Sub C whole) :
  @Isomorphism Sets
    {| carrier := @hom (Sub C whole) x y;
       is_setoid := @homset (Sub C whole) x y |}
    {| carrier := @hom C (projT1 x) (projT1 y);
       is_setoid := @homset C (projT1 x) (projT1 y) |}.
Proof.
  unshelve refine (@Build_Isomorphism Sets _ _ _ _ _ _).
  - unshelve refine (@Build_SetoidMorphism _ _ _ _
      (fun f : @hom (Sub C whole) x y => projT1 f) _).
    intros f g H; exact H.
  - unshelve refine (@Build_SetoidMorphism _ _ _ _
      (fun f : @hom C (projT1 x) (projT1 y) => (f; I)) _).
    intros f g H; exact H.
  - intro f; reflexivity.
  - intro f; change (projT1 f ≈[C] projT1 f); reflexivity.
Defined.

Local Definition whole_reflection : Reflective whole.
Proof.
  unshelve refine (@Build_Reflective C whole (fun _ _ _ _ _ => I) tag _).
  unshelve refine (@Build_Adjunction' _ _ tag (Incl C whole)
    (fun x y => forget_hom (tag x) y) _ _); intros; reflexivity.
Defined.

Local Definition whole_right : Incl C whole ⊣ tag.
Proof.
  unshelve refine (@Build_Adjunction' _ _ (Incl C whole) tag
    (fun x y => iso_sym (forget_hom x (tag y))) _ _); intros; reflexivity.
Defined.

Local Definition whole_terminal (T : @Terminal C) : @Terminal (Sub C whole).
Proof.
  refine (@Build_Terminal (Sub C whole) (tag (@terminal_obj C T))
    (fun x => (@one C T (projT1 x); I)) _).
  intros x f g; exact (@one_unique C T (projT1 x) (projT1 f) (projT1 g)).
Defined.

Local Definition whole_products (P : @Cartesian C) : @Cartesian (Sub C whole).
Proof.
  unshelve refine (@Build_Cartesian (Sub C whole)
    (fun x y => tag (@product_obj C P (projT1 x) (projT1 y)))
    (fun x y z f g => (@fork C P _ _ _ (projT1 f) (projT1 g); I))
    (fun x y => (@exl C P (projT1 x) (projT1 y); I))
    (fun x y => (@exr C P (projT1 x) (projT1 y); I)) _ _).
  - intros x y z f f' Hf g g' Hg.
    exact (@fork_respects C P _ _ _ _ _ Hf _ _ Hg).
  - intros x y z f g k.
    exact (@ump_products C P _ _ _ (projT1 f) (projT1 g) (projT1 k)).
Defined.

Local Definition whole_lex (T : @Terminal C) (P : @Cartesian C) :
  @PreservesFiniteLimits C (Sub C whole) tag
    T (whole_terminal T) P (whole_products P).
Proof.
  unshelve refine {| pfl_terminal := _; pfl_cartesian := _;
                     pfl_cospan := fun K => right_adjoint_PreservesLimitCone whole_right K |}.
  - unshelve refine (@Build_TerminalFunctor C (Sub C whole) tag
      T (whole_terminal T) (@iso_id (Sub C whole) (tag (@terminal_obj C T))) _).
    intro x; symmetry; apply id_left.
  - unshelve refine (@Build_CartesianFunctor C (Sub C whole) tag
      P (whole_products P)
      (fun x y => @iso_id (Sub C whole) (tag (@product_obj C P x y))) _ _ _).
    + intros; symmetry; apply id_right.
    + intros; symmetry; apply id_right.
    + intros; symmetry; apply id_left.
Defined.
End Whole.

Definition Presheaves_GrothendieckTopos@{i h so + | i <= h, h < so +}
  (C : Category@{i h h}) : GrothendieckTopos@{i h so _ _ _ _ _ _ _ _}.
Proof.
  unshelve refine {| gt_index := C; gt_subcategory := whole (@Presheaves C Sets@{h so});
                     gt_reflection := whole_reflection _;
                     gt_terminal := whole_terminal _ _;
                     gt_products := whole_products _ _;
                     gt_lex := _ |}.
  exact (whole_lex _ _ _).
Defined.
