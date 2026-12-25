Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Instance.Props.
Require Import Category.Instance.Props.Modal.
Require Import Category.Instance.Proset.
Require Import Category.Instance.Proset.Order.
Require Import Category.Instance.Proset.Limit.
Require Import Category.Instance.Proset.Skeletal.
Require Import Category.Structure.Terminal.
Require Import Category.Structure.Cartesian.
Require Import Category.Structure.Cartesian.Closed.
Require Import Category.Structure.Thin.Closed.
Require Import Category.Structure.Quantale.
Require Import Category.Structure.Quantale.Cartesian.

(** * Exercise 7.11 on propositions

    [Props] and [Proset impl_PreOrder] have the same objects and arrows,
    but not definitionally the same hom-setoid records (see #463). Use
    the actual operations of [Props] to present its cartesian closure on
    the preorder. The join of a family is existential quantification in
    Prop, so no witness needs to be selected from mere existence. *)
Definition props_all_joins : HasAllJoins Basics.impl.
Proof.
  intros Ix d. exists (ex d). split.
  - intro i. exact (@ex_intro Ix d i).
  - intros n h [i p]. exact (h i p).
Defined.

Definition props_proset_terminal : @Terminal (Proset impl_PreOrder) :=
  Proset_Terminal impl_PreOrder (@terminal_obj Props Props_Terminal)
    (@one Props Props_Terminal).

Definition props_proset_cartesian : @Cartesian (Proset impl_PreOrder) :=
  Proset_Cartesian impl_PreOrder (@product_obj Props Props_Cartesian)
    (@exl Props Props_Cartesian) (@exr Props Props_Cartesian)
    (@fork Props Props_Cartesian).

Definition props_proset_closed : @Closed (Proset impl_PreOrder) props_proset_cartesian :=
  @thin_closed_of_transposition _ props_proset_cartesian (proset_thin impl_PreOrder)
    (@exponent_obj Props Props_Cartesian Props_Closed)
    (@curry Props Props_Cartesian Props_Closed)
    (@uncurry Props Props_Cartesian Props_Closed).

Definition props_weak_meet_quantale : WeakMeetQuantale impl_PreOrder :=
  weak_meet_quantale_of_cartesian_closed props_proset_terminal props_proset_cartesian
    props_proset_closed props_all_joins.

(** Conjunction satisfies its unit, associativity and symmetry laws up to
    mutual entailment. Propositional extensionality suffices to read them
    as the strict equalities required by [Quantale]. *)
Section Strict.
  Context (ext : ∀ p q : Prop, (p <-> q) → p = q).

  Definition props_quantale : Quantale impl_PreOrder :=
    quantale_of_cartesian_closed props_proset_terminal props_proset_cartesian
      props_proset_closed (snd (Proset_Skeletal_iff_Antisymmetric impl_PreOrder)
        (fun p q f g => ext p q (conj f g))) props_all_joins.

  Definition props_quantale_meet : QuantaleMeet props_quantale :=
    cartesian_meet_tensor props_proset_terminal props_proset_cartesian.
End Strict.
