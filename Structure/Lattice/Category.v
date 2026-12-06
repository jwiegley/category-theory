Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Instance.Sets.
Require Import Category.Structure.Lattice.
Require Import Category.Structure.Lattice.Order.
Require Import Category.Structure.Thin.
Require Import Category.Structure.Terminal.
Require Import Category.Structure.Initial.
Require Import Category.Structure.Cartesian.
Require Import Category.Structure.Cocartesian.

(** * A bounded setoid lattice as a thin category

    An arrow is the actual evidence for the lattice inequality, not its
    propositional truncation.  [Proset] takes a Prop-valued relation; using
    it here would lose the Type-valued witness needed to transpose an arrow.
    Thinness identifies parallel witnesses, not the elements of the lattice. *)
Section LatticeCategory.
Universes o p q.
Context (L : SetoidLattice@{o p q}).

Program Definition LatticeCategory : Category@{o p p} := {|
  obj := carrier L;
  hom := lattice_le L;
  homset := fun _ _ => {| equiv := fun _ _ => True |};
  id := lattice_le_refl L;
  compose := fun x y z g f => lattice_le_trans L x y z f g
|}.

Lemma lattice_category_thin : Thin LatticeCategory.
Proof. intros x y f g; exact I. Qed.

#[export] Program Instance Lattice_Terminal : @Terminal LatticeCategory := {|
  terminal_obj := sl_top L;
  one := lattice_le_top L
|}.

#[export] Program Instance Lattice_Initial : @Initial LatticeCategory := {|
  terminal_obj := sl_bot L;
  one := lattice_bot_le L
|}.

#[export] Program Instance Lattice_Cartesian : @Cartesian LatticeCategory := {|
  product_obj := sl_meet L;
  fork := lattice_pair L;
  exl := lattice_meet_l L;
  exr := lattice_meet_r L
|}.

#[export] Program Instance Lattice_Cocartesian : @Cocartesian LatticeCategory := {|
  product_obj := sl_join L;
  fork := fun z x y => lattice_merge L x y z;
  exl := lattice_join_l L;
  exr := lattice_join_r L
|}.

(** Object isomorphism recovers precisely the given lattice equivalence. *)
Lemma lattice_object_equiv_iso (x y : carrier L) : x ≈ y ↔ x ≅[LatticeCategory] y.
Proof.
  split.
  - intro e; apply (thin_iso lattice_category_thin); apply lattice_le_of_equiv;
      [exact e|now symmetry].
  - intro i; apply lattice_le_antisym; [exact (to i)|exact (from i)].
Defined.
End LatticeCategory.
