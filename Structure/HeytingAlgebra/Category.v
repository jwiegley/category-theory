Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Instance.Sets.
Require Import Category.Structure.Lattice.
Require Export Category.Structure.Lattice.Category.
Require Import Category.Structure.Cartesian.Closed.
Require Import Category.Structure.Thin.Closed.
Require Import Category.Structure.HeytingAlgebra.

(** * A Heyting algebra regarded as a category

    Its chosen terminal object, initial object, products and coproducts
    come from the bounded lattice.  Implication supplies the remaining
    structure: the exponential.  There is no new categorical bundle. *)
#[export] Instance HeytingAlgebra_BiCCC (H : HeytingAlgebra) :
  @Closed (LatticeCategory H) (Lattice_Cartesian H) :=
  thin_closed_of_transposition (lattice_category_thin H)
    (hey_impl H) (hey_curry H) (hey_uncurry H).
