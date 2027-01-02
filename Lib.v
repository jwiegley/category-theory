(** * Project-wide settings and core library re-exports.

   Establishes the global flags inherited by every file that imports it
   (primitive projections, universe polymorphism, uniform inductive
   parameters, the "!" single-goal selector, [Default Proof Using "Type"],
   opaque [Program] obligations, no intuition negation unfolding, no
   universe minimization to [Set]) and re-exports the foundational
   datatypes.  The files it is itself built from cannot inherit them and
   make their own settings.  Importing this module is what puts a file under the
   library's universe-polymorphic, setoid-based regime. *)

#[export] Set Primitive Projections.
#[export] Set Universe Polymorphism.
#[export] Set Uniform Inductive Parameters.
#[export] Set Default Proof Using "Type".
#[export] Set Default Goal Selector "!".
#[export] Unset Transparent Obligations.
#[export] Unset Intuition Negation Unfolding.
#[export] Unset Universe Minimization ToSet.

Require Export Category.Lib.Datatypes.
