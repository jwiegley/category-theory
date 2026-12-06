Require Import Category.Lib.
Require Import Category.Instance.Sets.Classifier.
Require Import Category.Structure.Lattice.

(** Like [SetoidObject], [SetoidLattice] is not cumulative.  Re-read a
    lattice at a larger universe without changing any of its operations
    or laws.  In particular a small lattice can then be used alongside the
    lattice of all Prop-valued predicates, whose carrier lies above [Set]. *)
Definition SetoidLattice_Lift@{u v} (L : SetoidLattice@{u u u}) : SetoidLattice@{v v v} := {|
  sl_setoid := Setoid_Lift@{u v} (sl_setoid L);
  sl_bot := sl_bot L; sl_join := sl_join L;
  sl_top := sl_top L; sl_meet := sl_meet L;
  sl_join_respects := fun x x' h y y' k => sl_join_respects L x x' h y y' k;
  sl_meet_respects := fun x x' h y y' k => sl_meet_respects L x x' h y y' k;
  sl_join_assoc := sl_join_assoc L; sl_join_comm := sl_join_comm L;
  sl_join_bot_l := sl_join_bot_l L;
  sl_meet_assoc := sl_meet_assoc L; sl_meet_comm := sl_meet_comm L;
  sl_meet_top_l := sl_meet_top_l L;
  sl_absorb_meet := sl_absorb_meet L; sl_absorb_join := sl_absorb_join L
|}.
