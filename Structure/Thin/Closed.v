Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Instance.Sets.
Require Import Category.Structure.Cartesian.
Require Import Category.Structure.Cartesian.Closed.
Require Import Category.Structure.Thin.

(** * Exponentials in a thin category

    Awodey, Category Theory, §6.3, after Definition 6.7.  To exhibit an
    exponential it suffices to give the two directions of transposition.
    They need not be supplied with inverse, congruence or beta laws: each
    such law compares two parallel arrows.  In particular evaluation is the
    backward direction applied to the identity, as in [Closed] itself. *)
Definition thin_closed_of_transposition {C : Category} {P : @Cartesian C}
  (T : Thin C) (E : C → C → C)
  (forth : ∀ x y z : C, (x × y ~> z) → (x ~> E y z))
  (back : ∀ x y z : C, (x ~> E y z) → (x × y ~> z)) : @Closed C P.
Proof.
  unshelve refine {| exponent_obj := E; exp_iso := _ |}.
  - intros x y z. unshelve refine (@Build_Isomorphism Sets _ _ _ _ _ _).
    + unshelve refine {| morphism := forth x y z |}; intros f g _; apply T.
    + unshelve refine {| morphism := back x y z |}; intros f g _; apply T.
    + intro f; apply T.
    + intro f; apply T.
  - intros; apply T.
Defined.
