Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Functor.Bifunctor.
Require Import Category.Functor.Opposite.
Require Import Category.Structure.Monoidal.
Require Import Category.Construction.Opposite.
Require Import Category.Construction.Opposite.Monoidal.
Require Import Category.Functor.Structure.Monoidal.

Generalizable All Variables.

(** * Oplax monoidal functors

    nLab: https://ncatlab.org/nlab/show/oplax+monoidal+functor

    An oplax (opmonoidal, colax) monoidal functor reverses both comparisons
    of a lax one: [F (x ⨂ y) ~> F x ⨂ F y] and [F I ~> I]. Following the
    library's duality discipline, it is a lax monoidal functor between the
    opposite monoidal categories ([Monoidal_op]), not a second class. The
    covariant accessors and laws below are read off that definition. *)

Section Oplax.
Context {C D : Category} `{MC : @Monoidal C} `{MD : @Monoidal D}.

Definition OplaxMonoidalFunctor (F : C ⟶ D) : Type :=
  @LaxMonoidalFunctor (C^op) (D^op) (@Monoidal_op C MC) (@Monoidal_op D MD)
                      (F^op).

Context {F : C ⟶ D} (O : OplaxMonoidalFunctor F).

Definition oplax_pure : F I ~{D}~> I := @lax_pure _ _ _ _ _ O.

Definition oplax_ap {x y : C} : F (x ⨂ y) ~{D}~> F x ⨂ F y :=
  @lax_ap _ _ _ _ _ O x y.

Lemma oplax_ap_natural {x y z w : C} (f : x ~> z) (g : y ~> w) :
  bimap (fmap[F] f) (fmap[F] g) ∘ oplax_ap ≈ oplax_ap ∘ fmap[F] (bimap f g).
Proof.
  symmetry.
  exact (naturality[@ap_functor_nat _ _ _ _ _ O] (z, w) (x, y) (f, g)).
Qed.

Lemma oplax_unit_left {x : C} :
  from (@unit_left D MD (F x))
    ≈ bimap oplax_pure id ∘ oplax_ap ∘ fmap[F] (from (@unit_left C MC x)).
Proof.
  pose proof (@lax_monoidal_unit_left _ _ _ _ _ O x) as X.
  rewrite <- comp_assoc. exact X.
Qed.

Lemma oplax_unit_right {x : C} :
  from (@unit_right D MD (F x))
    ≈ bimap id oplax_pure ∘ oplax_ap ∘ fmap[F] (from (@unit_right C MC x)).
Proof.
  pose proof (@lax_monoidal_unit_right _ _ _ _ _ O x) as X.
  rewrite <- comp_assoc. exact X.
Qed.

Lemma oplax_assoc {x y z : C} :
  bimap oplax_ap id ∘ oplax_ap ∘ fmap[F] (from (@tensor_assoc C MC x y z))
    ≈ from (@tensor_assoc D MD (F x) (F y) (F z)) ∘ bimap id oplax_ap ∘ oplax_ap.
Proof.
  pose proof (@lax_monoidal_assoc _ _ _ _ _ O x y z) as X.
  rewrite <- !comp_assoc. exact X.
Qed.
End Oplax.
