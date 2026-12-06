Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Construction.Opposite.
Require Import Category.Construction.Product.
Require Import Category.Functor.Hom.
Require Import Category.Functor.Hom.Internal.
Require Import Category.Instance.Fun.
Require Import Category.Instance.Sets.
Require Import Category.Structure.Terminal.
Require Import Category.Structure.Cartesian.
Require Import Category.Structure.Cartesian.Closed.
Require Import Category.Structure.Cartesian.Closed.Natural.

(** Awodey, *Category Theory* (September 2005), §6.6 Exercise 3:
    arrows [x ~> y] are the global elements of [y^x]. *)

Section Points.
Context {C : Category} `{@Cartesian C} `{@Closed C _} `{@Terminal C}.

(* Precompose with the left unitor before transposing:
   C(x,y) ≅ C(1 × x,y) ≅ C(1,y^x). Both isomorphisms act on hom-setoids. *)
Definition exp_global_points (x y : C) : (x ~> y) ≊ (1 ~> y^x) :=
  iso_compose exp_iso
    (fobj_iso [Hom ─, y] x (1 × x) (Isomorphism_Opposite (iso_sym prod_one_l))).

Lemma exp_global_points_to {x y : C} (f : x ~> y) :
  to (exp_global_points x y) f ≈ curry (f ∘ exr).
Proof. reflexivity. Qed.

Lemma exp_global_points_from {x y : C} (p : 1 ~> y^x) :
  from (exp_global_points x y) p ≈ uncurry p ∘ (one △ id).
Proof. reflexivity. Qed.

(* Applying the name of an arrow to a global element applies the arrow. *)
Lemma exp_global_points_apply {x y : C} (f : x ~> y) (a : 1 ~> x) :
  eval ∘ (to (exp_global_points x y) f △ a) ≈ f ∘ a.
Proof.
  transitivity ((f ∘ exr) ∘ (id △ a)).
  - rewrite <- (eval_curry (f ∘ exr) id a), id_right, exp_global_points_to.
    reflexivity.
  - now rewrite <- comp_assoc, exr_fork.
Qed.

(* Changing both endpoints of an arrow acts on its name by the internal hom:
   precompose by u in the exponent and postcompose by v in the base. *)
Lemma exp_global_points_square {x x' y y' : C}
    (u : x' ~> x) (v : y ~> y') (f : x ~> y) :
  ihom u v ∘ to (exp_global_points x y) f
    ≈ to (exp_global_points x' y') (v ∘ f ∘ u).
Proof.
  rewrite !exp_global_points_to, ihom_curry.
  apply curry_respects.
  unfold second; rewrite <- !comp_assoc, exr_fork; reflexivity.
Qed.

Definition exp_global_points_natural :
  @Isomorphism ([C^op ∏ C, Sets]) (Hom C) ([Hom (1 : C), ─] ◯ InternalHomFunctor C).
Proof.
  refine (NaturalIso_of_pointwise (F := Hom C) (G := [Hom (1 : C), ─] ◯ InternalHomFunctor C)
            (fun p => exp_global_points (opobj (fst p)) (snd p)) _).
  intros [x y] [x' y'] [u v] f.
  exact (exp_global_points_square (oparr u) v f).
Defined.

End Points.
