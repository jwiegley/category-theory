Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Instance.Discrete.
Require Import Category.Instance.Fun.
Require Import Category.Instance.Fun.Cartesian.
Require Import Category.Instance.Fun.Terminal.
Require Import Category.Instance.Proset.Closure.
Require Import Category.Instance.Two.
Require Import Category.Instance.Two.Monoidal.
Require Import Category.Instance.Two.Closed.
Require Import Category.Structure.Terminal.
Require Import Category.Structure.Cartesian.
Require Import Category.Structure.Terminal.
Require Import Category.Structure.Cartesian.Closed.
Require Import Category.Structure.Thin.
Require Import Category.Structure.Thin.Closed.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Powerset.
Require Import Category.Instance.Powerset.
Require Import Category.Instance.Powerset.BooleanAlgebra.
Require Import Category.Instance.Powerset.Closed.

(** * Two-valued predicates (Riehl, Example 4.5.1 and Exercise 4.5.i;
    Example 4.6.1 and Exercise 4.6.i in the author's online text)

    Over a discrete set [X], any assignment of truth values extends to a
    functor into the walking arrow. The exponential is pointwise here:
    discreteness lets us form its object as a functor, and thinness lets us
    assemble the component transposes. No such claim is made for arbitrary
    diagram shapes. *)
Section Predicates.
Context (X : Type).
Local Abbreviation Pred := ([DiscreteCat X, _2]).
Local Abbreviation products := (Functor_Category_Cartesian (DiscreteCat X) _2 Two_Cartesian).

#[export] Instance Two_predicates_Closed : @Closed Pred products.
Proof.
  refine (thin_closed_of_transposition (P := products) (@Thin_Fun (DiscreteCat X) _2 (@Two_thin))
    (fun p q => @DiscreteCat_Functor X _2 (fun x => two_impl (p x) (q x))) _ _).
  - intros p q r f; refine (@thin_natural (DiscreteCat X) _2 (@Two_thin) _ _ (fun x => _)).
    exact (@curry _2 Two_Cartesian Two_Closed (p x) (q x) (r x) (transform f x)).
  - intros p q r f; refine (@thin_natural (DiscreteCat X) _2 (@Two_thin) _ _ (fun x => _)).
    exact (@uncurry _2 Two_Cartesian Two_Closed (p x) (q x) (r x) (transform f x)).
Defined.
End Predicates.

(** A truth table has a truth set. This comparison does not choose a truth
    table for every Prop-valued predicate. *)
Section TruthSets.
Universe o.
Context {X : Type@{o}}.
Local Abbreviation pts := (@Build_SetoidObject@{o o} X (eq_Setoid X)).
Local Abbreviation Pred := ([DiscreteCat X, _2]).
Local Abbreviation products := (Functor_Category_Cartesian (DiscreteCat X) _2 Two_Cartesian).

Definition two_truth_set (p : Pred) : carrier (Powerset_Prop_obj pts).
Proof.
  refine (@Build_SetoidMorphism X (eq_Setoid X) Prop (is_setoid Powerset_Prop_truth)
    (fun x => p x = TwoY) _).
  intros x y []; reflexivity.
Defined.

(** Pointwise entailment is exactly the existence of a transformation.
    Thinness of the target already identifies any two such transformations. *)
Definition two_truth_set_order (p q : Pred) :
  (p ~{Pred}~> q) ↔ subset_le (two_truth_set p) (two_truth_set q).
Proof.
  split.
  - intros f x; change (p x = TwoY → q x = TwoY).
    generalize (transform f x : TwoHom (p x) (q x)); intros g; destruct g; congruence.
  - intro h; refine (@thin_natural (DiscreteCat X) _2 (@Two_thin) _ _ (fun x => _)).
    specialize (h x); change (p x = TwoY → q x = TwoY) in h.
    destruct (p x), (q x); try constructor; discriminate (h eq_refl).
Defined.

Lemma two_truth_top :
  two_truth_set (@terminal_obj Pred (@Functor_Category_Terminal (DiscreteCat X) _2 Two_Terminal))
  ≈ @Powerset.subset_top pts.
Proof. intro x; change (TwoY = TwoY <-> @Powerset.subset_top pts x); rewrite subset_top_at; tauto. Qed.

Lemma two_product_exists (p q : Pred) :
  two_truth_set (@product_obj Pred products p q) ≈
  subset_exists_restrict (two_truth_set q) (two_truth_set p).
Proof.
  transitivity (Powerset.subset_meet (two_truth_set p) (two_truth_set q)); [|apply subset_meet_exists].
  intro x; change (two_meet (p x) (q x) = TwoY <->
    Powerset.subset_meet (two_truth_set p) (two_truth_set q) x).
  rewrite subset_meet_at; change (two_meet (p x) (q x) = TwoY <-> p x = TwoY /\ q x = TwoY).
  destruct (p x), (q x); simpl; intuition discriminate.
Qed.

Lemma two_exponent_forall (q r : Pred) :
  two_truth_set (@exponent_obj Pred products (Two_predicates_Closed X) q r) ≈
  subset_impl (two_truth_set q) (two_truth_set r).
Proof.
  intro x; change (two_impl (q x) (r x) = TwoY <-> subset_impl (two_truth_set q) (two_truth_set r) x).
  rewrite subset_impl_at; change (two_impl (q x) (r x) = TwoY <-> (q x = TwoY -> r x = TwoY)).
  destruct (q x), (r x); cbn; intuition discriminate.
Qed.
End TruthSets.
