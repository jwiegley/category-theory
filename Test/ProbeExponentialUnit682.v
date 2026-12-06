Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Theory.Adjunction.
Require Import Category.Construction.Opposite.
Require Import Category.Structure.Terminal.
Require Import Category.Structure.Cartesian.
Require Import Category.Structure.Cartesian.Closed.
Require Import Category.Structure.Cartesian.Closed.Adjunction.
Require Import Category.Structure.Cartesian.Closed.Natural.
Require Import Category.Structure.Cartesian.Closed.Points.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Cartesian.
Require Import Category.Instance.Sets.Cartesian.Closed.
Require Import Category.Instance.Sets.Cartesian.Closed.Adjunction.
Require Import Category.Instance.AST Category.Tools.Represented.

Section Unit.
Context {C : Category} `{@Cartesian C} `{@Closed C _}.
Context (b x y : C).

Example p682_unit : @unit _ _ _ _ (Curry_Adjunction b) x ≈ exp_unit.
Proof. apply curry_adj_unit. Qed.

Example p682_transpose (f : x × b ~> y) :
  fmap[Exp_Functor b] f ∘ exp_unit ≈ curry f.
Proof. symmetry; apply curry_via_unit. Qed.

Example p682_triangle_product :
  eval ∘ fmap[Prod_Functor b] (@exp_unit C _ _ x b) ≈ id.
Proof. apply curry_adj_triangle_left. Qed.

Example p682_triangle_exp :
  fmap[Exp_Functor b] (@eval C _ _ b y) ∘ exp_unit ≈ id.
Proof. rewrite <- curry_eval_fmap; apply curry_adj_triangle_right. Qed.
End Unit.

Section Points.
Context {C : Category} `{@Cartesian C} `{@Closed C _} `{@Terminal C}.
Context {x x' y y' : C}.

Example p682_encode_decode (p : 1 ~> y^x) :
  to (exp_global_points x y) (from (exp_global_points x y) p) ≈ p.
Proof. exact (iso_to_from (exp_global_points x y) p). Qed.

Example p682_decode_encode (f : x ~> y) :
  from (exp_global_points x y) (to (exp_global_points x y) f) ≈ f.
Proof. exact (iso_from_to (exp_global_points x y) f). Qed.

(* Use naturality of the bundled transformations, with independent changes
   of source and target; the components compute to the two pointwise maps. *)
Example p682_encode_natural (u : x' ~> x) (v : y ~> y') (f : x ~> y) :
  ihom u v ∘ to (exp_global_points x y) f
    ≈ to (exp_global_points x' y') (v ∘ f ∘ u).
Proof.
  exact (naturality (to (@exp_global_points_natural C _ _ _))
           (x, y) (x', y') (op u, v) f).
Qed.

Example p682_decode_natural (u : x' ~> x) (v : y ~> y') (p : 1 ~> y^x) :
  v ∘ from (exp_global_points x y) p ∘ u
    ≈ from (exp_global_points x' y') (ihom u v ∘ p).
Proof.
  exact (naturality (from (@exp_global_points_natural C _ _ _))
           (x, y) (x', y') (op u, v) p).
Qed.
End Points.

(* Unequal inputs distinguish the ordered pair from its reversal. *)
Example p682_sets_pair :
  @equiv _ (is_setoid (NatSet × NatSet))
    (@exp_unit Sets _ _ NatSet NatSet 2%nat 5%nat) (2%nat, 5%nat).
Proof. apply Sets_exp_unit_apply. Qed.

Example p682_sets_name (f : NatSet ~{Sets}~> NatSet) (n : nat) :
  to (exp_global_points NatSet NatSet) f ttt n = f n.
Proof. reflexivity. Qed.

Example p682_sets_unname (p : 1 ~{Sets}~> NatSet^NatSet) (n : nat) :
  from (exp_global_points NatSet NatSet) p n = p ttt n.
Proof. reflexivity. Qed.

(* Repr provides values as global points in AST, not an interpretation of
   arbitrary Coq functions as AST arrows. Here f is an actual AST arrow. *)
Example p682_represented_apply {A B : Type} `{Represented.Repr A} `{Represented.Repr B}
    (f : Represented.repr A ~{AST.AST}~> Represented.repr B) (a : A) :
  eval ∘ (to (exp_global_points (C := AST.AST) _ _) f △ Represented.convert a)
    ≈ f ∘ Represented.convert a.
Proof. apply exp_global_points_apply. Qed.
