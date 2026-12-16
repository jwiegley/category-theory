Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Construction.Product.
Require Import Category.Construction.Opposite.
Require Import Category.Construction.Elements.
Require Import Category.Functor.Hom.

(** * Twisted arrows (Mac Lane §IX.6 Exercise 3; Riehl §2.4.vii)

    Use the covariant category of elements on [C^op ∏ C]. Unlike
    [Arrow], which is covariant in both legs, the domain leg goes
    backwards. [Fact f] instead fixes one
    arrow and varies its factorizations. It is not what one obtains by
    fixing endpoints here: over an identity pair a twisted square just
    witnesses equivalence of the two parallel arrows. *)
Definition TwistedArrow (C : Category) : Category := Elements (Hom C).
Definition twisted_projection (C : Category) : TwistedArrow C ⟶ C^op ∏ C :=
  Elements_proj (Hom C).

Section Squares.
Context {C : Category}.
Definition twisted_object {x y : C} (f : x ~> y) : TwistedArrow C := ((x,y);f).
Definition twisted_arrow (a : TwistedArrow C) : fst (`1 a) ~{C}~> snd (`1 a) := `2 a.

Lemma twisted_object_eta (a : TwistedArrow C) : twisted_object (twisted_arrow a) = a.
Proof. destruct a as [[x y] f]; reflexivity. Qed.

Definition twisted_square {x y z w : C} {f : x ~> y} {g : z ~> w}
  (u : z ~> x) (v : y ~> w) (e : v ∘ f ∘ u ≈ g) :
  twisted_object f ~{TwistedArrow C}~> twisted_object g := ((op u,v);e).

Lemma twisted_commutes {a b : TwistedArrow C} (p : a ~> b) :
  snd (fmap[twisted_projection C] p) ∘ twisted_arrow a ∘
  fst (fmap[twisted_projection C] p) ≈ twisted_arrow b.
Proof. exact (`2 p). Qed.

Lemma twisted_square_eta {x y z w : C} {f : x ~> y} {g : z ~> w}
  (p : twisted_object f ~{TwistedArrow C}~> twisted_object g) :
  twisted_square (f:=f) (g:=g) (fst (`1 p)) (snd (`1 p)) (twisted_commutes p) ≈ p.
Proof. split; reflexivity. Qed.

Definition twisted_source {x y : C} (f : x ~> y) :
  twisted_object (id[x]) ~{TwistedArrow C}~> twisted_object f.
Proof. refine (twisted_square id f _); rewrite !id_right; reflexivity. Defined.

Definition twisted_target {x y : C} (f : x ~> y) :
  twisted_object (id[y]) ~{TwistedArrow C}~> twisted_object f.
Proof. refine (twisted_square f id _); rewrite !id_left; reflexivity. Defined.
End Squares.
