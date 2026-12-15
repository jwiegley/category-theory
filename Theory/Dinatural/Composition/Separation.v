Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Construction.Product.
Require Import Category.Construction.Opposite.
Require Import Category.Functor.Opposite.
Require Import Category.Functor.Bifunctor.
Require Import Category.Structure.Coend.

(** * Separating the variables of a cowedge (Mac Lane §IX.4, Exercise 3)

    The two partial conditions are the same square with one component
    of the arrow held at the identity. The intermediate object on the
    diagonal is [(x,v)] for [(f,g) : (x,u) → (y,v)]. *)
Section Squares.
Context {I B : Category} {S : I^op ∏ I ⟶ B}.
Context {b : B} (β : ∀ p : I, S (p,p) ~> b).

Definition cowedge_square {p q : I} (f : p ~> q) :=
  β p ∘ bimap[S] (op f) id ≈ β q ∘ bimap[S] id f.

Lemma cowedge_square_comp {p q r : I} (g : q ~> r) (f : p ~> q) :
  cowedge_square f → cowedge_square g → cowedge_square (g ∘ f).
Proof.
  unfold cowedge_square; intros hf hg.
  rewrite (bimap_comp_id_right (F:=S) (op f) (op g)),
          (bimap_comp_id_left (F:=S) g f).
  rewrite !comp_assoc, hf, <- !comp_assoc.
  rewrite (bimap_id_left_right (F:=S) f (op g)),
          <- (bimap_id_right_left (F:=S) (op g) f).
  rewrite !comp_assoc, hg; reflexivity.
Qed.

Lemma cowedge_square_transport {p q : I} (f g : p ~> q) :
  f ≈ g → cowedge_square f → cowedge_square g.
Proof.
  intros e h; unfold cowedge_square in *.
  etransitivity; [|etransitivity; [exact h|]].
  - apply compose_respects; [reflexivity|].
    unfold bimap; apply fmap_respects; split; [symmetry; exact e|reflexivity].
  - apply compose_respects; [reflexivity|].
    unfold bimap; apply fmap_respects; split; [reflexivity|exact e].
Qed.

End Squares.

Section Separate.
Context {C D B : Category} {S : (C ∏ D)^op ∏ (C ∏ D) ⟶ B}.
Context {b : B} (β : ∀ p : C ∏ D, S (p,p) ~> b).

Theorem cowedge_separate : Cowedge_cond S b β ↔
  ((∀ (u : D) (x y : C) (f : x ~> y), cowedge_square (S:=S) β (p:=(x,u)) (q:=(y,u)) (f,id)) *
   (∀ (x : C) (u v : D) (g : u ~> v), cowedge_square (S:=S) β (p:=(x,u)) (q:=(x,v)) (id,g))).
Proof.
  split.
  - intro h; split; intros; apply h.
  - intros [first second] [x u] [y v] [f g].
    pose proof (cowedge_square_comp (S:=S) β (p:=(x,u)) (q:=(x,v)) (r:=(y,v))
      (f,id) (id,g) (second x u v g) (first v x y f)) as h.
    assert (e : @compose (C ∏ D) (x,u) (x,v) (y,v) (f,id) (id,g) ≈ (f,g)).
    { split; [apply id_right|apply id_left]. }
    exact (cowedge_square_transport (S:=S) β _ _ e h).
Qed.
End Separate.

(** Dual statement: a wedge is a cowedge in the opposite categories.
    The order of the two objects reverses along with the arrow. *)
Section Dual.
Context {C D B : Category} {S : (C ∏ D)^op ∏ (C ∏ D) ⟶ B}.
Context {b : B} (α : ∀ p : C ∏ D, b ~> S (p,p)).

Definition wedge_square {p q : C ∏ D} (f : p ~> q) :=
  bimap[S] (op f) id ∘ α q ≈ bimap[S] id f ∘ α p.

Theorem wedge_separate :
  (∀ (p q : C ∏ D) (f : p ~> q), wedge_square f) ↔
  ((∀ (u : D) (x y : C) (f : x ~> y), wedge_square (p:=(x,u)) (q:=(y,u)) (f,id)) *
   (∀ (x : C) (u v : D) (g : u ~> v), wedge_square (p:=(x,u)) (q:=(x,v)) (id,g))).
Proof.
  split.
  - intro h; split; intros; apply h.
  - intros [first second] p q f.
    exact (snd (@cowedge_separate (C^op) (D^op) (B^op) (S^op) b α)
      (fun u x y g => first u y x g, fun x u v g => second x v u g) q p (op f)).
Qed.
End Dual.
