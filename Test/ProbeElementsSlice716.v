Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Theory.Equivalence.
Require Import Category.Construction.Opposite.
Require Import Category.Construction.Comma.
Require Import Category.Construction.Elements.
Require Import Category.Construction.Elements.Slice.
Require Import Category.Functor.Hom.
Require Import Category.Functor.Representable.
Require Import Category.Instance.One.
Require Import Category.Instance.Fun.
Require Import Category.Instance.Sets.

Section Presheaf.
Context {C : Category} (P : C^op ⟶ Sets).

(* The slice comparison names an element by restriction. On arrows its
   domain map is postcomposition, not a map constant at an identity. *)
Example p716_slice_component {c d : C} (x : P c) (g : d ~{C}~> c) :
  transform[`2 (`1 (fobj[elements_to_yoneda_slice P] ((c; x) : PElements P)))] d g
    ≈ fmap[P] g x.
Proof. reflexivity. Qed.

Example p716_slice_arrow {u v : PElements P} (h : u ~{PElements P}~> v)
  (d : C) (g : d ~{C}~> `1 u) :
  transform[`1 (`1 (@fmap _ _ (elements_to_yoneda_slice P) u v h))] d g
    ≈ `1 h ∘[C] g.
Proof. reflexivity. Qed.

Let K := elements_yoneda_comma_iso P.

Example p716_comma_inverse (c : C) (t : [Hom ─,c] ⟹ P) :
  `2 (fobj[from K] (((c, ttt); t) : YonedaComma P)) ≈ transform[t] c (@id C c).
Proof. reflexivity. Qed.

Example p716_comma_projection {u v : PElements P} (h : u ~{PElements P}~> v) :
  @fmap _ _ (comma_proj1 ◯ to K) u v h ≈ `1 h.
Proof. reflexivity. Qed.

Example p716_comma_roundtrip (c : C) (x : P c) :
  `2 (fobj[from K] (fobj[to K] ((c; x) : PElements P))) ≈ x.
Proof. exact (elements_id_cond P x). Qed.

(* Q is an arbitrary presheaf equipped with a representation; the inverse
   must use that representation even when Q is not a literal Yoneda image. *)
Context (Q : C^op ⟶ Sets) (R : PresheafRepresentable Q) (t : Q ⟹ P).
Let q : YonedaSlice P := ((Q; t); R).
Let recovered := fobj[@quasi_inverse _ _ _ (elements_yoneda_slice_equiv P)] q.

Example p716_representing_object : `1 recovered = @repr_obj _ _ R := eq_refl.

Example p716_represented_element :
  `2 recovered ≈ transform[t] (@repr_obj _ _ R)
    (transform[to (@represented _ _ R)] (@repr_obj _ _ R) (@id C (@repr_obj _ _ R))).
Proof. reflexivity. Qed.
End Presheaf.

Section Covariant.
Context {C : Category} (F : C ⟶ Sets).
Let K := covariant_elements_yoneda_comma_iso F.

Example p716_covariant_component {a b : C} (x : F a) (g : a ~{C}~> b) :
  transform[`2 (fobj[to K] ((a; x) : Elements F))] b g ≈ fmap[F] g x.
Proof. reflexivity. Qed.

(* h goes from u to v in Elements F but from v to u in the comma
   comparison. Its projection is that same arrow, now read in C^op. *)
Example p716_covariant_projection {u v : Elements F} (h : u ~{Elements F}~> v) :
  @fmap _ _ (comma_proj1 ◯ to K) v u h ≈ `1 h.
Proof. reflexivity. Qed.

Example p716_covariant_roundtrip (a : C) (x : F a) :
  `2 (fobj[from K] (fobj[to K] ((a; x) : Elements F))) ≈ x.
Proof. exact (elements_id_cond F x). Qed.
End Covariant.
