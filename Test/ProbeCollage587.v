Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Adjunction.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Instance.Sets.
Require Import Category.Functor.Hom.
Require Import Category.Functor.Representable.
Require Import Category.Structure.Limit.Initial.
Require Import Category.Construction.Collage.

Section Sizes.
Universes h o s.
Constraint h < o, o < s.
Context {C : Category@{o h h}} (K : C ⟶ Sets@{h s}).
Definition collage_sizes : Category@{o h h} := Collage K.
Definition criterion_sizes := collage_representable_iff K.
Example incl_full : Full (collage_incl K) := _.
Example incl_faithful : Faithful (collage_incl K) := _.
End Sizes.

(* At Hom(bool,−), arrows from the new point to bool are endomaps of
   bool. The two constant maps distinguish both the arrows and the order
   of composition. *)
Definition Kbool := fobj[Curried_Hom Sets] bool_set.
Local Abbreviation J := (collage_incl Kbool).
Local Abbreviation E := (Collage Kbool).
Local Abbreviation p := (collage_point Kbool).

Definition const_bool (b : bool) : bool_set ~{Sets}~> bool_set.
Proof. exists (fun _ => b); intros x y _; reflexivity. Defined.

Definition old_map (b : bool) : J bool_set ~{E}~> J bool_set := const_bool b.
Definition new_map (b : bool) : p ~{E}~> J bool_set := const_bool b.
Example no_return (f : J bool_set ~{E}~> p) : False := f.
Example point_loop (f : p ~{E}~> p) : f ≈ id[p].
Proof. destruct f; reflexivity. Qed.

Example mixed_action (b : bool) : old_map b ∘ new_map (negb b) ≈ new_map b.
Proof. intro x; reflexivity. Qed.
Example mixed_separates : old_map true ∘ new_map false ≈ new_map false → False.
Proof. intro H; discriminate (H true). Qed.

Definition bool_left := fst (collage_representable_iff Kbool) (Hom_Representable bool_set).
Example bool_left_at_point : (`1 bool_left) p = bool_set := eq_refl.
Definition bool_back := snd (collage_representable_iff Kbool) bool_left.
Example bool_back_obj : @repr_obj _ Kbool bool_back = bool_set := eq_refl.
Example bool_back_map (b : bool) :
  transform (from (@represented _ Kbool bool_back)) bool_set (const_bool b) ≈ const_bool b.
Proof.
  symmetry. apply (snd (@adj_univ Sets E (`1 bool_left) J (`2 bool_left)
    p bool_set (const_bool b) (new_map b))).
  intro z; reflexivity.
Qed.
