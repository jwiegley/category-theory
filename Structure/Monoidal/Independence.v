Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Functor.Bifunctor.
Require Import Category.Construction.Product.
Require Import Category.Structure.Monoidal.
Require Import Category.Construction.Deloop.

(** Mac Lane, Categories for the Working Mathematician, §VII.1,
    Exercise 6. Keep the bifunctor and all six naturality laws of
    [Monoidal], but ask for the two coherence diagrams separately.
    This is not [Premonoidal], which weakens bifunctoriality. *)
Section Coherence.
Context {C : Category}.

Local Reserved Infix "⊛" (at level 30, right associativity).
Record MonoidalData := {
  data_I : C;                        (* unit_obj *)
  data_tensor : C ∏ C ⟶ C where "x ⊛ y" := (data_tensor (x, y));

  data_unit_left  {x} : data_I ⊛ x ≅ x;  (* lambda *)
  data_unit_right {x} : x ⊛ data_I ≅ x;  (* rho *)

  data_tensor_assoc {x y z} : (x ⊛ y) ⊛ z ≅ x ⊛ (y ⊛ z);  (* alpha *)

  (* alpha, lambda and rho are all natural isomorphisms. *)

  data_to_unit_left_natural {x y} (g : x ~> y) :
    g ∘ data_unit_left << data_I ⊛ x ~~> y >> data_unit_left ∘ bimap id g;
  data_from_unit_left_natural {x y} (g : x ~> y) :
    bimap id g ∘ data_unit_left⁻¹ << x ~~> data_I ⊛ y >> data_unit_left⁻¹ ∘ g;

  data_to_unit_right_natural {x y} (g : x ~> y) :
    g ∘ data_unit_right << x ⊛ data_I ~~> y >> data_unit_right ∘ bimap g id;
  data_from_unit_right_natural {x y} (g : x ~> y) :
    bimap g id ∘ data_unit_right⁻¹ << x ~~> y ⊛ data_I >> data_unit_right⁻¹ ∘ g;

  data_to_tensor_assoc_natural
    {x y z w v u} (g : x ~> y) (h : z ~> w) (i : v ~> u) :
    bimap g (bimap h i) ∘ data_tensor_assoc
      << (x ⊛ z) ⊛ v ~~> y ⊛ w ⊛ u >>
    data_tensor_assoc ∘ bimap (bimap g h) i;

  data_from_tensor_assoc_natural
    {x y z w v u} (g : x ~> y) (h : z ~> w) (i : v ~> u) :
    bimap (bimap g h) i ∘ data_tensor_assoc⁻¹
      << x ⊛ z ⊛ v ~~> (y ⊛ w) ⊛ u >>
    data_tensor_assoc⁻¹ ∘ bimap g (bimap h i)
}.

Context (M : MonoidalData).
Local Notation "x ⊛ y" := (data_tensor M (x, y)).

Definition TriangleLaw : Type := ∀ x y : C,
  bimap (data_unit_right M) id
    << (x ⊛ data_I M) ⊛ y ~~> x ⊛ y >>
  bimap id (data_unit_left M) ∘ data_tensor_assoc M.

Definition PentagonLaw : Type := ∀ x y z w : C,
  bimap id (data_tensor_assoc M) ∘ data_tensor_assoc M ∘ bimap (data_tensor_assoc M) id
    << ((x ⊛ y) ⊛ z) ⊛ w ~~> x ⊛ (y ⊛ (z ⊛ w)) >>
  data_tensor_assoc M ∘ data_tensor_assoc M.

(** The existing constructor checks that neither diagram nor any
    naturality obligation has been weakened. *)
Definition coherent_monoidal (T : TriangleLaw) (P : PentagonLaw) : @Monoidal C :=
  @Build_Monoidal C
    (@data_I M)
    (@data_tensor M)
    (@data_unit_left M)
    (@data_unit_right M)
    (@data_tensor_assoc M)
    (@data_to_unit_left_natural M)
    (@data_from_unit_left_natural M)
    (@data_to_unit_right_natural M)
    (@data_from_unit_right_natural M)
    (@data_to_tensor_assoc_natural M)
    (@data_from_tensor_assoc_natural M) T P.
End Coherence.

(** On the one-object category of Z/2, tensor and composition are both
    addition. Commutativity gives interchange, and every arrow is its own
    inverse. The three structural isomorphisms may be chosen independently. *)
Local Abbreviation B := (Deloop Bool_Xor_Grp).

#[local] Obligation Tactic := idtac.
Program Definition xor_tensor : B ∏ B ⟶ B := {|
  fobj := fun _ => ttt;
  fmap := fun _ _ f => xorb (fst f) (snd f)
|}.
Next Obligation.
  intros x y [a b] [c d] [H K]. simpl in *. now subst.
Qed.
Next Obligation. intros; reflexivity. Qed.
Next Obligation.
  intros x y z [a b] [c d]. destruct a, b, c, d; reflexivity.
Qed.

Program Definition xor_data (l r a : bool) : @MonoidalData B := {|
  data_I := ttt;
  data_tensor := xor_tensor;
  data_unit_left := fun x => Deloop_group_iso Bool_Xor_Grp ttt x l;
  data_unit_right := fun x => Deloop_group_iso Bool_Xor_Grp ttt x r;
  data_tensor_assoc := fun _ _ _ => Deloop_group_iso Bool_Xor_Grp ttt ttt a
|}.
Next Obligation. intros l r a x y g; destruct l, g; reflexivity. Qed.
Next Obligation. intros l r a x y g; destruct l, g; reflexivity. Qed.
Next Obligation. intros l r a x y g; destruct r, g; reflexivity. Qed.
Next Obligation. intros l r a x y g; destruct r, g; reflexivity. Qed.
Next Obligation.
  intros l r a x y z w v u g h i; destruct a, g, h, i; reflexivity.
Qed.
Next Obligation.
  intros l r a x y z w v u g h i; destruct a, g, h, i; reflexivity.
Qed.

(** With structural arrows l, r and a, the triangle says r ≈ l + a
    and the pentagon says 3a ≈ 2a in Z/2. *)
Definition pentagon_only := xor_data false true false.
Definition triangle_only := xor_data false true true.

Lemma pentagon_only_holds : PentagonLaw pentagon_only.
Proof. intros x y z w; reflexivity. Qed.

Lemma pentagon_only_not_triangle : TriangleLaw pentagon_only → False.
Proof. intro H. specialize (H ttt ttt). discriminate. Qed.

Lemma triangle_only_holds : TriangleLaw triangle_only.
Proof. intros x y; reflexivity. Qed.

Lemma triangle_only_not_pentagon : PentagonLaw triangle_only → False.
Proof. intro H. specialize (H ttt ttt ttt ttt). discriminate. Qed.
