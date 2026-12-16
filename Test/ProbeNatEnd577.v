Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Theory.Shapes.
Require Import Category.Functor.Hom.
Require Import Category.Instance.Fun.
Require Import Category.Instance.Two.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.End.
Require Import Category.Structure.Limit.FromProducts.
Require Import Category.Structure.Equalizer.Fork.
Require Import Category.Theory.Coend.Yoneda.
Require Import Category.Structure.End.Nat.

(** The transformations form the equalizer itself, and compare to the
    compatible-family end, even when the target is not small. *)
Section Sizes.
Universes o h d.
Constraint o < h.
Constraint h < d.
Context {J : Category@{o h h}} {C : Category@{d h h}} (F G : J ⟶ C).

Example large_target_end : [[[J,C]]](F,G) ≅[Sets] Sets_End_obj (NatHom F G) :=
  Nat_is_end F G.
Example large_target_equalizer :
  IsEqualizer (Nat_post F G) (Nat_pre F G) ([[[J,C]]](F,G)) (Nat_components F G) :=
  Nat_equalizer F G.

Example same_components (t : F ⟹ G) (x : J) :
  Nat_components F G t x ≈ end_projection (NatHom F G) x (to large_target_end t).
Proof. reflexivity. Qed.
End Sizes.

(** The inverse of the representable comparison is the usual action
    on an element, not merely an unspecified inverse isomorphism. *)
Section YonedaComponents.
Context {C : Category} (F : C ⟶ Sets) (c x : C) (k : c ~> x).
Example yoneda_inverse_at (b : F c) :
  transform[from (Nat_yoneda F c) b] x k ≈ fmap[F] k b.
Proof. reflexivity. Qed.
End YonedaComponents.

(** Two functors with identical objects and different arrow actions.
    The identity tuple violates naturality at the nonidentity arrow. *)
Local Abbreviation F := (Walk pick_true).
Local Abbreviation G := (Walk pick_false).
Local Abbreviation a := (@mk_arrow _2 TwoX TwoY TwoXY).

Definition identity_tuple : carrier (Nat_objects F G).
Proof. intros x; destruct x; exact id. Defined.

Example post_selects_false : Nat_post F G identity_tuple a ttt ≈ false.
Proof. reflexivity. Qed.
Example pre_selects_true : Nat_pre F G identity_tuple a ttt ≈ true.
Proof. reflexivity. Qed.
Example not_natural : @equiv _ (Nat_arrows F G)
  (Nat_post F G identity_tuple) (Nat_pre F G identity_tuple) → False.
Proof. intro h; specialize (h a ttt); discriminate. Qed.
