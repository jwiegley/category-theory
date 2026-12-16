Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Construction.Product.
Require Import Category.Construction.Opposite.
Require Import Category.Functor.Diagonal.
Require Import Category.Structure.Complete.
Require Import Category.Structure.Cone.
Require Import Category.Structure.Limit.
Require Import Category.Structure.Limit.Preservation.
Require Import Category.Structure.Limit.Product.
Require Import Category.Structure.Limit.FromProducts.
Require Import Category.Structure.Equalizer.Fork.
Require Import Category.Structure.Wedge.
Require Import Category.Structure.End.
Require Import Category.Structure.End.Limit.
Require Import Category.Structure.End.Existence.
Require Import Category.Instance.Two.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Products.
Require Import Category.Instance.Sets.Complete.
Require Import Category.Adjunction.CokernelPair.

(** Check the legs of each construction at strictly larger target
    objects. Neither statement assumes the other construction's data. *)
Section Legs.
Universes o h d.
Constraint o < h.
Constraint h < d.
Context {C : Category@{o h h}} {X : Category@{d h h}} (S : C^op ∏ C ⟶ X).

Example complete_end_leg (H : @Complete@{h h h d} X) (x : C) :
  @wedge_map _ _ S (@end_wedge _ _ S (complete_has_ends H S)) x ≈
  cone_leg (@limit_cone _ _ _ (H _ (SubdivisionFunctor S))) (sub_point x).
Proof. reflexivity. Qed.

Example direct_end_leg (HP : HasIndexedProducts X) (HE : HasEqualizers X) (x : C) :
  @wedge_map _ _ S (@end_wedge _ _ S (products_equalizers_has_ends HP HE S)) x ≈
  indexed_product_proj (fun y : C => S (y,y)) x ∘ end_inclusion HP HE S.
Proof. reflexivity. Qed.
End Legs.

(** Both constructions apply to Sets. Use equalizers obtained from
    pullbacks and the terminal object for the direct instance. *)
Section SetsEnds.
Context {C : Category} (S : C^op ∏ C ⟶ Sets).
Example sets_complete_end : End S := complete_has_ends Sets_Complete S.
Example sets_direct_end : End S :=
  products_equalizers_has_ends Sets_HasIndexedProducts SetsEqualizers S.
End SetsEnds.

(** A genuinely nontrivial equation: at the walking arrow, the two
    maps on the constant Boolean diagram select different entries of
    the tuple (false,true). The equalizer cannot be the whole product. *)
Local Abbreviation B := (Sets_discrete bool).
Local Abbreviation K := (@Diagonal Sets (_2^op ∏ _2) B).
Local Abbreviation HP := Sets_HasIndexedProducts.
Local Abbreviation a := (@mk_arrow _2 TwoX TwoY TwoXY).

Definition unequal_entries (x : TwoObj) : bool :=
  match x with TwoX => false | TwoY => true end.

Example source_entry : end_pair_left HP K unequal_entries a ≈ false.
Proof. reflexivity. Qed.
Example target_entry : end_pair_right HP K unequal_entries a ≈ true.
Proof. reflexivity. Qed.
Example entries_rejected :
  @equiv _ (indexed_product (fun i : @ArrowIx _2 => K (aix_dom i, aix_cod i)))
    (end_pair_left HP K unequal_entries) (end_pair_right HP K unequal_entries) → False.
Proof. intro h; specialize (h a); discriminate. Qed.
