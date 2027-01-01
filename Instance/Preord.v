Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Ord.
Require Import Category.Instance.Two.
Require Import Category.Construction.Enriched.Two.

(** * Decidable preorders and monotone maps

    Seven Sketches, §2.4.2 Remark 2.71 and §3.3.4 Remark 3.59.
    The literal Bool base decides each comparison. Thus [Preord] uses
    [TwoPreorder], including [tpre_dec], not all of [Ord]. The fully
    faithful [Preord_to_Ord] keeps the carrier with Leibniz equality and
    records the truth of each comparison, not its [Type]-valued witnesses.
    Correspondingly, maps agree pointwise, independently of their proofs
    of monotonicity. *)

#[export] Instance MonotoneMap_Setoid {P Q : TwoPreorder} :
    Setoid (MonotoneMap P Q).
Proof.
  refine {| equiv := fun f g => ∀ x, mono_map f x = mono_map g x |}.
  constructor.
  - intros f x. reflexivity.
  - intros f g h x. destruct (h x). reflexivity.
  - intros f g k h h' x. destruct (h' x). exact (h x).
Defined.

Definition Preord : Category.
Proof.
  unshelve refine {|
    obj := TwoPreorder;
    hom := MonotoneMap;
    homset := @MonotoneMap_Setoid;
    id := fun P => @Build_MonotoneMap P P (fun x => x) (fun _ _ h => h);
    compose := fun P Q R g f => @Build_MonotoneMap P R
      (fun x => mono_map g (mono_map f x))
      (fun x y h => mono_le g _ _ (mono_le f x y h))
  |}.
  - intros P Q R g g' Hg f f' Hf x. simpl.
    destruct (Hf x). apply Hg.
  - intros P Q f x. reflexivity.
  - intros P Q f x. reflexivity.
  - intros P Q R S f g h x. reflexivity.
  - intros P Q R S f g h x. reflexivity.
Defined.

(** The round trip through Bool supplies a [Prop]-valued order on the
    same carrier. Its two implications transfer monotonicity both ways.
    Allow [Ord]'s carrier universe [h] to exceed [c]: the hom universe
    shared by [Full] and [Faithful] must also accommodate [r]. *)
Definition OrdObject_of_TwoPreorder@{c r h +} (P : TwoPreorder@{c r}) :
    OrdObject@{h _ _ _ _ _}.
Proof.
  pose (T := TwoPreorder_of_Enriched (Enriched_of_TwoPreorder P)).
  unshelve notypeclasses refine {|
    ord_setoid := {| carrier := tpre_carrier P;
                     is_setoid := eq_Setoid_at (tpre_carrier P) |};
    ord_le := fun x y => ehom_of_le P x y = TwoY;
    ord_refl := tpre_refl T;
    ord_trans := fun x y z h k => tpre_trans T x y z k h
  |}.
  intros x x' [] y y' []. split; exact (fun h => h).
Defined.

Definition OrdHom_of_MonotoneMap {P Q : TwoPreorder} (f : MonotoneMap P Q) :
    OrdHom (OrdObject_of_TwoPreorder P) (OrdObject_of_TwoPreorder Q).
Proof.
  unshelve notypeclasses refine (@Build_OrdHom (OrdObject_of_TwoPreorder P)
    (OrdObject_of_TwoPreorder Q) {| morphism := mono_map f |} _).
  - intros x x' []. exact eq_refl.
  - intros x y h.
    destruct (preorder_enriched_roundtrip P x y) as [sound _].
    destruct (preorder_enriched_roundtrip Q (mono_map f x) (mono_map f y))
      as [_ complete].
    exact (complete (mono_le f x y (sound h))).
Defined.

Definition Preord_to_Ord@{o h c r +} : Preord@{o h c r} ⟶ Ord.
Proof.
  unshelve refine (@Build_Functor Preord Ord OrdObject_of_TwoPreorder
    (@OrdHom_of_MonotoneMap) _ _ _).
  - intros P Q f g h. exact h.
  - intros P x. exact eq_refl.
  - intros P Q R g f x. exact eq_refl.
Defined.

#[export] Instance Preord_to_Ord_Full : Functor.Full Preord_to_Ord.
Proof.
  unshelve refine (@Build_Full Preord Ord Preord_to_Ord
    (fun P Q g => @Build_MonotoneMap P Q (ord_fn g) _) _).
  - intros x y h.
    destruct (preorder_enriched_roundtrip P x y) as [_ complete].
    destruct (preorder_enriched_roundtrip Q (ord_fn g x) (ord_fn g y))
      as [sound _].
    exact (sound (ord_mono g x y (complete h))).
  - intros P Q g x. exact eq_refl.
Defined.

#[export] Instance Preord_to_Ord_Faithful : Functor.Faithful Preord_to_Ord :=
  @Build_Faithful Preord Ord Preord_to_Ord (fun _ _ _ _ h => h).
