Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Construction.Enriched.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Two.
Require Import Category.Instance.Two.Monoidal.
Require Import Category.Construction.Enriched.Two.
From Stdlib Require Import Eqdep_dec.

(** #785: read both laws out of the isomorphism, at the original maps
    and with no change of carrier. *)
Example bool_preorder_inverse (P : TwoPreorder) (x y : tpre_carrier P) :
  let Q := fst Enriched_Two_preorder (snd Enriched_Two_preorder P) in
  (tpre_le Q x y ↔ tpre_le P x y) ∧
  (two_decision_answer (tpre_dec Q x y) = two_decision_answer (tpre_dec P x y)) :=
  projT2 (iso_to_from Enriched_Two_preorder_bijection P) x y.

Example bool_enriched_inverse (E : @Enriched _2 Two_Monoidal) (x y : E) :
  @ehom _ _ (snd Enriched_Two_preorder (fst Enriched_Two_preorder E)) x y =
  @ehom _ _ E x y :=
  projT2 (iso_from_to Enriched_Two_preorder_bijection E) x y.

(** The walking order with two distinct witnesses of every true entry. *)
Definition witnessed_le (x y : TwoObj) : Type :=
  match x, y with
  | TwoY, TwoX => False
  | _, _ => bool
  end.

Definition witnessed_chain : TwoPreorder.
Proof.
  unshelve refine {| tpre_carrier := TwoObj; tpre_le := witnessed_le |}.
  - intros []; exact true.
  - intros [] [] [] h k; simpl in *; try contradiction; exact true.
  - intros [] []; simpl; try (left; exact true).
    right. exact (fun h => h).
Defined.

Definition recovered_chain : TwoPreorder :=
  to Enriched_Two_preorder_bijection
    (from Enriched_Two_preorder_bijection witnessed_chain).

Example bool_chain_forward :
  two_decision_answer (tpre_dec recovered_chain TwoX TwoY) = TwoY := eq_refl.
Example bool_chain_backward :
  two_decision_answer (tpre_dec recovered_chain TwoY TwoX) = TwoX := eq_refl.

(** The recovered relation has at most one witness per pair, so the
    isomorphism cannot mean equality of the underlying records. *)
Example bool_chain_not_record_equality : recovered_chain ≠ witnessed_chain.
Proof.
  intro e.
  assert (unique : ∀ x y (a b : tpre_le recovered_chain x y), a = b).
  { intros x y a b. apply UIP_dec. decide equality. }
  rewrite e in unique.
  specialize (unique TwoX TwoY true false). discriminate.
Qed.
