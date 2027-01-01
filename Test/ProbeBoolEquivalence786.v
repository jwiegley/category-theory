Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Construction.Enriched.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Parallel.
Require Import Stdlib.Logic.Eqdep_dec.
Require Import Category.Instance.Two.
Require Import Category.Construction.Enriched.Two.
Require Import Category.Test.ProbeBoolPreorders785.
Require Import Category.Construction.Enriched.Cat.
Require Import Category.Instance.Preord.
Require Import Category.Construction.Enriched.Two.Equivalence.

(** In a non-thin base the hom components matter. Two diagrams with
    identical object maps send the first generating arrow of the parallel
    pair to distinct arrows. Their Sets-enrichments must stay distinct. *)
Definition forward_pair : Parallel ⟶ Parallel :=
  @APair Parallel ParX ParY (true; ParOne) (false; ParTwo).
Definition reversed_pair : Parallel ⟶ Parallel :=
  @APair Parallel ParX ParY (false; ParTwo) (true; ParOne).

Definition enrich_pair (F : Parallel ⟶ Parallel) :=
  snd (Functor_is_Enriched_over_Set Parallel Parallel) F.

Lemma pair_same_objects (x : Parallel) :
    @efobj _ _ _ _ (enrich_pair forward_pair) x =
    @efobj _ _ _ _ (enrich_pair reversed_pair) x.
Proof. reflexivity. Qed.

Lemma pair_distinct_maps :
    (@efmap _ _ _ _ (enrich_pair forward_pair) ParX ParY ≈
     @efmap _ _ _ _ (enrich_pair reversed_pair) ParX ParY) → False.
Proof. intro H; exact (ParOne_neq_ParTwo (H (true; ParOne))). Qed.

Lemma enriched_pairs_distinct :
    (enrich_pair forward_pair ≈[VCat Sets] enrich_pair reversed_pair) → False.
Proof.
  intros [p H]. specialize (H ParX ParY).
  assert (px : p ParX = eq_refl) by (apply UIP_dec; decide equality).
  assert (py : p ParY = eq_refl) by (apply UIP_dec; decide equality).
  rewrite px, py in H. exact (pair_distinct_maps H).
Qed.

(** The equivalence identifies a proof-relevant order with the order
    recovered from its truth table, not by equality of records. *)
Definition witnessed_unit : witnessed_chain ≅[Preord] recovered_chain :=
  preorder_unit witnessed_chain.

Example witnessed_roundtrip_not_equality : recovered_chain ≠ witnessed_chain :=
  bool_chain_not_record_equality.

Definition constant_top : MonotoneMap witnessed_chain witnessed_chain :=
  @Build_MonotoneMap witnessed_chain witnessed_chain (fun _ => TwoY)
    (fun _ _ _ => tpre_refl witnessed_chain TwoY).

Example roundtrip_top :
  @mono_map recovered_chain recovered_chain
    (@fmap _ _ BoolCat_to_Preord _ _
      (@fmap _ _ Preord_to_BoolCat witnessed_chain witnessed_chain constant_top))
    TwoX = TwoY := eq_refl.
