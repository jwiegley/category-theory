Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Logic.Eqdep_dec.
Require Import Stdlib.Lists.List.
Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Functor.Bifunctor.
Require Import Category.Structure.Monoidal.
Require Import Category.Structure.Monoidal.Strict.
Require Import Category.Structure.Monoidal.Hypergraph.Spider.NormalForm.
Require Import Category.Structure.Cocartesian.
Require Category.Structure.Terminal.
Require Import Category.Construction.Quotient.
Require Import Category.Construction.Cospan.Category.
Require Import Category.Construction.Cospan.Hypergraph.
Require Import Category.Construction.Cospan.SCFA.
Require Import Category.Construction.PROP.Presentation.
Require Import Category.Construction.PROP.Frobenius.Presentation.
Require Import Category.Construction.PROP.Frobenius.Interpretation.
Require Import Category.Construction.PROP.Frobenius.Algebra.
Require Import Category.Construction.PROP.Frobenius.SpiderImage.
Require Import Category.Instance.FinSet.
Require Import Category.Instance.FinSet.Skeleton.
Require Import Category.Instance.FinSet.Pushout.
Require Import Category.Instance.FinSet.Cospan.Operad.
Local Open Scope nat_scope.

(** * Fullness of the Frobenius interpretation

    Enumerate a finite function's values in input order. Start with one
    nullary spider per output. Reading the table from right to left,
    attach each input to its specified output by adjacent exchanges and
    a binary spider. This works without a surjectivity assumption: an
    output with no incident inputs keeps its nullary spider.

    Construct the reverse diagram at the same time, reversing serial
    composition but not tensor. A cospan is then the forward diagram of
    its first leg followed by the backward diagram of its second. The
    middle pushout collapses along identity, preserving the entire apex,
    including points hit by neither leg. This gives a section of [fmap],
    not a proof that the section respects equivalence of cospans. *)

Module FrobRouting.

Record Routing {m n : nat} (f : Fin.t m -> Fin.t n) := {
  forward : m ~{FP}~> n;
  backward : n ~{FP}~> m;
  forward_image : fmap[FrobInterp] forward ≈[FinSetCospan] @mor_as_cospan FinSet m n f;
  backward_image : fmap[FrobInterp] backward ≈[FinSetCospan] @mor_as_cospan_back FinSet n m f
}.
Arguments forward {m n f} _.
Arguments backward {m n f} _.
Arguments forward_image {m n f} _.
Arguments backward_image {m n f} _.

Definition reindex {m n} {f g : Fin.t m -> Fin.t n}
    (r : Routing f) (H : forall i, f i = g i) : Routing g :=
  {| forward := forward r; backward := backward r;
     forward_image := cospan_equiv_trans _ _ _ (forward_image r)
        (@mor_as_cospan_proper FinSet m n f g H);
     backward_image := cospan_equiv_trans _ _ _ (backward_image r)
        (@mor_as_cospan_back_proper FinSet n m f g H) |}.

Definition identity (n : nat) : Routing (fun x : Fin.t n => x).
Proof.
  refine {| forward := @id FP n; backward := @id FP n |}; apply cospan_equiv_refl.
Defined.

Definition serial {a b c} {f : Fin.t a -> Fin.t b} {g : Fin.t b -> Fin.t c}
    (r : Routing f) (s : Routing g) : Routing (fun i => g (f i)).
Proof.
  refine {| forward := forward s ∘[FP] forward r;
            backward := backward r ∘[FP] backward s |}.
  - eapply cospan_equiv_trans.
    + exact (@cospan_compose_respects_aux FinSet FinSet_HasPushouts a b c
               _ _ _ _ (forward_image r) (forward_image s)).
    + exact (@mor_as_cospan_compose FinSet FinSet_HasPushouts a b c g f).
  - eapply cospan_equiv_trans.
    + exact (@cospan_compose_respects_aux FinSet FinSet_HasPushouts c b a
               _ _ _ _ (backward_image s) (backward_image r)).
    + exact (@mor_as_cospan_back_compose FinSet FinSet_HasPushouts c b a f g).
Defined.

Definition parallel {a b c d} {f : Fin.t a -> Fin.t b} {g : Fin.t c -> Fin.t d}
    (r : Routing f) (s : Routing g) :
    Routing (@cover FinSet FinSet_Cocartesian a b c d f g).
Proof.
  refine {| forward := bimap[@tensor FP FPM] (forward r) (forward s);
            backward := bimap[@tensor FP FPM] (backward r) (backward s) |}.
  - eapply cospan_equiv_trans; [apply FrobInterp_tensor|].
    eapply cospan_equiv_trans.
    + exact (@cospan_tensor_respects FinSet FinSet_Cocartesian a b c d
               _ _ _ _ (forward_image r) (forward_image s)).
    + exact (@cospan_tensor_mor_as_cospan FinSet FinSet_Cocartesian a b c d f g).
  - eapply cospan_equiv_trans; [apply FrobInterp_tensor|].
    eapply cospan_equiv_trans.
    + exact (@cospan_tensor_respects FinSet FinSet_Cocartesian b a d c
               _ _ _ _ (backward_image r) (backward_image s)).
    + exact (@cospan_tensor_mor_as_cospan_back FinSet FinSet_Cocartesian b a d c f g).
Defined.

Definition spider_term (m n : nat) : m ~{FP}~> n :=
  @hom_cast FP _ _ m n (presented_power_arity m) (presented_power_arity n)
    (presented_spider m n).

Definition constant (m : nat) : Routing (fun _ : Fin.t m => @Fin.F1 0).
Proof.
  refine {| forward := spider_term m 1; backward := spider_term 1 m |}.
  all: eapply cospan_equiv_trans; [apply FrobInterp_presented_spider|];
    exists (@iso_id FinSet 1); split; apply (@Terminal.one_unique FinSet FinSet_Terminal).
Defined.

(* The library's adjacent swap is bracketed through the trailing unit
   in [tpower]. Cancel those structural maps at arity two. *)
Definition exchange_term : 2 ~{FP}~> 2 := @denote_spider_perm FP FPS 1 2 spider_swap2.

Lemma exchange_term_swap : exchange_term ≈[FP] tm_swap.
Proof.
  pose proof (@strict_assoc_to FP FPT 1 1 0) as A.
  cbn [strict_assoc_obj FPT Presented_Strict] in A.
  rewrite (UIP_dec Nat.eq_dec (eq_sym (Nat.add_assoc 1 1 0)) eq_refl) in A.
  pose proof (@iso_to_from FP 2 2 (@tensor_assoc FP FPM 1 1 0)) as B.
  rewrite A, id_left in B.
  pose proof (@strict_unit_right_to FP FPT 2) as U.
  cbn [strict_unit_right_obj FPT Presented_Strict] in U.
  rewrite (UIP_dec Nat.eq_dec (Nat.add_0_r 2) eq_refl) in U.
  pose proof (@to_unit_right_natural FP FPM 2 2 tm_swap) as N.
  rewrite U, id_left, id_right in N.
  change (to (@tensor_assoc FP FPM 1 1 0) ∘[FP]
    bimap[@tensor FP FPM] tm_swap (@id FP 0) ∘[FP] from (@tensor_assoc FP FPM 1 1 0)
    ≈[FP] tm_swap).
  rewrite A, B, id_left, id_right. symmetry; exact N.
Qed.

Lemma exchange_image : fmap[FrobInterp] exchange_term ≈[FinSetCospan]
  @mor_as_cospan FinSet 2 2 fin_swap2.
Proof.
  eapply cospan_equiv_trans.
  - exact (@fmap_respects FP FinSetCospan FrobInterp 2 2 _ _ exchange_term_swap).
  - change (@id FinSetCospan 2 ∘[FinSetCospan]
              @cospan_braid FinSet FinSet_Cocartesian 1 1 ∘[FinSetCospan] @id FinSetCospan 2
            ≈[FinSetCospan] @mor_as_cospan FinSet 2 2 fin_swap2).
    rewrite id_left, id_right.
    apply (@mor_as_cospan_proper FinSet 2 2).
    intro i; pattern i; apply (Fin.caseS' i); [reflexivity|].
    intro j; rewrite (fin1_unique j); reflexivity.
Qed.

Definition exchange : Routing fin_swap2.
Proof.
  refine {| forward := exchange_term; backward := exchange_term;
            forward_image := exchange_image |}.
  eapply cospan_equiv_trans; [exact exchange_image|].
  exists FinSet_swap_iso; split; [exact fin_swap2_involutive|reflexivity].
Defined.

(* Attach a new input to output i, leaving all old outputs in place.
   At the head, merge the first two wires. At a successor, exchange the
   new input with the first output, and recurse behind that output. *)
Definition attach_map {n} (i : Fin.t n) (x : Fin.t (S n)) : Fin.t n :=
  Fin.caseS' x (fun _ => Fin.t n) i (fun j => j).

Definition attach {n} (i : Fin.t n) : Routing (attach_map i).
Proof.
  induction i as [n|n i IH].
  - refine (reindex (parallel (constant 2) (identity n)) _).
    intro x; pattern x; apply (Fin.caseS' x); [reflexivity|].
    intro y; pattern y; apply (Fin.caseS' y); [reflexivity|].
    intro z; reflexivity.
  - refine (reindex (serial (parallel exchange (identity n))
                            (parallel (identity 1) IH)) _).
    intro x; pattern x; apply (Fin.caseS' x); [reflexivity|].
    intro y; pattern y; apply (Fin.caseS' y); [reflexivity|].
    intro z; reflexivity.
Defined.

Definition empty {n} (f : Fin.t 0 -> Fin.t n) : Routing f.
Proof.
  induction n as [|n IH].
  - refine (reindex (identity 0) _). intro i; pattern i; apply (Fin.case0 _ i).
  - refine (reindex (parallel (constant 0) (IH (fun i => Fin.case0 (fun _ => Fin.t n) i))) _).
    intro i; pattern i; apply (Fin.case0 _ i).
Defined.

(* Index the recursion by the actual table. Its equation with the
   enumeration supplies the head and tail specifications without any
   length casts or extensionality principle for finite functions. *)
Definition table {n} (xs : list (Fin.t n)) : forall {m} (f : Fin.t m -> Fin.t n),
  xs = List.map f (fin_enum m) -> Routing f.
Proof.
  induction xs as [|i xs IH]; intros [|m] f H; try discriminate.
  - exact (empty f).
  - cbn [fin_enum List.map] in H.
    rewrite List.map_map in H.
    injection H as Hi Hxs.
    refine (reindex (serial (parallel (identity 1) (IH m (fun j => f (Fin.FS j)) Hxs))
                            (attach i)) _).
    intro x; pattern x; apply (Fin.caseS' x); [exact Hi|].
    intro j; reflexivity.
Defined.

Definition route {m n} (f : Fin.t m -> Fin.t n) : Routing f :=
  table (List.map f (fin_enum m)) f eq_refl.

End FrobRouting.

Definition presented_forward {m n} (f : Fin.t m -> Fin.t n) : m ~{FP}~> n :=
  FrobRouting.forward (FrobRouting.route f).

Definition presented_backward {m n} (f : Fin.t m -> Fin.t n) : n ~{FP}~> m :=
  FrobRouting.backward (FrobRouting.route f).

Lemma FrobInterp_forward {m n} (f : Fin.t m -> Fin.t n) :
  fmap[FrobInterp] (presented_forward f) ≈[FinSetCospan] @mor_as_cospan FinSet m n f.
Proof. exact (FrobRouting.forward_image (FrobRouting.route f)). Qed.

Lemma FrobInterp_backward {m n} (f : Fin.t m -> Fin.t n) :
  fmap[FrobInterp] (presented_backward f) ≈[FinSetCospan] @mor_as_cospan_back FinSet n m f.
Proof. exact (FrobRouting.backward_image (FrobRouting.route f)). Qed.

Definition presented_cospan {m n : nat} (c : m ~{FinSetCospan}~> n) : m ~{FP}~> n :=
  presented_backward (@cospan_in2 FinSet m n c) ∘[FP]
  presented_forward (@cospan_in1 FinSet m n c).

Theorem FrobInterp_presented_cospan {m n : nat} (c : m ~{FinSetCospan}~> n) :
  fmap[FrobInterp] (presented_cospan c) ≈[FinSetCospan] c.
Proof.
  destruct c as [a f g].
  eapply cospan_equiv_trans.
  - exact (@cospan_compose_respects_aux FinSet FinSet_HasPushouts m a n
             _ _ _ _ (FrobInterp_forward f) (FrobInterp_backward g)).
  - exact (@cospan_compose_mor_as_cospan_back_left FinSet FinSet_HasPushouts
             a n m g (@mor_as_cospan FinSet m a f)).
Qed.

Definition FrobInterp_Full : Full FrobInterp :=
  @Build_Full FP FinSetCospan FrobInterp (@presented_cospan) (@FrobInterp_presented_cospan).
