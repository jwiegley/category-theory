Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Bool.Bool.
Require Import Stdlib.Lists.List.
Require Import Stdlib.Vectors.Fin.
Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Construction.Quotient.
Require Import Category.Construction.Cospan.Category.
Require Import Category.Instance.FinSet.
Require Import Category.Instance.FinSet.Pushout.
Require Import Category.Instance.FinSet.Closed.
Require Import Category.Instance.FinSet.Cospan.Operad.
Import ListNotations.
Local Open Scope nat_scope.

(** * Propositional reflection of finite-cospan hom equivalence *)

(* [cospan_equiv] is Type-valued: its apex isomorphism is data, and
   interior apex points mean that an isomorphism need not be unique.  A
   Prop-truncation cannot in general be eliminated into that data.  Here
   the apexes are finite, so we can search all coded pairs of forward and
   inverse maps, using [fin_tabulate]/[fin_apply] and [all_fin].  A Boolean
   test checks both inverse equations and both boundary-leg equations.

   [fscospan_prop_eq] asserts in Prop that a passing pair exists.  Its
   elimination [fscospan_prop_elim] does not destruct that assertion to
   obtain data: it runs the finite search, and uses the assertion only to
   rule out the [None] branch.  The result supplies [HomEqProp] without
   proof irrelevance, choice, or functional extensionality.  The search is
   exponential and is a correctness bridge, not an efficient algorithm. *)

Lemma fscospan_fin_forall_eqb {a b} (f g : Fin.t a -> Fin.t b) :
  forallb (fun i => fin_eqb (f i) (g i)) (all_fin a) = true <-> forall i, f i = g i.
Proof.
  split.
  - intro H; intro i; apply fin_eqb_eq.
    exact (proj1 (@forallb_forall _ _ (all_fin a)) H i (@In_all_fin a i)).
  - intro H; apply (@proj2 _ _ (@forallb_forall _ _ (all_fin a))).
    intros i _; rewrite H; apply fin_eqb_refl.
Qed.
Definition fscospan_code_pairs (a b : nat) : list (Fin.t (b^a) * Fin.t (a^b)) :=
  flat_map (fun f => map (fun g => (f,g)) (all_fin (a^b))) (all_fin (b^a)).
Lemma fscospan_code_pairs_complete {a b} (f : Fin.t (b^a)) (g : Fin.t (a^b)) :
  In (f,g) (fscospan_code_pairs a b).
Proof. unfold fscospan_code_pairs; apply in_flat_map; exists f; split; [apply In_all_fin|]. apply in_map, In_all_fin. Qed.

Definition fscospan_candidate_ok {x y : nat} (f g : @CospanArrow FinSet x y)
  (p : Fin.t ((@cospan_apex FinSet _ _ g)^(@cospan_apex FinSet _ _ f)) *
       Fin.t ((@cospan_apex FinSet _ _ f)^(@cospan_apex FinSet _ _ g))) : bool :=
  let t := @fin_apply (@cospan_apex FinSet _ _ f) (@cospan_apex FinSet _ _ g) (fst p) in
  let s := @fin_apply (@cospan_apex FinSet _ _ g) (@cospan_apex FinSet _ _ f) (snd p) in
  forallb (fun i => fin_eqb (s (t i)) i) (all_fin (@cospan_apex FinSet _ _ f)) &&
  forallb (fun j => fin_eqb (t (s j)) j) (all_fin (@cospan_apex FinSet _ _ g)) &&
  forallb (fun i => fin_eqb (t (@cospan_in1 FinSet _ _ f i)) (@cospan_in1 FinSet _ _ g i)) (all_fin x) &&
  forallb (fun i => fin_eqb (t (@cospan_in2 FinSet _ _ f i)) (@cospan_in2 FinSet _ _ g i)) (all_fin y).

Definition fscospan_choose_boolean {A} (p : A -> bool) (xs : list A)
  (H : exists x, In x xs /\ p x = true) : {x : A | p x = true}.
Proof.
  destruct (find p xs) as [x|] eqn:E.
  - exists x; exact (proj2 (@find_some A p xs x E)).
  - exfalso. destruct H as [x [Hx Hp]].
    pose proof (@find_none A p xs E x Hx) as Hfalse. congruence.
Defined.

Definition fscospan_candidate_spec {x y : nat} (f g : @CospanArrow FinSet x y)
  (p : Fin.t ((@cospan_apex FinSet _ _ g)^(@cospan_apex FinSet _ _ f)) *
       Fin.t ((@cospan_apex FinSet _ _ f)^(@cospan_apex FinSet _ _ g))) : Prop :=
  let t := @fin_apply (@cospan_apex FinSet _ _ f) (@cospan_apex FinSet _ _ g) (fst p) in
  let s := @fin_apply (@cospan_apex FinSet _ _ g) (@cospan_apex FinSet _ _ f) (snd p) in
  (forall i, s (t i) = i) /\
  (forall j, t (s j) = j) /\
  (forall i, t (@cospan_in1 FinSet _ _ f i) = @cospan_in1 FinSet _ _ g i) /\
  (forall i, t (@cospan_in2 FinSet _ _ f i) = @cospan_in2 FinSet _ _ g i).
Lemma fscospan_candidate_ok_spec {x y : nat} (f g : @CospanArrow FinSet x y) p :
  fscospan_candidate_ok f g p = true <-> fscospan_candidate_spec f g p.
Proof.
  unfold fscospan_candidate_ok, fscospan_candidate_spec; cbn beta iota.
  rewrite !andb_true_iff, !fscospan_fin_forall_eqb.
  tauto.
Qed.

Definition fscospan_prop_eq {x y : nat} (f g : @CospanArrow FinSet x y) : Prop :=
  exists p, fscospan_candidate_spec f g p.
Lemma fscospan_prop_intro {x y : nat} (f g : @CospanArrow FinSet x y) :
  @cospan_equiv FinSet x y f g -> fscospan_prop_eq f g.
Proof.
  intros [phi [Hl Hr]].
  exists (fin_tabulate (to phi), fin_tabulate (from phi)).
  unfold fscospan_candidate_spec; cbn [fst snd].
  repeat split; intro i; repeat rewrite fin_apply_tabulate.
  - exact (@iso_from_to FinSet _ _ phi i).
  - exact (@iso_to_from FinSet _ _ phi i).
  - exact (Hl i).
  - exact (Hr i).
Qed.

Definition fscospan_prop_elim {x y : nat} (f g : @CospanArrow FinSet x y)
  (H : fscospan_prop_eq f g) : @cospan_equiv FinSet x y f g.
Proof.
  assert (Hcandidate : exists p,
    In p (fscospan_code_pairs (@cospan_apex FinSet _ _ f) (@cospan_apex FinSet _ _ g)) /\
    fscospan_candidate_ok f g p = true).
  { destruct H as [p Hp]. exists p; split.
    - destruct p as [a b]; apply fscospan_code_pairs_complete.
    - apply fscospan_candidate_ok_spec; exact Hp. }
  destruct (fscospan_choose_boolean (fscospan_candidate_ok f g)
              (fscospan_code_pairs (@cospan_apex FinSet _ _ f) (@cospan_apex FinSet _ _ g)) Hcandidate) as [p Hp].
  pose proof (proj1 (fscospan_candidate_ok_spec f g p) Hp) as Hproof.
  exists (@Build_Isomorphism FinSet _ _ (fin_apply (fst p)) (fin_apply (snd p))
    (proj1 (proj2 Hproof)) (proj1 Hproof)).
  split.
  - exact (proj1 (proj2 (proj2 Hproof))).
  - exact (proj2 (proj2 (proj2 Hproof))).
Defined.

#[export] Instance FinSetCospan_HomEqProp : HomEqProp FinSetCospan :=
  @Build_HomEqProp FinSetCospan
    (fun x y f g => fscospan_prop_eq f g)
    (fun x y f g H => fscospan_prop_intro f g H)
    (fun x y f g H => fscospan_prop_elim f g H).
#[export] Instance FinSetCospan_ObjDecEq : ObjDecEq FinSetCospan := Nat.eq_dec.
