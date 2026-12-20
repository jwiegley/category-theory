(** Two counterexamples to unrestricted spider fusion, in finite cospans. *)
From Stdlib Require Import Lists.List.
Import ListNotations.
Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Structure.Monoidal.Hypergraph.Spider.
Require Import Category.Structure.Monoidal.Hypergraph.
Require Import Category.Structure.Monoidal.Hypergraph.Spider.NormalForm.
Require Import Category.Structure.Monoidal.Symmetric.
Require Import Category.Theory.Algebra.Frobenius.
Require Import Category.Theory.Algebra.CommutativeFrobenius.
Require Import Category.Theory.Algebra.SpecialCommutativeFrobenius.
Require Import Category.Construction.Cospan.Category.
Require Import Category.Instance.FinSet.
Require Import Category.Instance.FinSet.Pushout.
Require Import Category.Instance.FinSet.Skeleton.
Require Import Category.Test.ProbeSpider867.

(** The fusion lemma needs a single SCFA, not a hypergraph supply. *)
Section SingleObject.
Context {C : Category} `{Sym : @SymmetricMonoidal C} {X : C}
        (F : @SpecialCommutativeFrobenius C Sym X).
Example spider868_single_object_fusion (m k n : nat) :
  @canonical_spider_of C _ X F (S k) n ∘ @canonical_spider_of C _ X F m (S k)
  ≈ @canonical_spider_of C _ X F m n :=
  @spider_compose_canonical_of C Sym X F m k n.
End SingleObject.

Definition spider868_two_wires :=
  @denote_spider SpiderCospans SpiderCospanSym SpiderCospanHyp 1%nat 2 2
    (@SE_par_X SpiderCospans 1%nat 1 1 1 1
      (@SE_id_X SpiderCospans 1%nat) (@SE_id_X SpiderCospans 1%nat)).
Definition spider868_full :=
  @canonical_spider SpiderCospans SpiderCospanSym SpiderCospanHyp 1%nat 2 2.
Definition spider868_zero_glue :=
  @canonical_spider SpiderCospans SpiderCospanSym SpiderCospanHyp 1%nat 0 1
    ∘[SpiderCospans] @canonical_spider SpiderCospans SpiderCospanSym SpiderCospanHyp 1%nat 1 0.
Definition spider868_wire :=
  @canonical_spider SpiderCospans SpiderCospanSym SpiderCospanHyp 1%nat 1 1.

Lemma spider868_no_fin_two_one (p : @Isomorphism FinSet 2%nat 1%nat) : False.
Proof. pose proof (FinSet_skeletal p) as H; discriminate H. Qed.

(** Two disconnected identity wires are not a single 2-to-2 spider. *)
Lemma spider868_wires_not_spider :
  spider868_two_wires ≈[SpiderCospans] spider868_full -> False.
Proof.
  intros [p _]. change (@Isomorphism FinSet 2%nat 1%nat) in p.
  exact (spider868_no_fin_two_one p).
Qed.

(** Connecting two 1-to-0 / 0-to-1 spiders through zero wires does
    not fuse them into the 1-to-1 spider. *)
Lemma spider868_zero_glue_not_spider :
  spider868_zero_glue ≈[SpiderCospans] spider868_wire -> False.
Proof.
  intros [p _]. change (@Isomorphism FinSet 2%nat 1%nat) in p.
  exact (spider868_no_fin_two_one p).
Qed.

Local Open Scope nat_scope.

(** Independent port bookkeeping for the book's displayed networks.
    This syntactic graph interpreter records nodes, ordered local ports,
    boundary incidence and every glued edge, including parallel edges; it
    does not certify a
    completeness theorem for arbitrary [SpiderExpr]. *)
Fixpoint spider868_perm_reverse {n} (p : SpiderWirePerm n) : SpiderWirePerm n :=
 match p with
 | SWP_id n => SWP_id n
 | SWP_swap n => SWP_swap n
 | SWP_shift p => SWP_shift (spider868_perm_reverse p)
 | SWP_seq p q => SWP_seq (spider868_perm_reverse q) (spider868_perm_reverse p)
 end.
Lemma spider868_perm_reverse_agrees {n} (p : SpiderWirePerm n) :
  spider868_perm_reverse p = spider_perm_inverse p.
Proof. induction p; simpl; now rewrite ?IHp, ?IHp1, ?IHp2. Qed.
Fixpoint spider868_route {A} {n} (p : SpiderWirePerm n) (xs : list A) : list A :=
 match p with
 | SWP_id _ => xs
 | SWP_swap _ => match xs with a::b::xs => b::a::xs | _ => xs end
 | SWP_shift p => match xs with a::xs => a::spider868_route p xs | _ => xs end
 | SWP_seq p q => spider868_route q (spider868_route p xs)
 end.
Record Spider868Graph := {
  spider868_next : nat;
  spider868_in : list (nat * nat);
  spider868_out : list (nat * nat);
  spider868_edges : list ((nat * nat) * (nat * nat))
}.
Fixpoint spider868_graph {m n} (x : ConnectedSpiderExpr m n) (start : nat) : Spider868Graph :=
 match x in ConnectedSpiderExpr m n return Spider868Graph with
 | CN_spider m n => {| spider868_next := S start; spider868_in := combine (repeat start m) (seq 0 m);
                         spider868_out := combine (repeat start n) (seq 0 n); spider868_edges := [] |}
 | CN_perm p net q => let g := spider868_graph net start in
     {| spider868_next := spider868_next g; spider868_in := spider868_route (spider868_perm_reverse p) (spider868_in g); spider868_out := spider868_route q (spider868_out g); spider868_edges := spider868_edges g |}
 | CN_seq e1 e2 => let g1 := spider868_graph e1 start in let g2 := spider868_graph e2 (spider868_next g1) in
     {| spider868_next := spider868_next g2; spider868_in := spider868_in g1; spider868_out := spider868_out g2;
        spider868_edges := spider868_edges g1 ++ spider868_edges g2 ++ combine (spider868_out g1) (spider868_in g2) |}
 | @CN_glue a b k d e e1 e2 => let g1 := spider868_graph e1 start in let g2 := spider868_graph e2 (spider868_next g1) in
     {| spider868_next := spider868_next g2; spider868_in := spider868_in g1 ++ skipn (S k) (spider868_in g2);
        spider868_out := firstn b (spider868_out g1) ++ spider868_out g2;
        spider868_edges := spider868_edges g1 ++ spider868_edges g2 ++ combine (skipn b (spider868_out g1)) (firstn (S k) (spider868_in g2)) |}
 end.

(** A disconnected tensor has the disjoint union of its component graphs. *)
Definition spider868_parallel_graph {a b c d}
  (left : ConnectedSpiderExpr a b) (right : ConnectedSpiderExpr c d) : Spider868Graph :=
  let l := spider868_graph left 0 in
  let r := spider868_graph right (spider868_next l) in
  {| spider868_next := spider868_next r;
     spider868_in := spider868_in l ++ spider868_in r;
     spider868_out := spider868_out l ++ spider868_out r;
     spider868_edges := spider868_edges l ++ spider868_edges r |}.
Example spider868_exercise_657_three_graph :
  spider868_parallel_graph seven_sketches_657_top seven_sketches_657_bottom_three =
  {| spider868_next := 4; spider868_in := [(0,0);(2,0)];
     spider868_out := [(1,0);(1,1);(3,0)];
     spider868_edges := [((0,0),(1,0));((0,1),(1,1));((2,0),(3,0))] |} := eq_refl.
Example spider868_exercise_657_five_graph :
  spider868_parallel_graph seven_sketches_657_top seven_sketches_657_bottom_five =
  {| spider868_next := 4; spider868_in := [(0,0);(2,0)];
     spider868_out := [(1,0);(1,1);(3,0)];
     spider868_edges := [((0,0),(1,0));((0,1),(1,1));
                         ((2,0),(3,0));((2,1),(3,1))] |} := eq_refl.

Example spider868_example_656_graph :
  spider868_graph seven_sketches_656_left 0 =
  {| spider868_next := 2; spider868_in := [(0,0);(0,1);(0,2);(1,2)];
     spider868_out := [(0,0);(0,1);(1,0);(1,1)];
     spider868_edges := [((0,2),(1,0));((0,3),(1,1))] |} := eq_refl.
Example spider868_exercise_657_four_graph :
  spider868_graph seven_sketches_657_four 0 =
  {| spider868_next := 2; spider868_in := [(0,0);(0,1)];
     spider868_out := [(1,0);(1,1);(1,2)];
     spider868_edges := [((0,0),(1,0));((0,1),(1,1))] |} := eq_refl.
(** Negative control: dropping D's output swap keeps the same vertex-level
    incidence but reverses D's two local ports. *)
Definition spider868_mutant_DAB : ConnectedSpiderExpr 2 4 :=
  @CN_glue 1 1 0 1 3
    (CN_perm (SWP_id 1) (CN_spider 1 2) (SWP_id 2))
    (CN_perm spider_swap2 seven_sketches_657_six_AB (SWP_id 3)).
Definition spider868_mutant_layout : ConnectedSpiderExpr 2 4 :=
  CN_perm (SWP_id 2) (CN_perm spider_swap2 spider868_mutant_DAB spider_rotate4) spider_rotate4_twice.
Definition spider868_mutant_six : ConnectedSpiderExpr 2 3 :=
  CN_perm (SWP_id 2)
    (@CN_glue 2 2 1 0 1 spider868_mutant_layout (CN_spider 2 1)) spider_rotate3_right.
Example spider868_six_port_probe_detects_swap_mutation :
  spider868_graph spider868_mutant_six 0 <> spider868_graph seven_sketches_657_six 0.
Proof. discriminate. Qed.

Example spider868_exercise_657_six_graph :
  spider868_graph seven_sketches_657_six 0 =
  {| spider868_next := 4; spider868_in := [(1,0);(0,0)];
     spider868_out := [(3,0);(2,1);(0,1)];
     spider868_edges := [((1,1),(2,0));((0,0),(2,1));
                         ((1,0),(3,0));((2,0),(3,1))] |} := eq_refl.

(** The computed connectivity checks are independent of categorical
    equality.  Each pass propagates reachability in both directions along
    every recorded edge; [next] passes suffice for these finite probes. *)
Definition spider868_member (x : nat) (xs : list nat) : bool :=
  existsb (Nat.eqb x) xs.
Definition spider868_add (x : nat) (xs : list nat) : list nat :=
  if spider868_member x xs then xs else x :: xs.
Definition spider868_visit (seen : list nat) (edge : (nat * nat) * (nat * nat)) : list nat :=
  let '(ap,bp) := edge in
  let a := fst ap in let b := fst bp in
  let seen := if spider868_member a seen then spider868_add b seen else seen in
  if spider868_member b seen then spider868_add a seen else seen.
Fixpoint spider868_flood (fuel : nat) (edges : list ((nat * nat) * (nat * nat))) (seen : list nat) : list nat :=
  match fuel with
  | O => seen
  | S fuel => spider868_flood fuel edges (fold_left spider868_visit edges seen)
  end.
Definition spider868_graph_connected (g : Spider868Graph) : bool :=
  match spider868_next g with
  | O => false
  | S _ => forallb (fun v => spider868_member v
      (spider868_flood (spider868_next g) (spider868_edges g) [0]))
      (seq 0 (spider868_next g))
  end.
Example spider868_example_656_connected :
  spider868_graph_connected (spider868_graph seven_sketches_656_left 0) = true := eq_refl.
Example spider868_exercise_657_four_connected :
  spider868_graph_connected (spider868_graph seven_sketches_657_four 0) = true := eq_refl.
Example spider868_exercise_657_six_connected :
  spider868_graph_connected (spider868_graph seven_sketches_657_six 0) = true := eq_refl.
Example spider868_exercise_657_three_disconnected :
  spider868_graph_connected
    (spider868_parallel_graph seven_sketches_657_top seven_sketches_657_bottom_three) = false := eq_refl.
Example spider868_exercise_657_five_disconnected :
  spider868_graph_connected
    (spider868_parallel_graph seven_sketches_657_top seven_sketches_657_bottom_five) = false := eq_refl.
Example spider868_two_identity_wires_disconnected :
  spider868_graph_connected
    {| spider868_next := 2; spider868_in := [(0,0);(1,0)];
       spider868_out := [(0,0);(1,0)]; spider868_edges := [] |}
  = false := eq_refl.

(** Concrete nontrivial SCFA witnesses for the book instances. *)
Definition spider868_cospan_scfa :=
  @scfa SpiderCospans SpiderCospanSym SpiderCospanHyp 1%nat.
Example spider868_cospan_656 :
  @denote_connected_net SpiderCospans SpiderCospanSym 1%nat spider868_cospan_scfa 4 4 seven_sketches_656_left
  ≈[SpiderCospans] @canonical_spider_of SpiderCospans _ 1%nat spider868_cospan_scfa 4 4 :=
  @seven_sketches_656 SpiderCospans SpiderCospanSym 1%nat spider868_cospan_scfa.
Example spider868_cospan_657_six :
  @denote_connected_net SpiderCospans SpiderCospanSym 1%nat spider868_cospan_scfa 2 3 seven_sketches_657_six
  ≈[SpiderCospans] @canonical_spider_of SpiderCospans _ 1%nat spider868_cospan_scfa 2 3 :=
  @seven_sketches_657_six_equal_one SpiderCospans SpiderCospanSym 1%nat spider868_cospan_scfa.
Example spider868_scalar_connected :
  spider868_graph_connected (spider868_graph (CN_spider 0 0) 0) = true := eq_refl.
