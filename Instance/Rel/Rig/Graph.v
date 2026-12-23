Require Import Category.Lib.
Require Import Category.Theory.Functor.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Matr.
Require Import Category.Theory.Algebra.Rig.
Require Import Category.Theory.Category.
Require Import Category.Construction.PROP.Functor.
Require Import Category.Instance.Matr.PROP.
Require Import Category.Instance.Mat.Underlying.
Require Import Category.Instance.Rel.Rig.
Require Import Category.Instance.Coq.
Require Import Category.Instance.Rel.

(** * The graph embedding and its image

    Row vectors multiply matrices on the right. Scalars therefore act
    on the left; no commutativity of multiplication is required. *)
Section Graphs.
Context (R : RigObject).
Local Abbreviation V := (vectors R).
Local Abbreviation K := (carrier (rig_setoid R)).
Local Abbreviation G := (matrix_graph R).

Lemma graph_inj {m n} (f g : V m ~{Sets}~> V n) :
  graph R f ≈[RelR R] graph R g → f ≈[Sets] g.
Proof.
  intros E x. apply (vout R). apply (E x (g x)). apply (vin R). reflexivity.
Qed.

(** Faithful itself shares the hom universe of source and target.
    State injectivity separately so small rigs can use it as well. *)
Lemma matrix_graph_inj {m n} (f g : Matrix R m n) :
    fmap[Mat_RelR R] f ≈[RelR R] fmap[Mat_RelR R] g → f ≈[Mat R] g.
Proof.
  intros E i j.
  pose proof (graph_inj (act R f) (act R g) E (delta R i) j) as H.
  exact (transitivity (symmetry (fin_sum_delta_l R i (fun k => f k j)))
    (transitivity H (fin_sum_delta_l R i (fun k => g k j)))).
Qed.

#[export] Instance Mat_RelR_Faithful : Faithful (Mat_RelR R).
Proof. constructor. exact (@matrix_graph_inj). Qed.

Definition linear {m n} (f : V m ~{Sets}~> V n) :=
  (∀ j, f (fun _ => rig_zero R) j ≈ rig_zero R) *
  (∀ (x y : V m) j, f (fun i => rig_add R (x i) (y i)) j ≈ rig_add R (f x j) (f y j)) *
  (∀ (a : K) (x : V m) j, f (fun i => rig_mul R a (x i)) j ≈ rig_mul R a (f x j)).

Lemma action_linear {m n} (M : Matrix R m n) : linear (act R M).
Proof.
  split; [split|].
  - intro j. etransitivity; [|apply (fin_sum_zero R (n:=m))].
    apply fin_sum_respects. intro i. apply rig_mul_zero_l.
  - intros x y j. etransitivity; [|apply fin_sum_add].
    apply fin_sum_respects. intro i. apply rig_distr_r.
  - intros a x j. etransitivity; [|symmetry; apply fin_sum_mul_l].
    apply fin_sum_respects. intro i. apply rig_mul_assoc.
Qed.

Lemma linear_sum {m n} (f : V m ~{Sets}~> V n) (H : linear f)
    {k} (v : Fin.t k → V m) j :
  f (fun i => fin_sum R (fun l => v l i)) j ≈ fin_sum R (fun l => f (v l) j).
Proof.
  destruct H as [[Z A] S]. induction k; cbn.
  - apply Z.
  - rewrite (A (v Fin.F1) (fun i => fin_sum R (fun l => v (Fin.FS l) i)) j).
    apply rig_add_respects; [reflexivity|apply (IHk (fun l => v (Fin.FS l)))].
Qed.

Definition coefficients {m n} (f : V m ~{Sets}~> V n) : Matrix R m n :=
  fun i => f (delta R i).

Lemma linear_action {m n} (f : V m ~{Sets}~> V n) (H : linear f) :
    f ≈[Sets] act R (coefficients f).
Proof.
  intros x j. pose (v := fun i k => rig_mul R (x i) (delta R i k)).
  transitivity (f (fun k => fin_sum R (fun i => v i k)) j).
  - apply (proper_morphism f x (fun k => fin_sum R (fun i => v i k))).
    intro k. symmetry. apply fin_sum_delta_r.
  - rewrite (linear_sum f H v j). apply fin_sum_respects. intro i.
    exact (snd H (x i) (delta R i) j).
Qed.

Theorem graph_image {m n} (P : RelHom R m n) :
    { M : Matrix R m n & fmap[G] M ≈[RelR R] P } ↔
    { f : V m ~{Sets}~> V n & linear f * (graph R f ≈[RelR R] P) }.
Proof.
  split.
  - intros [M E]. exists (act R M). split; [apply action_linear|exact E].
  - intros [f [H E]]. exists (coefficients f). transitivity (graph R f); [|exact E].
    intros x y. split; intro D; apply (vin R).
    + transitivity (action R (coefficients f) x); [exact (linear_action f H x)|apply (vout R), D].
    + transitivity (f x); [symmetry; exact (linear_action f H x)|apply (vout R), D].
Qed.

(** Rel uses Leibniz equality, whereas the diagonal of RelR identifies
    equivalent representatives. The square therefore has the setoid
    diagonals down its sides. Its top edge is the ordinary graph, its
    bottom edge the underlying predicate of the setoid graph. *)
Definition underlying_relation {m n} (P : RelHom R m n) :
  carrier (V m) ~{Rel}~> carrier (V n) := fun x y => P x y.

Definition raw_graph {m n} (f : V m ~{Sets}~> V n) :
  carrier (V m) ~{Rel}~> carrier (V n) :=
  @fmap Coq Rel Relation_Functor (carrier (V m)) (carrier (V n)) (fun x => f x).

Lemma graph_square {m n} (M : Matrix R m n) :
  underlying_relation (diagonal R n) ∘[Rel] raw_graph (act R M)
    ≈ underlying_relation (fmap[G] M) ∘[Rel] underlying_relation (diagonal R m).
Proof.
  intros x y. split.
  - intros [z [E H]]. destruct E. exists x. split; [apply (vin R); reflexivity|exact H].
  - intros [z [E H]]. exists (action R M x). split; [constructor|].
    apply (vin R). transitivity (action R M z).
    + exact (proper_morphism (act R M) _ _ (vout R E)).
    + apply (vout R), H.
Qed.

Lemma graph_saturation {m n} (M : Matrix R m n) :
  underlying_relation (fmap[G] M) ≈[Rel]
    underlying_relation (diagonal R n) ∘[Rel] raw_graph (act R M).
Proof.
  intros x y. split.
  - intro H. exists (action R M x). split; [constructor|exact H].
  - intros [z [E H]]. destruct E. exact H.
Qed.
End Graphs.

(** Eager checks across the universe boundary: Nat_Rig uses equality
    in Set, whereas the type of predicates on rows contains Prop. *)
Check (Mat_RelR Nat_Rig).
Check (@matrix_graph_inj Nat_Rig).
Check (@graph_image Nat_Rig).
