Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Skeleton.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Powerset.
Require Import Category.Instance.Powerset.
Require Import Category.Instance.Powerset.BooleanAlgebra.
Require Import Category.Instance.Powerset.Closed.
Require Import Category.Instance.Powerset.Heyting.
Require Import Category.Instance.Proset.Skeletal.
Require Import Category.Structure.Lattice.
Require Import Category.Structure.Monoidal.Internal.Product.
Require Import Category.Structure.Monoidal.Preorder.Weak.
Require Import Category.Structure.Monoidal.Preorder.
Require Import Category.Structure.Quantale.
Require Import Category.Structure.Quantale.Cartesian.

(** * Intersection as tensor on the powerset

    Fong and Spivak, Seven Sketches, Exercises 2.35–2.36 (p. 54) and
    2.94 (p. 72). Work on [Subsets X] from Instance/Powerset.v: arrows
    are inclusions, not the membership-preserving and -reflecting maps
    of [EnsT] in Instance/Ens.v. The whole set and intersection already
    give the terminal object and products, as the empty set and union
    give the initial object and coproducts.

    At the powerset's own [≈], the answer to Exercise 2.94 is yes,
    without any extra principle. [WeakMeetQuantale] uses mutual inclusion
    for the object laws (Remark 2.3). The strict [SymmetricMonoidalPreorder]
    and [Quantale] instead ask for Leibniz equalities of objects. We give
    these too, under an explicit extensionality hypothesis on subsets.
    This is separate from the logical condition for material implication. *)
Section Powerset.
Universe o.
Context {X : SetoidObject@{o o}}.
Local Abbreviation Subset := (carrier (Powerset_Prop_obj X)).
Local Abbreviation P := (subset_le_preorder X).

Definition Powerset_WeakMonoidalPreorder : WeakSymmetricMonoidalPreorder P :=
  weak_preorder_of_symmetric
    (@CC_SymmetricMonoidal (Subsets X) (@Subsets_Cartesian X) (@Subsets_Terminal X)).

Lemma powerset_mutual_iff (A B : Subset) :
  mutual_order subset_le A B ↔ A ≈ B.
Proof.
  split.
  - intros [f g] x. exact (conj (f x) (g x)).
  - intro e. split; intro x; [exact (proj1 (e x))|exact (proj2 (e x))].
Qed.

(** ** Exercise 2.35: Definition 2.2 (a)–(d) on subsets *)
Lemma powerset_tensor_monotone (A A' B B' : Subset) :
  subset_le A A' → subset_le B B' → subset_le (subset_meet A B) (subset_meet A' B').
Proof. exact (weak_monotone Powerset_WeakMonoidalPreorder A A' B B'). Qed.

Lemma powerset_tensor_unit (A : Subset) :
  (subset_meet subset_top A ≈ A) * (subset_meet A subset_top ≈ A).
Proof.
  split; apply (fst (powerset_mutual_iff _ _)).
  - exact (weak_unit_left Powerset_WeakMonoidalPreorder A).
  - exact (weak_unit_right Powerset_WeakMonoidalPreorder A).
Qed.

Lemma powerset_tensor_assoc (A B C : Subset) :
  subset_meet (subset_meet A B) C ≈ subset_meet A (subset_meet B C).
Proof. exact (fst (powerset_mutual_iff _ _) (weak_assoc Powerset_WeakMonoidalPreorder A B C)). Qed.

Lemma powerset_tensor_comm (A B : Subset) : subset_meet A B ≈ subset_meet B A.
Proof. exact (fst (powerset_mutual_iff _ _) (weak_comm Powerset_WeakMonoidalPreorder A B)). Qed.

(** ** Exercise 2.94: the cartesian closed structure of #389 and the
    chosen unions of #382. The distributive law is #685's frame law
    applied to these very joins, including the empty one. *)
Definition Powerset_WeakMeetQuantale : WeakMeetQuantale P :=
  weak_meet_quantale_of_cartesian_closed (@Subsets_Terminal X) (@Subsets_Cartesian X)
    (@Powerset_Closed X) (@Subsets_HasAllJoins X).

Lemma powerset_tensor_join {I : Type} (A : Subset) (f : I → Subset) :
  subset_meet A (projT1 (wm_joins Powerset_WeakMeetQuantale I f)) ≈
  projT1 (wm_joins Powerset_WeakMeetQuantale I (fun i => subset_meet A (f i))).
Proof. exact (subset_meet_union A f). Qed.

Lemma powerset_residual_at (A B : Subset) (x : carrier X) :
  wm_hom Powerset_WeakMeetQuantale A B x <-> (A x → B x).
Proof. exact (subset_impl_at A B x). Qed.

(** For fixed [A], the formula [(X ∖ A) ∪ B] works for every [B] exactly
    when membership in [A] satisfies excluded middle in Prop. Necessity
    already follows by taking [B := A]. *)
Lemma powerset_residual_complement_iff (A : Subset) :
  (∀ B, wm_hom Powerset_WeakMeetQuantale A B ≈ subset_join (subset_complement A) B) ↔
  (∀ x, A x \/ ~ A x).
Proof.
  split.
  - intros h x. pose proof (proj2 (powerset_residual_at A A x) (fun a => a)) as e.
    destruct (proj1 (subset_join_at _ _ x) (proj1 (h A x) e)); [right|left]; assumption.
  - exact (subset_impl_complement_union A).
Qed.

(** Extensionality is equivalent to *skeletality* of this preorder.
    We do not claim it necessary for arbitrary strict presentations. *)
Lemma powerset_ext_iff_skeletal :
  (∀ A B : Subset, A ≈ B → A = B) ↔ Skeletal (Subsets X).
Proof using X.
  destruct (Proset_Skeletal_iff_Antisymmetric P) as [anti sk]. split.
  - intro ext. apply sk. intros A B f g.
    exact (ext A B (fst (powerset_mutual_iff A B) (conj f g))).
  - intros s A B e. destruct (snd (powerset_mutual_iff A B) e) as [f g].
    exact (anti s A B f g).
Qed.

Section Strict.
Context (ext : ∀ A B : Subset, A ≈ B → A = B).

Definition Powerset_MonoidalPreorder : SymmetricMonoidalPreorder P :=
  smp_of_symmetric (fst powerset_ext_iff_skeletal ext)
    (@CC_SymmetricMonoidal (Subsets X) (@Subsets_Cartesian X) (@Subsets_Terminal X)).

Definition Powerset_Quantale : Quantale P :=
  quantale_of_cartesian_closed (@Subsets_Terminal X) (@Subsets_Cartesian X)
    (@Powerset_Closed X) (fst powerset_ext_iff_skeletal ext) (@Subsets_HasAllJoins X).

Definition Powerset_Quantale_meet : QuantaleMeet Powerset_Quantale :=
  cartesian_meet_tensor (@Subsets_Terminal X) (@Subsets_Cartesian X).
End Strict.
End Powerset.

(** ** Exercise 2.36: predicates over the naturals

    Take [X] to be the discrete setoid on [nat]. Every predicate is
    respectful, and its inclusion order is pointwise implication. The
    book's identification is the powerset setoid's own equivalence:
    mutual implication at each number, not equality of functions. *)
Section NatPredicates.
Local Abbreviation N := (@Build_SetoidObject nat (eq_Setoid nat)).

Definition nat_predicate_subset (p : nat → Prop) : carrier (Powerset_Prop_obj N).
Proof.
  refine (@Build_SetoidMorphism _ (is_setoid N) _ (is_setoid Powerset_Prop_truth) p _).
  intros n m []; reflexivity.
Defined.

Definition NatPredicates_WeakMonoidalPreorder :
  WeakSymmetricMonoidalPreorder (subset_le_preorder N) := @Powerset_WeakMonoidalPreorder N.
Local Abbreviation unitN := (weak_unit NatPredicates_WeakMonoidalPreorder).
Local Abbreviation tensorN := (weak_tensor NatPredicates_WeakMonoidalPreorder).

Lemma nat_predicate_order (p q : nat → Prop) :
  subset_le (nat_predicate_subset p) (nat_predicate_subset q) <-> (∀ n, p n → q n).
Proof. reflexivity. Qed.

Lemma nat_predicate_mutual_iff (p q : nat → Prop) :
  mutual_order subset_le (nat_predicate_subset p) (nat_predicate_subset q) <->
  (∀ n, p n <-> q n).
Proof.
  destruct (powerset_mutual_iff (nat_predicate_subset p) (nat_predicate_subset q)) as [f g].
  split; [exact f|exact g].
Qed.

Lemma nat_predicate_unit_at (n : nat) : unitN n <-> True.
Proof. exact (@subset_top_at N n). Qed.

Lemma nat_predicate_tensor_at (p q : nat → Prop) (n : nat) :
  tensorN (nat_predicate_subset p) (nat_predicate_subset q) n <-> p n /\ q n.
Proof. exact (subset_meet_at (nat_predicate_subset p) (nat_predicate_subset q) n). Qed.

Section Laws.
Context (p q r : nat → Prop).
Local Abbreviation A := (nat_predicate_subset p).
Local Abbreviation B := (nat_predicate_subset q).
Local Abbreviation C := (nat_predicate_subset r).

Lemma nat_predicate_tensor_monotone (p' q' : nat → Prop) :
  (∀ n, p n → p' n) → (∀ n, q n → q' n) →
  subset_le (tensorN A B) (tensorN (nat_predicate_subset p') (nat_predicate_subset q')).
Proof. exact (powerset_tensor_monotone A (nat_predicate_subset p') B (nat_predicate_subset q')). Qed.

Lemma nat_predicate_tensor_respects (p' q' : nat → Prop) :
  (∀ n, p n <-> p' n) → (∀ n, q n <-> q' n) →
  tensorN A B ≈ tensorN (nat_predicate_subset p') (nat_predicate_subset q').
Proof.
  intros hp hq. exact (sl_meet_respects (@powerset_lattice N)
    A (nat_predicate_subset p') hp B (nat_predicate_subset q') hq).
Qed.

Lemma nat_predicate_tensor_unit : (tensorN unitN A ≈ A) * (tensorN A unitN ≈ A).
Proof. exact (powerset_tensor_unit A). Qed.

Lemma nat_predicate_tensor_assoc : tensorN (tensorN A B) C ≈ tensorN A (tensorN B C).
Proof. exact (powerset_tensor_assoc A B C). Qed.

Lemma nat_predicate_tensor_comm : tensorN A B ≈ tensorN B A.
Proof. exact (powerset_tensor_comm A B). Qed.
End Laws.
End NatPredicates.
