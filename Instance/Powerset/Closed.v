Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Adjunction.
Require Import Category.Adjunction.Compose.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Powerset.
Require Import Category.Instance.Sets.Powerset.Universal.
Require Import Category.Instance.Powerset.
Require Import Category.Instance.Powerset.Quantifier.
Require Import Category.Instance.Powerset.BooleanAlgebra.
Require Import Category.Structure.BooleanAlgebra.Closed.
Require Import Category.Structure.Cartesian.Closed.
Require Import Category.Structure.Thin.Closed.

(** * Exponentials of subsets (Mac Lane IV.6, Exercise 1a)

    Fix a predicate [Q] and restrict along its comprehension mono [i].
    Restriction has two adjoints. Composing those adjunctions gives
    [∃ᵢ Δᵢ ⊣ ∀ᵢ Δᵢ] on the inclusion order of the original setoid
    (Riehl, Example 4.5.1 and Exercise 4.5.i; §4.6 in the online text). The left side is meet
    with [Q]; the right side is implication out of [Q]. No decision on
    membership, nor an equality between extensionally equal predicates,
    is needed. *)
Section PowersetClosure.
Universe o.
Context {X : SetoidObject@{o o}}.
Local Abbreviation Subset := (carrier (Powerset_Prop_obj X)).

Section Comprehension.
Context (Q : Subset).
Let i := Powerset_subset_incl Q.

Definition subset_quantifier_adjunction :
  (DirectImage i ◯ InverseImage i) ⊣ (DualImage i ◯ InverseImage i) :=
  Adjunction_Compose (substitution_forall_adjunction i) (exists_substitution_adjunction i).

Definition subset_exists_restrict (P : Subset) : Subset :=
  Powerset_Prop_image i (Powerset_Prop_preimage i P).

Definition subset_impl (R : Subset) : Subset :=
  Powerset_Prop_dual i (Powerset_Prop_preimage i R).

Lemma subset_meet_exists (P : Subset) : subset_meet P Q ≈ subset_exists_restrict P.
Proof.
  intro x; change (subset_meet P Q x <-> subset_exists_restrict P x).
  rewrite subset_meet_at; split.
  - intros [px qx]. apply Powerset_squash_intro.
    exists (existT Q x qx); split; [exact px|reflexivity].
  - intro h. refine (h (P x /\ Q x) _). intros [[y qy] [py e]].
    exact (conj (proj1 (proper_morphism P y x e) py) (proj1 (proper_morphism Q y x e) qy)).
Qed.

Lemma subset_impl_at (R : Subset) (x : carrier X) : subset_impl R x <-> (Q x -> R x).
Proof.
  split.
  - intros h qx; exact (h (existT Q x qx) (quant_refl x)).
  - intros h [y qy] e. apply (proj2 (proper_morphism R y x e)), h.
    exact (proj1 (proper_morphism Q y x e) qy).
Qed.

(** Transpose along the composite adjunction, using the identified meet
    as source. Thus the two directions act on inclusions; thinness alone
    could not produce either of them. *)
Definition subset_impl_curry (P R : Subset) (h : subset_le (subset_meet P Q) R) :
  subset_le P (subset_impl R) :=
  to (@adj _ _ _ _ subset_quantifier_adjunction P R)
    (fun x e => h x (proj2 (subset_meet_exists P x) e)).

Definition subset_impl_uncurry (P R : Subset) (h : subset_le P (subset_impl R)) :
  subset_le (subset_meet P Q) R :=
  fun x e => from (@adj _ _ _ _ subset_quantifier_adjunction P R) h x
               (proj1 (subset_meet_exists P x) e).
End Comprehension.

Definition Powerset_Closed : @Closed (Subsets X) (@Subsets_Cartesian X) :=
  thin_closed_of_transposition (P := @Subsets_Cartesian X) (Subsets_thin X) subset_impl
    (fun p q r => subset_impl_curry q p r) (fun p q r => subset_impl_uncurry q p r).

(** Only membership in the antecedent [Q] needs to be decided to
    express implication as a union. The full Boolean algebra supplies
    this decision for every [Q] from propositional excluded middle. *)
Lemma subset_impl_complement_union (Q : Subset) (decQ : ∀ x, Q x \/ ~ Q x)
  (R : Subset) : subset_impl Q R ≈ subset_join (subset_complement Q) R.
Proof.
  intro x; change (subset_impl Q R x <-> subset_join (subset_complement Q) R x).
  rewrite subset_impl_at, subset_join_at. change ((Q x -> R x) <-> ~ Q x \/ R x).
  destruct (decQ x); tauto.
Qed.

Lemma powerset_boolean_impl (em : ∀ p : Prop, p \/ ~ p) (Q R : Subset) :
  subset_impl Q R ≈ boolean_impl (@Powerset_Boolean X em) Q R.
Proof. exact (subset_impl_complement_union Q (fun x => em (Q x)) R). Qed.
End PowersetClosure.
