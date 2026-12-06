Require Import Category.Lib.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Powerset.
Require Import Category.Instance.Powerset.
Require Import Category.Structure.Lattice.
Require Import Category.Structure.BooleanAlgebra.

(** * The Boolean algebra of all subsets

    A subset is any respectful Prop-valued predicate, not a predicate equipped
    with a decision procedure.  Bounds, intersection, union, distributivity
    and negation are constructive.  The one classical law is that every point
    belongs to [S] or to its complement.  [Powerset_Boolean] takes ordinary
    propositional excluded middle explicitly; on an inhabited carrier the law
    for all subsets implies excluded middle in return. *)
Section Subsets.
Universe o.
Context {X : SetoidObject@{o o}}.
Local Abbreviation Subset := (carrier (Powerset_Prop_obj X)).

Lemma subset_meet_at (S T : Subset) (x : carrier X) :
  subset_meet S T x <-> S x /\ T x.
Proof.
  split; [intro h; exact (conj (h true) (h false))|].
  intros [hs ht] []; assumption.
Qed.

Lemma subset_join_at (S T : Subset) (x : carrier X) :
  subset_join S T x <-> S x \/ T x.
Proof.
  split.
  - intros [[] h]; [left|right]; exact h.
  - intros [h|h]; [exists true|exists false]; exact h.
Qed.

Lemma subset_bot_at (x : carrier X) : @subset_bot X x <-> False.
Proof. split; [intros [[] _]|intros []]. Qed.

Lemma subset_top_at (x : carrier X) : @subset_top X x <-> True.
Proof. split; [intros; exact I|intros _ []]. Qed.

Local Ltac membership :=
  repeat first [rewrite subset_meet_at | rewrite subset_join_at |
                rewrite subset_bot_at | rewrite subset_top_at].
Local Ltac pointwise :=
  match goal with |- @equiv _ _ ?p ?q => change (p <-> q) end; membership; tauto.

Definition powerset_lattice : SetoidLattice.
Proof using X.
  unshelve refine {| sl_setoid := Powerset_Prop_obj X;
    sl_bot := @subset_bot X; sl_join := @subset_join X;
    sl_top := @subset_top X; sl_meet := @subset_meet X |}.
  - intros S S' h T T' k x; destruct (h x), (k x); pointwise.
  - intros S S' h T T' k x; destruct (h x), (k x); pointwise.
  - intros S T U x; pointwise.
  - intros S T x; pointwise.
  - intros S x; pointwise.
  - intros S T U x; pointwise.
  - intros S T x; pointwise.
  - intros S x; pointwise.
  - intros S T x; pointwise.
  - intros S T x; pointwise.
Defined.

Lemma powerset_lattice_le (S T : Subset) :
  lattice_le powerset_lattice S T ↔ subset_le S T.
Proof.
  split.
  - intros h x sx. apply (proj2 (h x)) in sx.
    now apply subset_meet_at in sx as [_ tx].
  - intros h x; change (subset_meet S T x <-> S x); rewrite subset_meet_at.
    split; [apply proj1|intro sx; exact (conj sx (h x sx))].
Qed.

Definition subset_complement (S : Subset) : Subset.
Proof.
  refine (@Build_SetoidMorphism _ (is_setoid X) _ (is_setoid Powerset_Prop_truth)
    (fun x => ~ S x) _).
  intros x y h; pose proof (proper_morphism S x y h) as [f g]; split; intuition.
Defined.

Definition subset_complement_map : SetoidMorphism (Powerset_Prop_obj X) (Powerset_Prop_obj X).
Proof.
  refine (@Build_SetoidMorphism _ (is_setoid (Powerset_Prop_obj X))
    _ (is_setoid (Powerset_Prop_obj X)) subset_complement _).
  intros S T h x; change (~ S x <-> ~ T x); destruct (h x); tauto.
Defined.

Definition Powerset_Boolean (em : ∀ P : Prop, P \/ ~ P) : BooleanAlgebra.
Proof using X.
  unshelve refine {| ba_lattice := powerset_lattice; ba_compl := subset_complement_map |}.
  - intros S T U x. change (subset_meet S (subset_join T U) x <->
      subset_join (subset_meet S T) (subset_meet S U) x); membership; tauto.
  - intros S x. change (subset_meet S (subset_complement S) x <-> @subset_bot X x).
    membership; change (S x /\ ~ S x <-> False); tauto.
  - intros S x. change (subset_join S (subset_complement S) x <-> @subset_top X x).
    membership; split; [intros; exact I|intros; exact (em (S x))].
Defined.

Lemma subset_complement_cover_em (x : carrier X)
  (cover : ∀ S : Subset, subset_join S (subset_complement S) ≈ @subset_top X) :
  ∀ P : Prop, P \/ ~ P.
Proof.
  intro P. pose (S := @Build_SetoidMorphism _ (is_setoid X) _ (is_setoid Powerset_Prop_truth)
    (fun _ => P) (fun _ _ _ => conj (fun h => h) (fun h => h))).
  apply (proj1 (subset_join_at S (subset_complement S) x)).
  apply (proj2 (cover S x)), (proj2 (subset_top_at x)); exact I.
Qed.
End Subsets.
