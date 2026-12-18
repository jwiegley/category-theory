Require Import Category.Lib.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Powerset.
Require Import Category.Instance.Powerset.
Require Import Category.Instance.SimplicialComplex.FiniteSubsets.
Require Import Category.Instance.SimplicialComplex.

Section SingletonClosure.
Context (V : SetoidObject).
Local Abbreviation Sub := (carrier (Powerset_Prop_obj V)).

Definition singleton_face (S : Sub) : Prop :=
  ex (fun v : V => forall x, S x <-> Powerset_Prop_singleton_map v x).

Lemma singleton_face_respects (S T : Sub) (e : S ≈ T) :
  singleton_face S <-> singleton_face T.
Proof.
  split; intros [v h]; exists v; intro x; split; intro hx.
  - apply (proj1 (h x)), (proj2 (e x)); exact hx.
  - apply (proj1 (e x)), (proj2 (h x)); exact hx.
  - apply (proj1 (h x)), (proj1 (e x)); exact hx.
  - apply (proj2 (e x)), (proj2 (h x)); exact hx.
Qed.

Lemma singleton_face_singleton (v : V) : singleton_face (Powerset_Prop_singleton_map v).
Proof. exists v; intro x; reflexivity. Qed.

Lemma singleton_face_inhabited (S : Sub) : singleton_face S -> subset_inhabited S.
Proof.
  intros [v h]; exists v; apply (proj2 (h v)); apply Powerset_squash_intro; reflexivity.
Qed.

Lemma singleton_face_finite (S : Sub) : singleton_face S -> subset_finitely_bounded S.
Proof.
  intros [v h]; apply (proj2 (subset_finitely_bounded_respects S _ h)).
  apply subset_finitely_bounded_singleton.
Qed.

Lemma singleton_face_down (S T : Sub) :
  singleton_face S -> subset_le T S -> subset_inhabited T -> singleton_face T.
Proof.
  intros [v h] sub [x hx]; exists x; intro y; split.
  - intro hy.
    assert (sy : Powerset_squash (@equiv _ (is_setoid V) v y)) by exact (proj1 (h y) (sub y hy)).
    assert (sx : Powerset_squash (@equiv _ (is_setoid V) v x)) by exact (proj1 (h x) (sub x hx)).
    apply sy; intro e1; apply sx; intro e2; apply Powerset_squash_intro.
    transitivity v; [symmetry; exact e2|exact e1].
  - intro hy; change (Powerset_squash (x ≈ y)) in hy.
    apply hy; intro e; exact (proj1 (proper_morphism T x y e) hx).
Qed.

End SingletonClosure.

Section SingletonClosureConstruction.
Context (K : PreSimplicialComplex).
Local Abbreviation V := (sc_vertices K).

Definition sc_closure_pre : PreSimplicialComplex.
Proof using K.
  unshelve refine {| sc_vertices := V; sc_data := {| fixed_face :=
    fun S => sc_face K S \/ singleton_face V S |} |}.
  - intros S T e; split; intros [h|h].
    + left; exact (proj1 (sc_face_respects K S T e) h).
    + right; exact (proj1 (singleton_face_respects V S T e) h).
    + left; exact (proj2 (sc_face_respects K S T e) h).
    + right; exact (proj2 (singleton_face_respects V S T e) h).
  - intros S [h|h]; [exact (sc_face_inhabited K S h)|exact (singleton_face_inhabited V S h)].
  - intros S [h|h]; [exact (sc_face_finite K S h)|exact (singleton_face_finite V S h)].
  - intros S T [h|h] sub inh; [left; exact (sc_face_down K S T h sub inh)|right; exact (singleton_face_down V S T h sub inh)].
Defined.

Definition sc_closure : SimplicialComplex.
Proof using K.
  refine {| sc_pre := sc_closure_pre |}.
  intro v; right; apply singleton_face_singleton.
Defined.

Lemma sc_closure_contains S : sc_face K S -> sc_face sc_closure S.
Proof using K. intro h; left; exact h. Qed.
Lemma sc_closure_least (F : carrier (Powerset_Prop_obj V) -> Prop)
  (F_respects : Proper (equiv ==> iff) F)
  (F_singleton : ∀ v : V, F (Powerset_Prop_singleton_map v))
  (F_contains : ∀ S, sc_face K S -> F S) :
  ∀ S, sc_face sc_closure S -> F S.
Proof using K.
  intros S [h|[v eqS]].
  - exact (F_contains S h).
  - apply (proj2 (F_respects S _ eqS)), F_singleton.
Qed.
End SingletonClosureConstruction.
