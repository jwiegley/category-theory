From Stdlib Require Import List SetoidList.
Require Import Category.Lib.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Powerset.
Require Import Category.Instance.Powerset.
Require Import Category.Instance.Powerset.BooleanAlgebra.
Import ListNotations.

(** A finite bound is a finite list covering the subset, not an exact
    enumeration. The witnesses live in Prop: no choice or truncation axiom
    is needed to pass to a subset without deciding its membership. *)
Section FiniteBoundedSubsets.
Universe o.
Constraint Set < o.
Context {V : SetoidObject@{o o}}.
Local Abbreviation Sub := (carrier (Powerset_Prop_obj V)).

Definition subset_inhabited (S : Sub) : Prop :=
  ex (fun x : V => S x).
Definition subset_finitely_bounded (S : Sub) : Prop :=
  ex (fun l : list (carrier V) =>
    forall x : V, S x -> ex (fun y : V => In y l /\ inhabited (x ≈ y))).

Lemma subset_inhabited_respects (S T : Sub) (e : S ≈ T) :
  subset_inhabited S <-> subset_inhabited T.
Proof.
  split; intros [x hx]; exists x; [exact (proj1 (e x) hx) | exact (proj2 (e x) hx)].
Qed.

Lemma subset_finitely_bounded_respects (S T : Sub) (e : S ≈ T) :
  subset_finitely_bounded S <-> subset_finitely_bounded T.
Proof.
  split; intros [l hl]; exists l; intros x hx; apply hl;
    [exact (proj2 (e x) hx) | exact (proj1 (e x) hx)].
Qed.

Lemma subset_finitely_bounded_down (S T : Sub) :
  subset_le T S -> subset_finitely_bounded S -> subset_finitely_bounded T.
Proof. intros h [l hl]; exists l; intros x hx; exact (hl x (h x hx)). Qed.

Lemma subset_finitely_bounded_singleton (v : V) :
  subset_finitely_bounded (Powerset_Prop_singleton_map v).
Proof.
  exists [v]; intros x hx; exists v; split; [left; reflexivity |].
  change (Powerset_squash (v ≈ x)) in hx; apply hx; intro e; constructor; symmetry; exact e.
Qed.
End FiniteBoundedSubsets.

Section ImageAndUnion.
Universe o.
Constraint Set < o.
Context {V W : SetoidObject@{o o}}.
Local Abbreviation Sub := (carrier (Powerset_Prop_obj V)).

Lemma subset_finitely_bounded_join (S T : Sub) :
  subset_finitely_bounded S -> subset_finitely_bounded T ->
  subset_finitely_bounded (Powerset.subset_join S T).
Proof.
  intros [l hl] [r hr]; exists (l ++ r); intros x hx.
  apply subset_join_at in hx; destruct hx as [hs|ht].
  - destruct (hl x hs) as [y [hy eqv]]; exists y; split; [apply in_or_app; now left|exact eqv].
  - destruct (hr x ht) as [y [hy eqv]]; exists y; split; [apply in_or_app; now right|exact eqv].
Qed.

Lemma subset_inhabited_image (f : SetoidMorphism V W) (S : Sub) :
  subset_inhabited S -> subset_inhabited (Powerset_Prop_image f S).
Proof.
  intros [x hx]; exists (f x); apply Powerset_squash_intro.
  exists x; split; [exact hx|reflexivity].
Qed.

Lemma subset_finitely_bounded_image (f : SetoidMorphism V W) (S : Sub) :
  subset_finitely_bounded S -> subset_finitely_bounded (Powerset_Prop_image f S).
Proof.
  intros [l hl]; exists (List.map f l); intros y hy.
  apply hy; intros [x [hx eqxy]].
  destruct (hl x hx) as [z [hz [exz]]].
  exists (f z); split; [apply in_map; exact hz|].
  constructor; transitivity (f x); [symmetry; exact eqxy |].
  apply proper_morphism; exact exz.
Qed.
End ImageAndUnion.

Section ExactEnumeration.
Universe o.
Constraint Set < o.
Context {V : SetoidObject@{o o}} (S : carrier (Powerset_Prop_obj V)).
Context (dec : ∀ x : V, {S x} + {~ S x}).

Definition subset_exactly_enumerated : Prop :=
  ex (fun l : list (carrier V) =>
    forall x : V, S x <-> ex (fun y : V => In y l /\ inhabited (x ≈ y))).

Lemma bounded_has_exact_enumeration :
  subset_finitely_bounded S -> subset_exactly_enumerated.
Proof using dec.
  intros [l hl].
  pose (p := fun x : V => if dec x then true else false).
  exists (List.filter p l); intro x; split.
  - intro hx; destruct (hl x hx) as [y [hy [e]]].
    exists y; split; [|now constructor].
    apply filter_In; split; [exact hy|].
    unfold p; destruct (dec y) as [_|hn]; [reflexivity|].
    exfalso; apply hn; exact (proj1 (proper_morphism S x y e) hx).
  - intros [y [hy [e]]]. apply filter_In in hy; destruct hy as [_ hy].
    unfold p in hy; destruct (dec y) as [hs|hn]; [|discriminate].
    exact (proj2 (proper_morphism S x y e) hs).
Qed.

Lemma exact_enumeration_is_bounded : subset_exactly_enumerated -> subset_finitely_bounded S.
Proof. intros [l hl]; exists l; intros x hx; apply (proj1 (hl x)); exact hx. Qed.
End ExactEnumeration.

Section RemoveDuplicates.
Universe o.
Constraint Set < o.
Context {V : SetoidObject@{o o}}.
Context (dec_eq : ∀ x y : V, ((x ≈ y) + ((x ≈ y) -> False))%type).
Local Definition eq_inhabited (x y : V) : Prop := inhabited (x ≈ y).

Local Lemma eq_inhabited_equivalence : RelationClasses.Equivalence eq_inhabited.
Proof.
  constructor.
  - intro x; constructor; reflexivity.
  - intros x y [e]; constructor; now symmetry.
  - intros x y z [e] [e']; constructor; now transitivity y.
Qed.

Local Definition eq_inhabited_dec (x y : V) : {eq_inhabited x y} + {~ eq_inhabited x y}.
Proof using dec_eq.
  destruct (dec_eq x y) as [e|h]; [left; now constructor|right; intros [e]; exact (h e)].
Defined.

Local Fixpoint setoid_nodup (l : list (carrier V)) : list (carrier V) :=
  match l with
  | [] => []
  | x :: xs => x :: removeA eq_inhabited_dec x (setoid_nodup xs)
  end.

Local Lemma setoid_nodup_InA (l : list (carrier V)) (x : V) :
  InA eq_inhabited x (setoid_nodup l) <-> InA eq_inhabited x l.
Proof using dec_eq.
  induction l as [|a l IH]; simpl; [reflexivity|].
  rewrite !InA_cons, (removeA_InA eq_inhabited_equivalence), IH.
  split; [intros [e|[h _]]; [now left|now right]|].
  intros [e|h]; [now left|].
  destruct (eq_inhabited_dec a x) as [e|ne].
  - left; destruct e as [e]; constructor; now symmetry.
  - right; exact (conj h ne).
Qed.

Local Lemma setoid_nodup_unique (l : list (carrier V)) : NoDupA eq_inhabited (setoid_nodup l).
Proof using dec_eq.
  induction l as [|a l IH]; simpl; constructor.
  - rewrite (removeA_InA eq_inhabited_equivalence).
    intros [_ ne]; apply ne; constructor; reflexivity.
  - exact (removeA_NoDupA eq_inhabited_equivalence eq_inhabited_dec a IH).
Qed.

Local Lemma setoid_nodup_cover (l : list (carrier V)) (x : V) :
  (ex (fun y : V => In y (setoid_nodup l) /\ inhabited (x ≈ y))) <->
  ex (fun y : V => In y l /\ inhabited (x ≈ y)).
Proof using dec_eq.
  assert (mem : ∀ l', InA eq_inhabited x l' <-> ex (fun y : V => In y l' /\ inhabited (x ≈ y))).
  { intro l'; rewrite InA_alt; split; intros [y [h h']]; now exists y. }
  exact (iff_trans (iff_sym (mem _)) (iff_trans (setoid_nodup_InA l x) (mem _))).
Qed.
End RemoveDuplicates.

Section FiniteEnumeration.
Universe o.
Constraint Set < o.
Context {V : SetoidObject@{o o}} (S : carrier (Powerset_Prop_obj V)).
Context (dec_mem : ∀ x : V, {S x} + {~ S x}).
Context (dec_eq : ∀ x y : V, ((x ≈ y) + ((x ≈ y) -> False))%type).

Theorem finite_bound_iff_nodup_exact :
  subset_finitely_bounded S <->
  ex (fun l : list (carrier V) =>
    NoDupA (fun x y => inhabited (x ≈ y)) l /\
    forall x : V, S x <-> ex (fun y : V => In y l /\ inhabited (x ≈ y))).
Proof using dec_eq dec_mem.
  split.
  - intro h; destruct (bounded_has_exact_enumeration S dec_mem h) as [l hl].
    exists (setoid_nodup dec_eq l); split; [apply setoid_nodup_unique|].
    intro x; split.
    + intro hx; apply (proj2 (setoid_nodup_cover dec_eq l x)), (proj1 (hl x)); exact hx.
    + intro hx; apply (proj2 (hl x)), (proj1 (setoid_nodup_cover dec_eq l x)); exact hx.
  - intros [l [_ hl]]; exists l; intros x hx; apply (proj1 (hl x)); exact hx.
Qed.
End FiniteEnumeration.
