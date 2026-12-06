Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Powerset.
Require Import Category.Instance.Sets.Powerset.Universal.
Require Import Category.Instance.Powerset.
Require Import Category.Structure.Lattice.
Require Import Category.Instance.Bool.
Require Import Category.Instance.Powerset.BooleanAlgebra.

(** Awodey's disjointness test uses an inequality, not equality to the
    complement.  In [2], false is disjoint from false but is not its complement. *)
Example p653_disjoint_not_complement :
  lattice_le Two_Boolean false (ba_compl Two_Boolean false) ∧
  ((false : carrier Two_Boolean) ≈ ba_compl Two_Boolean false → False).
Proof.
  destruct (ba_disjoint_iff Two_Boolean false false) as [_ le_of_disjoint].
  split; [apply le_of_disjoint; reflexivity|discriminate].
Qed.

(** Negation is a setoid map, but cannot be an arrow of [Bool] on [2]. *)
Example p653_negation_not_boolean (f : Two_Boolean ~{Bool}~> Two_Boolean) :
  boolean_map f ≈ ba_compl Two_Boolean → False.
Proof.
  intro h; pose proof (boolean_map_bot f) as z.
  pose proof (h false) as n; change (f false = false) in z;
    change (f false = true) in n; congruence.
Qed.

Section Flip.
Context (em : ∀ Q : Prop, Q \/ ~ Q).
Universe u.
Let X : SetoidObject@{u u} := sl_setoid Two_Boolean.
Let P : BooleanAlgebra := @Powerset_Boolean X em.
Local Abbreviation swap_subset := (Powerset_Prop_preimage (ba_compl Two_Boolean)).

(** Inverse image under Boolean negation exchanges the two atoms of P(2).
    Only preservation of the four lattice operations is needed to construct
    this arrow. *)
Let flip : P ~{Bool}~> P.
Proof.
  unshelve refine (@Build_BooleanHom P P (Powerset_Prop_comap (ba_compl Two_Boolean)) _ _ _ _).
  - intro b; change (@subset_bot X (negb b) <-> @subset_bot X b).
    rewrite !subset_bot_at; reflexivity.
  - intro b; change (@subset_top X (negb b) <-> @subset_top X b).
    rewrite !subset_top_at; reflexivity.
  - intros S T b; change (subset_join S T (negb b) <-> subset_join (swap_subset S) (swap_subset T) b).
    rewrite !subset_join_at; reflexivity.
  - intros S T b; change (subset_meet S T (negb b) <-> subset_meet (swap_subset S) (swap_subset T) b).
    rewrite !subset_meet_at; reflexivity.
Defined.

Let atom : carrier P := @Build_SetoidMorphism _ (is_setoid X) _ (is_setoid Powerset_Prop_truth)
  (fun b => b = true) (fun _ _ h => match h with eq_refl => conj (fun k => k) (fun k => k) end).

(** The two examples live in the same category, even though Prop-valued
    predicates require a universe above [Set].  Reading a truth value as a
    constant subset misses the singleton: its two memberships differ. *)
Let truth (b : bool) : carrier P :=
  @Build_SetoidMorphism _ (is_setoid X) _ (is_setoid Powerset_Prop_truth)
    (fun _ => b = true) (fun _ _ _ => conj (fun h => h) (fun h => h)).

Definition p653_truth_subsets : Two_Boolean ~{Bool}~> P.
Proof.
  unshelve refine (@Build_BooleanHom Two_Boolean P
    (@Build_SetoidMorphism _ (is_setoid (sl_setoid Two_Boolean))
      _ (is_setoid (sl_setoid P)) truth _) _ _ _ _).
  - intros b c h; change (b = c) in h; destruct h; reflexivity.
  - intro x; change (false = true <-> @subset_bot X x).
    rewrite subset_bot_at; intuition discriminate.
  - intro x; change (true = true <-> @subset_top X x).
    rewrite subset_top_at; intuition.
  - intros b c x. change ((b || c)%bool = true <-> subset_join (truth b) (truth c) x).
    rewrite subset_join_at; destruct b, c; cbn; intuition discriminate.
  - intros b c x. change ((b && c)%bool = true <-> subset_meet (truth b) (truth c) x).
    rewrite subset_meet_at; destruct b, c; cbn; intuition discriminate.
Defined.

Example p653_atom_not_constant (b : carrier Two_Boolean) :
  p653_truth_subsets b ≈ atom → False.
Proof. intro h; exact (Bool.diff_false_true (proj1 (h false) (proj2 (h true) eq_refl))). Qed.

Example p653_flip_moves_atom : flip ≈ id{Bool} → False.
Proof. intro h; exact (Bool.diff_false_true (proj1 (h atom false) eq_refl)). Qed.

Example p653_flip_square : flip ∘[Bool] flip ≈ id{Bool}.
Proof. intros S []; reflexivity. Qed.

Example p653_flip_complement : flip (ba_compl P atom) true.
Proof.
  apply (proj2 (boolean_map_compl flip atom true)). discriminate.
Qed.

Example p653_disjoint_subsets (S T : carrier P) :
  subset_le S (subset_complement T) ↔ subset_meet S T ≈ @subset_bot X.
Proof.
  destruct (ba_disjoint_iff P S T) as [disjoint_of_le le_of_disjoint].
  destruct (powerset_lattice_le S (subset_complement T)) as [subset_of_le le_of_subset].
  split; intro h.
  - apply disjoint_of_le, le_of_subset; exact h.
  - apply subset_of_le, le_of_disjoint; exact h.
Qed.
End Flip.

(** Category composition and units must also work when the three object
    universes are strictly different. *)
Section SeparateLevels.
Universes o p q.
Constraint o < p.
Constraint p < q.
Context (A B C : BooleanAlgebra@{o p q}).

Example p653_separate_universes (f : BooleanHom A B) (g : BooleanHom B C) :
  (g ∘[Bool] f) ∘[Bool] id{Bool} ≈ boolean_compose g f.
Proof. exact (@id_right Bool A C (g ∘[Bool] f)). Qed.
End SeparateLevels.

(** These closed universe binders require only the constraints of [SetoidLattice]
    and [BooleanHom], respectively. A proof that projects an [iffT] with
    monomorphic [fst] or [snd] would add an upper bound on [p]. *)
Example p653_uncapped_join@{o p q | o <= q, p <= q}
  (L : SetoidLattice@{o p q}) (x y z : carrier L)
  (hx : lattice_le L x z) (hy : lattice_le L y z) : lattice_le L (sl_join L x y) z.
Proof.
  destruct (lattice_join_le L x y z) as [_ upper]. apply upper; split; assumption.
Qed.

Example p653_uncapped_complement@{o p q | o <= p, p <= q}
  {A B : BooleanAlgebra@{o p q}} (f : BooleanHom A B) (x : carrier A) :
  f (ba_compl A x) ≈ ba_compl B (f x) := boolean_map_compl f x.

(** Subset inclusion likewise adds no upper bound on the points' universe. *)
Example p653_uncapped_inclusion@{o + | Set < o}
  {X : SetoidObject@{o o}} (S T : carrier (Powerset_Prop_obj X)) :
  lattice_le powerset_lattice S T ↔ subset_le S T := powerset_lattice_le S T.
