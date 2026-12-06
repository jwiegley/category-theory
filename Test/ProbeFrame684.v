Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Proset.
Require Import Category.Instance.Props.Heyting.
Require Import Category.Structure.Complete.
Require Import Category.Structure.Lattice.
Require Import Category.Structure.Lattice.Complete.
Require Import Category.Structure.HeytingAlgebra.
Require Import Category.Structure.Frame.
Require Import Stdlib.Classes.RelationClasses.
Require Import Stdlib.Relations.Relation_Definitions.

(** #684. Use the same relation on both sides. The input to the first
    construction is exactly what the quantale application provides. *)
Section Bounds.
Context {A : Type} (R : relation A) {I : Type} (f : I → A).

Example p684_meet_from_joins (J : HasAllJoins R) :
  IsGLB R f (projT1 (J _ (lower_bounds R f))) :=
  projT2 (all_meets_of_joins J I f).

Example p684_join_from_meets (M : HasAllMeets R) :
  IsLUB R f (projT1 (M _ (lower_bounds (op_rel R) f))) :=
  projT2 (all_joins_of_meets M I f).

Example p684_poset_round_trip (anti : ∀ x y, R x y → R y x → x = y)
  (J : HasAllJoins R) :
  projT1 (all_joins_of_meets (all_meets_of_joins J) I f) = projT1 (J I f).
Proof. destruct (join_round_trip J f) as [h k]. now apply anti. Qed.
End Bounds.

(** Index levels may exceed the carrier level. Use the actual existing
    data interfaces on both sides, at that same index. *)
Definition p684_large_index@{j +| Set < j +} (R : relation bool) :
  HasAllMeets@{Set _ j _ _} R ↔ HasAllJoins@{Set _ _ j _ _} R :=
  complete_iff_cocomplete R.

Definition p684_same_category@{a i h r +} {A : Type@{a}} {R : relation A}
  (P : PreOrder R) :
  @Complete@{r i h a} (Proset P) ↔ @Cocomplete@{r i h a} (Proset P) :=
  proset_complete_iff_cocomplete P.

(** An actual round trip need not recover the original choice. In the
    indiscrete preorder on propositions every element is an upper bound.
    Choose existential quantification for joins. Its empty join is false,
    but every proposition (in particular True) is among the lower bounds
    used to compute the round-trip value. *)
Definition p684_indiscrete : HasAllJoins (fun _ _ : Prop => True) :=
  fun I (f : I → Prop) => (ex f; ((fun _ => Logic.I), (fun _ _ => Logic.I))).

Example p684_distinct_choices :
  let f := fun _ : Empty_set => True in
  let j := projT1 (p684_indiscrete Empty_set f) in
  let k := projT1 (all_joins_of_meets (all_meets_of_joins p684_indiscrete) Empty_set f) in
  j <> k.
Proof.
  intros f j k e. assert (h : k).
  { exists (True; fun _ => Logic.I). exact Logic.I. }
  rewrite <- e in h. destruct h as [[] _].
Qed.

(** In the preorder of propositions, a meet is universal quantification.
    Its derived join of upper bounds has the same truth conditions as an
    existential, even though the two operations are not definitionally equal. *)
Definition p684_foralls : HasAllMeets (fun p q : Prop => p → q) :=
  fun I f => ((∀ i, f i); ((fun i h => h i), (fun q k h i => k i h))).

Example p684_meet_of_upper_bounds {I : Type} (f : I → Prop) :
  projT1 (all_joins_of_meets p684_foralls I f) <-> ex f.
Proof.
  destruct (projT2 (all_joins_of_meets p684_foralls I f)) as [upper least]. split.
  - apply least. intro i; exact (@ex_intro I f i).
  - intros [i h]. exact (upper i h).
Qed.

(** Propositions ordered by entailment. Joins are existential quantifiers
    in Prop, not sigma types that could select an index from mere truth. *)
Definition p684_prop_joins : LatticeJoins Props_Heyting.
Proof.
  refine (@lattice_joins_of_sup Props_Heyting (fun I (f : I → Prop) => ex f) _ _).
  - intros I f i. apply (snd (props_heyting_order _ _)). exact (@ex_intro I f i).
  - intros I f q h. apply (snd (props_heyting_order _ _)). intros [i hi].
    exact (fst (props_heyting_order (f i) q) (h i) hi).
Defined.

Example p684_forward {I : Type} (p : Prop) (f : I → Prop) :
  (p /\ ex f) <-> ex (fun i => p /\ f i).
Proof. exact (frame_distrib (frame_of_complete_heyting Props_Heyting p684_prop_joins) p f). Qed.

Example p684_empty_meet : lattice_inf p684_prop_joins (fun i : Empty_set => match i with end).
Proof.
  apply (fst (props_heyting_order True _)).
  - apply (snd (lattice_inf_spec p684_prop_joins _) True). intros [].
  - exact Logic.I.
Qed.

(** Supply the infinitary law directly, without constructing the frame
    from an implication. Read the reconstructed implication at unequal
    operands in both orders. *)
Definition p684_prop_frame : Frame Props_Heyting.
Proof.
  refine {| frame_joins := p684_prop_joins |}. intros I p f.
  change ((p /\ ex f → ex (fun i => p /\ f i)) /\ (ex (fun i => p /\ f i) → p /\ ex f)).
  split.
  - intros [hp [i hi]]. exists i. exact (conj hp hi).
  - intros [i [hp hi]]. split; [exact hp|exact (ex_intro f i hi)].
Defined.

Example p684_recovered_lattice : @hey_lattice (complete_heyting_of_frame p684_prop_frame) =
  @hey_lattice Props_Heyting := eq_refl.

Example p684_recovered_implication (p q : Prop) :
  hey_impl (complete_heyting_of_frame p684_prop_frame) p q <-> (p → q).
Proof.
  split.
  - intros h hp. exact (fst (props_heyting_order _ _)
      (frame_implication_eval p684_prop_frame p q) (conj h hp)).
  - intro h. apply (fst (props_heyting_order True _)).
    + apply (fst (frame_transposition p684_prop_frame True p q)).
      apply (snd (props_heyting_order _ _)). intros [_ hp]. exact (h hp).
    + exact Logic.I.
Qed.

Example p684_unequal_operands :
  hey_impl (complete_heyting_of_frame p684_prop_frame) False True /\
  ~ hey_impl (complete_heyting_of_frame p684_prop_frame) True False.
Proof.
  split.
  - apply (proj2 (p684_recovered_implication False True)); exact (fun _ => Logic.I).
  - intro h. exact (proj1 (p684_recovered_implication True False) h Logic.I).
Qed.

(** The comprehension needs room for both its point and its comparison.
    The converse introduces no global ceiling beyond these size conditions. *)
Definition p684_converse_levels@{o p q i s t | o <= q, p <= q, o <= i, p <= i,
                                               i < s, i <= t, t <= s}
  {L : SetoidLattice@{o p q}} (F : Frame@{i s t o p q} L) : HeytingAlgebra@{o p q} :=
  complete_heyting_of_frame F.

(** Joins indexed in [Set] suffice here even when the third lattice
    universe is strictly larger. Use the comparison at the original formula. *)
Example p684_comparison_levels@{q + | Set < q +} (H : HeytingAlgebra@{Set Set q})
  (J : LatticeJoins@{q Set Set Set Set q} H) (a b : carrier H) :
  frame_implication (frame_of_complete_heyting H J) a b ≈ hey_impl H a b :=
  hey_frame_implication H J a b.
