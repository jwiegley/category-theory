Require Import Category.Lib.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Powerset.
Require Import Category.Instance.Powerset.
Require Import Category.Instance.Powerset.BooleanAlgebra.
Require Import Category.Instance.Powerset.Closed.
Require Import Category.Structure.Lattice.
Require Import Category.Structure.HeytingAlgebra.
Require Import Category.Structure.Frame.
Require Import Category.Structure.Cartesian.Closed.

(** * The complete Heyting algebra of subsets

    Awodey, §6.3, Example 6.10; Fong–Spivak, Example 1.87. Work on the
    existing powerset of respectful predicates; equality is pointwise
    logical equivalence, not equality of functions. Binary intersection
    distributes over arbitrary unions without deciding membership. Thus the
    frame criterion gives implication without assuming Boolean structure. *)
Section Subsets.
Universe o.
Context {X : SetoidObject@{o o}}.
Local Abbreviation Subset := (carrier (Powerset_Prop_obj X)).
Local Abbreviation L := (@powerset_lattice X).

Definition powerset_joins : LatticeJoins L.
Proof.
  refine (@lattice_joins_of_sup L (fun I f => @subset_union X I f) _ _).
  - intros I f i. apply (snd (powerset_lattice_le _ _)), (fst (subset_union_IsLUB f)).
  - intros I f x h. apply (snd (powerset_lattice_le _ _)), (snd (subset_union_IsLUB f)).
    intro i. exact (fst (powerset_lattice_le _ _) (h i)).
Defined.

Lemma subset_meet_union {I : Type} (a : Subset) (f : I → Subset) :
  subset_meet a (subset_union f) ≈ subset_union (fun i => subset_meet a (f i)).
Proof.
  intro x. split.
  - intro h. apply subset_meet_at in h as [ax [i fx]].
    exists i. apply subset_meet_at; now split.
  - intros [i h]. apply subset_meet_at in h as [ax fx].
    apply subset_meet_at. split; [exact ax|now exists i].
Qed.

Definition Powerset_Frame : Frame L :=
  {| frame_joins := powerset_joins; frame_distrib := @subset_meet_union |}.

Definition Powerset_CompleteHeyting := complete_heyting_of_frame Powerset_Frame.

Lemma powerset_inf_inter {I : Type} (f : I → Subset) :
  lattice_inf powerset_joins f ≈ subset_inter f.
Proof.
  destruct (lattice_inf_spec powerset_joins f) as [lower greatest].
  destruct (subset_inter_IsGLB f) as [lower' greatest'].
  apply (lattice_le_antisym L).
  - apply (snd (powerset_lattice_le _ _)), greatest'. intro i.
    exact (fst (powerset_lattice_le _ _) (lower i)).
  - apply greatest. intro i. exact (snd (powerset_lattice_le _ _) (lower' i)).
Qed.

(** The frame construction and the exponential of [Subsets X] are two
    right adjoints to the same meet. Compare their actual values using
    the transpositions, not a second definition of function space. *)
Lemma powerset_frame_exponent (Q R : Subset) :
  hey_impl Powerset_CompleteHeyting Q R ≈
  @exponent_obj (Subsets X) (@Subsets_Cartesian X) (@Powerset_Closed X) Q R.
Proof.
  apply (lattice_le_antisym L).
  - apply (snd (powerset_lattice_le _ _)), subset_impl_curry.
    exact (fst (powerset_lattice_le _ _) (hey_eval Powerset_CompleteHeyting Q R)).
  - apply (hey_curry Powerset_CompleteHeyting), (snd (powerset_lattice_le _ _)).
    apply subset_impl_uncurry. intros x h; exact h.
Qed.
End Subsets.
