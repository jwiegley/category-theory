Require Import Category.Lib.
Require Import Category.Lib.TList.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Construction.Opposite.
Require Import Category.Functor.Opposite.
Require Import Category.Construction.Free.Quiver.
Require Import Category.Theory.Diagram.
Require Import Category.Structure.Cone.
Require Import Category.Structure.Limit.
Require Import Category.Structure.Limit.Preservation.
Require Import Category.Structure.Pushout.

(** * Seven Sketches, Example 6.33 and Exercise 6.35

    Display (6.34) has five vertices: D ← A → C ← B → Z. The next
    picture relabels D and C as X and Y. We retain the original names.
    The only choices are the three pushouts Q, R and S. *)
Module Example633.
Inductive Node := A | B | C | D | Z.
Inductive Edge : Node → Node → Type :=
| AD : Edge A D | AC : Edge A C | BC : Edge B C | BZ : Edge B Z.
Definition shape := Build_Quiver_Standard_Eq Node Edge.
Definition J := FreeOnQuiver shape.

Section Diagram.
Context {K : Category} (F : J ⟶ K) (P : HasPushouts K).

Definition arrow {i j : Node} (e : Edge i j) : i ~{J}~> j :=
  @tlist_singleton Node Edge i j e.

Let ad := fmap[F] (arrow AD).
Let ac := fmap[F] (arrow AC).
Let bc := fmap[F] (arrow BC).
Let bz := fmap[F] (arrow BZ).
Definition Q := pushout ad ac.
Definition R := pushout bc bz.
Definition S := pushout (pushout_in2 Q) (pushout_in1 R).

Let q := pushout_in1 S.
Let r := pushout_in2 S.
Definition leg (i : Node) : F i ~{K}~> pushout_apex S :=
  match i as j return F j ~{K}~> pushout_apex S with
  | A => (q ∘ pushout_in1 Q) ∘ ad
  | D => q ∘ pushout_in1 Q
  | C => q ∘ pushout_in2 Q
  | B => (r ∘ pushout_in2 R) ∘ bz
  | Z => r ∘ pushout_in2 R
  end.

Lemma edge_commutes {i j : Node} (e : Edge i j) :
  leg j ∘ fmap[F] (arrow e) ≈ leg i.
Proof.
  destruct e; cbn [leg]; fold ad ac bc bz.
  - reflexivity.
  - rewrite <- !comp_assoc, (pushout_commutes Q). reflexivity.
  - unfold q, r. rewrite (pushout_commutes S), <- !comp_assoc, (pushout_commutes R). reflexivity.
  - reflexivity.
Qed.

Lemma path_commutes {i j : J} (p : i ~{J}~> j) : leg j ∘ fmap[F] p ≈ leg i.
Proof.
  transitivity (leg j ∘[K] dpath (DiagramOfFunctor F) p).
  - apply compose_respects; [reflexivity | symmetry; apply dpath_of_functor].
  - induction p as [|i m e p IH].
    + simpl. cat.
    + cbn [dpath]. etransitivity; [apply comp_assoc |].
      transitivity (leg m ∘ fmap[F] (arrow e)).
      * apply compose_respects; [exact IH | reflexivity].
      * exact (edge_commutes e).
Qed.

Definition cocone : Cocone F :=
  @Build_Cone (J^op) (K^op) (F^op) (pushout_apex S)
    (@Build_ACone (J^op) (K^op) (pushout_apex S) (F^op) leg
       (fun i j p => path_commutes p)).

Section Competitor.
Context (N : Cocone F).
Let n := cocone_inj N.
Lemma over_Q : n D ∘ ad ≈ n C ∘ ac.
Proof. unfold n, ad, ac. now rewrite !cocone_inj_coherence. Qed.
Lemma over_R : n C ∘ bc ≈ n Z ∘ bz.
Proof. unfold n, bc, bz. now rewrite !cocone_inj_coherence. Qed.
Let u := pushout_med Q over_Q.
Let v := pushout_med R over_R.
Lemma over_S : u ∘ pushout_in2 Q ≈ v ∘ pushout_in1 R.
Proof. unfold u, v. now rewrite pushout_med_in2, pushout_med_in1. Qed.
Definition med := pushout_med S over_S.

Lemma med_legs (i : Node) : med ∘ leg i ≈ n i.
Proof.
  destruct i; cbn [leg]; unfold med, q, r;
    rewrite !comp_assoc, ?pushout_med_in1, ?pushout_med_in2;
    unfold u, v; rewrite ?pushout_med_in1, ?pushout_med_in2; try reflexivity.
  - exact (cocone_inj_coherence N (arrow AD)).
  - exact (cocone_inj_coherence N (arrow BZ)).
Qed.

Lemma med_unique (w : pushout_apex S ~{K}~> vertex_obj[N])
  (H : ∀ i : Node, w ∘ leg i ≈ n i) : med ≈ w.
Proof.
  apply pushout_med_unique.
  - symmetry. apply pushout_med_unique; rewrite <- comp_assoc; [apply (H D) | apply (H C)].
  - symmetry. apply pushout_med_unique; rewrite <- comp_assoc.
    + rewrite <- (pushout_commutes S). apply (H C).
    + apply (H Z).
Qed.
End Competitor.

Theorem universal : IsColimitCocone cocone.
Proof.
  intro N. exact (Build_Unique _ _ _ (med N) (med_legs N) (med_unique N)).
Qed.
End Diagram.
End Example633.

Definition example_6_33_is_colimit {K : Category} (F : Example633.J ⟶ K)
  (P : HasPushouts K) : IsAColimit F (pushout_apex (Example633.S F P)) :=
  colimitcocone_isacolimit (Example633.universal F P).
