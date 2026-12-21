Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Adjunction.
Require Import Category.Instance.Poset.
Require Import Category.Instance.Proset.
Require Import Category.Instance.Proset.Order.
Require Import Category.Instance.Proset.Galois.
Require Import Category.Instance.Proset.Limit.
Require Import Category.Instance.Discrete.
Require Import Category.Adjunction.Continuity.
Require Import Category.Adjunction.Choice.
Require Import Category.Structure.Limit.
Require Import Category.Structure.Limit.Preservation.
Require Import Category.Structure.Lattice.Complete.
Require Import Stdlib.Classes.RelationClasses.
Require Import Stdlib.Relations.Relation_Definitions.

(** * Adjoint functor theorem for preorders and posets

    Awodey, Category Theory, §9.8 Example 9.32 (printed p. 254);
    Fong and Spivak, Seven Sketches, Proposition 1.111 and Theorem 1.115
    (printed pp. 31–32). A monotone map out of a preorder with chosen
    arbitrary joins has a right adjoint exactly when it preserves them.
    [right_value] is the join of the Type-indexed comprehension of all
    [a] with [F a ≤ b]. The Galois inequalities are proved directly;
    [GaloisAdjunction] gives a genuine categorical adjunction, transported
    along the identity-component isomorphism to the original functor.
    Preservation by a left adjoint is derived from
    [left_adjoint_preserves_colimits] and #422's existing
    [proset_colimit_iff_lub], not a new dictionary. The categorical
    preservation theorem itself obtains the left-adjoint case by duality.
    [CompletePoset] combines antisymmetry with #684's existing
    [HasAllJoins]; the main theorem needs no antisymmetry.

    The index universe for joins and preservation must be large enough
    to contain the domain's comprehension; their witnesses and the
    resulting [HasRightAdjoint] are Type-valued data, not choices from
    propositional existence. The meet/right-adjoint dual and the binary
    corollaries are [Instance/Pos/AFT/Meet.v] and [Binary.v].

    Seven Sketches Definition 1.93 calls a *binary* join discrepancy a
    generative effect, but the prose after Proposition 1.111 asserts that
    absence of such an effect is equivalent to having a right adjoint.
    This is false: the constant-true map from the one-point preorder to
    Bool preserves binary joins and does not preserve the empty join; it
    has no right adjoint. [Test/ProbePosetAFT737.v] checks that concrete
    counterexample. Following the issue owner's correction, the valid
    equivalence below names the stronger positive condition
    [NoArbitraryJoinEffect], which quantifies over all families including
    the empty one. No classical conversion from negated binary effects
    to arbitrary join preservation is asserted. *)
Section JoinAdjoint.
  Context {A B : Type} {R : relation A} {S : relation B}
    (P : PreOrder R) (Q : PreOrder S).
  Context (F : Proset P ⟶ Proset Q).

  Definition PreservesJoins : Type := forall (Ix : Type) (d : Ix -> A) m,
    IsLUB R d m -> IsLUB S (fun i => F (d i)) (F m).

  Definition left_adjoint_preserves_joins (U : Proset Q ⟶ Proset P)
      (Adj : F ⊣ U) : PreservesJoins.
  Proof.
    intros Ix d m h.
    pose (G := @DiscreteCat_Functor Ix (Proset P) d).
    pose (K := snd (proset_colimit_iff_lub P G m) h).
    pose (L := limitcone_limit _ (isalimit_limitcone K)).
    exact (fst (proset_colimit_iff_lub Q (F ◯ G) (F m))
      (preserves_colimit (left_adjoint_preserves_colimits Adj (DiscreteCat Ix) G) L)).
  Defined.

  Context (J : HasAllJoins R) (HF : PreservesJoins).

  Definition adjoint_index (b : B) := {a : A & S (F a) b}.
  Definition adjoint_family (b : B) : adjoint_index b -> A := comprehension _.
  Definition right_value (b : B) : A := projT1 (J _ (adjoint_family b)).
  Definition right_value_lub (b : B) : IsLUB R (adjoint_family b) (right_value b) :=
    projT2 (J _ (adjoint_family b)).

  Lemma right_value_monotone b b' : S b b' -> R (right_value b) (right_value b').
  Proof.
    intro Hbb'. apply (snd (right_value_lub b)). intros [a Ha].
    exact (fst (right_value_lub b')
      (existT _ a (@PreOrder_Transitive B S Q _ b b' Ha Hbb'))).
  Qed.

  Lemma right_value_to a b : S (F a) b -> R a (right_value b).
  Proof. intro Hab. exact (fst (right_value_lub b) (existT _ a Hab)). Qed.

  Lemma right_value_from a b : R a (right_value b) -> S (F a) b.
  Proof using HF.
    intro H. eapply (@PreOrder_Transitive B S Q _ (F (right_value b)) _).
    - exact (@fmap _ _ F a (right_value b) H).
    - apply (snd (HF _ (adjoint_family b) (right_value b) (right_value_lub b)) b).
      intros [x hx]. exact hx.
  Qed.

  Definition right_value_rule (a : A) (b : B) :
    S (F a) b <-> R a (right_value b) :=
    conj (right_value_to a b) (right_value_from a b).

  Definition join_galois : GaloisConnection R S := {|
    gal_l := F;
    gal_r := right_value;
    gal_mono_l := fun x y h => @fmap _ _ F x y h;
    gal_mono_r := fun x y h => right_value_monotone x y h;
    gal_to := right_value_to;
    gal_from := right_value_from
  |}.

  Definition right_functor : Proset Q ⟶ Proset P := GaloisFunctor_r P Q join_galois.
  Definition comparison : F ≈ GaloisFunctor_l P Q join_galois.
  Proof.
    refine (fun x => @iso_id (Proset Q) (F x); _).
    intros; apply (proset_thin Q).
  Defined.
  Definition right_adjunction : F ⊣ right_functor :=
    adjunction_along_left_iso comparison (GaloisAdjunction P Q join_galois).

End JoinAdjoint.

Section Criterion.
  Context {A B : Type} {R : relation A} {S : relation B}
    (P : PreOrder R) (Q : PreOrder S) (F : Proset P ⟶ Proset Q)
    (J : HasAllJoins R).
  Definition join_preserves_iff_right_adjoint : PreservesJoins P Q F ↔ HasRightAdjoint F.
  Proof using J.
    split.
    - intro HJ. exists (right_functor P Q F J HJ). exact (right_adjunction P Q F J HJ).
    - intros [U HU]. exact (left_adjoint_preserves_joins P Q F U HU).
  Defined.
End Criterion.

Definition CompletePoset {A : Type} {R : relation A} (_ : PreOrder R) : Type :=
  (@Antisymmetric A eq Poset.eq_equiv R * HasAllJoins R)%type.

Definition complete_poset_criterion {A B : Type} {R : relation A} {S : relation B}
    (P : PreOrder R) (Q : PreOrder S) (F : Proset P ⟶ Proset Q)
    (C : CompletePoset P) : PreservesJoins P Q F ↔ HasRightAdjoint F :=
  join_preserves_iff_right_adjoint P Q F (snd C).

Section Effects.
  Context {A B : Type} {R : relation A} {S : relation B}
    (P : PreOrder R) (Q : PreOrder S) (F : Proset P ⟶ Proset Q).
  Definition NoArbitraryJoinEffect : Type := forall (Ix : Type) (d : Ix -> A) m,
    IsLUB R d m -> forall n, (forall i, S (F (d i)) n) -> S (F m) n.
  Definition no_effect_iff_preserves : NoArbitraryJoinEffect ↔ PreservesJoins P Q F.
  Proof.
    split.
    - intros NE Ix d m Hm. split.
      + intro i. exact (@fmap _ _ F (d i) m (fst Hm i)).
      + intros n Hn. exact (NE Ix d m Hm n Hn).
    - intros PJ Ix d m Hm n Hn. exact (snd (PJ Ix d m Hm) n Hn).
  Defined.
  Definition no_effect_iff_left_adjoint (J : HasAllJoins R) :
    NoArbitraryJoinEffect ↔ HasRightAdjoint F :=
    (fun NE => fst (join_preserves_iff_right_adjoint P Q F J)
                 (fst no_effect_iff_preserves NE),
     fun adj => snd no_effect_iff_preserves
                 (snd (join_preserves_iff_right_adjoint P Q F J) adj)).
End Effects.
