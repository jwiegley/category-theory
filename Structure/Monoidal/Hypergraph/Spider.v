Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Functor.Bifunctor.
Require Import Category.Structure.Monoidal.
Require Import Category.Structure.Monoidal.Braided.
Require Import Category.Structure.Monoidal.Symmetric.
Require Import Category.Theory.Algebra.Monoid.
Require Import Category.Theory.Algebra.Comonoid.
Require Import Category.Theory.Algebra.Frobenius.
Require Import Category.Theory.Algebra.CommutativeFrobenius.
Require Import Category.Theory.Algebra.SpecialCommutativeFrobenius.
Require Import Category.Structure.Monoidal.Hypergraph.

Generalizable All Variables.

(** * Core spider lemmas for hypergraph categories

    In a hypergraph category, each object [X] carries a special commutative
    Frobenius algebra (SCFA).  Connected "spider" diagrams — vertices with
    arbitrarily many input and output legs built from [scfa_mu] / [scfa_eta] /
    [scfa_delta] / [scfa_epsilon] — collapse to canonical normal forms that
    depend only on the leg count, not on how the spider was assembled.

    References:
      nLab:      https://ncatlab.org/nlab/show/Frobenius+algebra
      nLab:      https://ncatlab.org/nlab/show/classical+structure
      Wikipedia: https://en.wikipedia.org/wiki/ZX-calculus
      Wikipedia: https://en.wikipedia.org/wiki/Frobenius_algebra

    [canonical_spider X m n] is the connected spider with [m] inputs and
    [n] outputs.  Its zero-input branch starts with [eta], its zero-output
    branch ends with [epsilon], and the 0-to-0 scalar is [epsilon ∘ eta].
    Earlier versions returned [id[I]] at 0-to-0 and used independent
    units/counits at other zero arities; those expressions can be different.

    The constructions [fold_mu_of], [unfold_delta_of], [fold_eta_of],
    [fold_eps_of] and [canonical_spider_of] use one [Frobenius X] in a
    plain [Monoidal C], with no specialness, symmetry or [Hypergraph]
    hypothesis.  Existing hypergraph names specialize these operations.
    The independent [fold_eta] and [fold_eps] remain available but are
    not the connected spider's general zero-arity branches.

    The operations above need no Frobenius equation to be formed.  The
    existing commutativity and cocommutativity lemmas mention the braid;
    [spider_collapse] and [fold_mu_unfold_delta_id] use specialness; and
    [fold_eps_eta_I] uses the hypergraph's unit-coherence fields.  The
    concrete type [SpecialCommutativeFrobenius] itself is declared over
    [SymmetricMonoidal], even though the more general constructors are not.
    Seven Sketches Definition 6.52 uses “Frobenius monoid” as shorthand
    for a special commutative one; Definition 6.54 calls its ambient
    category monoidal.  We require only [Frobenius] for the construction.

    The full "spider theorem" (Lack's normal form for SCFA expressions) is
    a non-trivial induction and is deferred to a later milestone.  This file
    provides the workhorse lemmas that downstream proofs typically reach for:

      - [spider_frobenius]    — the Frobenius law at the [scfa_*] level
      - [spider_frobenius_sym] — its dual via [frob_law_right]
      - [spider_collapse]     — specialness ([μ ∘ δ ≈ id])
      - [spider_mu_assoc]     — monoid associativity of [scfa_mu]
      - [spider_3_to_1]       — the 3-into-1 spider, the workhorse case
      - [spider_delta_coassoc] — comonoid associativity of [scfa_delta]
*)

Section Spider.

Context {C : Category}.
Context `{Sym : @SymmetricMonoidal C}.
Context `{H : @Hypergraph C Sym}.

(** The Frobenius law at the user-friendly [scfa_*] level. *)
Lemma spider_frobenius (X : C) :
  scfa_delta (scfa X) ∘ scfa_mu (scfa X)
  ≈ bimap (scfa_mu (scfa X)) id[X]
      ∘ from (@tensor_assoc C _ X X X)
      ∘ bimap id[X] (scfa_delta (scfa X)).
Proof.
  unfold scfa_mu, scfa_delta.
  symmetry.
  apply (frob_law_left (Frobenius := scfa X)).
Qed.

(** Symmetric form: the right Frobenius law. *)
Lemma spider_frobenius_sym (X : C) :
  scfa_delta (scfa X) ∘ scfa_mu (scfa X)
  ≈ bimap id[X] (scfa_mu (scfa X))
      ∘ to (@tensor_assoc C _ X X X)
      ∘ bimap (scfa_delta (scfa X)) id[X].
Proof.
  unfold scfa_mu, scfa_delta.
  symmetry.
  apply (frob_law_right (Frobenius := scfa X)).
Qed.

(** Specialness, the collapse axiom: [μ ∘ δ ≈ id]. *)
Lemma spider_collapse (X : C) :
  scfa_mu (scfa X) ∘ scfa_delta (scfa X) ≈ id[X].
Proof.
  unfold scfa_mu, scfa_delta.
  apply (mu_delta_id (SpecialCommutativeFrobenius := scfa X)).
Qed.

(** Monoid associativity at the [scfa_*] level. *)
Lemma spider_mu_assoc (X : C) :
  scfa_mu (scfa X) ∘ bimap (scfa_mu (scfa X)) id[X]
  ≈ scfa_mu (scfa X) ∘ bimap id[X] (scfa_mu (scfa X))
      ∘ to (@tensor_assoc C _ X X X).
Proof.
  unfold scfa_mu.
  apply (mu_assoc (Monoid := scfa X)).
Qed.

(** Comonoid coassociativity at the [scfa_*] level. *)
Lemma spider_delta_coassoc (X : C) :
  bimap (scfa_delta (scfa X)) id[X] ∘ scfa_delta (scfa X)
  ≈ from (@tensor_assoc C _ X X X)
      ∘ bimap id[X] (scfa_delta (scfa X))
      ∘ scfa_delta (scfa X).
Proof.
  unfold scfa_delta.
  apply (delta_coassoc (Comonoid := scfa X)).
Qed.

(** Monoid unit laws at the [scfa_*] level. *)
Lemma spider_mu_unit_left (X : C) :
  scfa_mu (scfa X) ∘ bimap (scfa_eta (scfa X)) id[X]
  ≈ to (@unit_left C _ X).
Proof.
  unfold scfa_mu, scfa_eta.
  apply (mu_unit_left (Monoid := scfa X)).
Qed.

Lemma spider_mu_unit_right (X : C) :
  scfa_mu (scfa X) ∘ bimap id[X] (scfa_eta (scfa X))
  ≈ to (@unit_right C _ X).
Proof.
  unfold scfa_mu, scfa_eta.
  apply (mu_unit_right (Monoid := scfa X)).
Qed.

(** Comonoid counit laws at the [scfa_*] level. *)
Lemma spider_delta_counit_left (X : C) :
  bimap (scfa_epsilon (scfa X)) id[X] ∘ scfa_delta (scfa X)
  ≈ from (@unit_left C _ X).
Proof.
  unfold scfa_delta, scfa_epsilon.
  apply (delta_counit_left (Comonoid := scfa X)).
Qed.

Lemma spider_delta_counit_right (X : C) :
  bimap id[X] (scfa_epsilon (scfa X)) ∘ scfa_delta (scfa X)
  ≈ from (@unit_right C _ X).
Proof.
  unfold scfa_delta, scfa_epsilon.
  apply (delta_counit_right (Comonoid := scfa X)).
Qed.

(** Commutativity of [scfa_mu] under the braid. *)
Lemma spider_mu_commutative (X : C) :
  scfa_mu (scfa X) ∘ braid ≈ scfa_mu (scfa X).
Proof.
  unfold scfa_mu.
  apply (mu_commutative (CommutativeFrobenius := scfa X)).
Qed.

(** Cocommutativity of [scfa_delta] under the braid. *)
Lemma spider_delta_cocommutative (X : C) :
  braid ∘ scfa_delta (scfa X) ≈ scfa_delta (scfa X).
Proof.
  unfold scfa_delta.
  apply (delta_cocommutative (CommutativeFrobenius := scfa X)).
Qed.

(** ** The workhorse: the 3-into-1 spider

    A spider with three inputs and one output, regardless of how the inputs
    are bracketed, gives the same morphism.  This is the un-bracketed form
    of the monoid associativity law and is one of the fundamental cases of
    Lack's full spider theorem. *)
Lemma spider_3_to_1 (X : C) :
  scfa_mu (scfa X) ∘ bimap (scfa_mu (scfa X)) id[X]
  ≈ scfa_mu (scfa X) ∘ bimap id[X] (scfa_mu (scfa X))
      ∘ to (@tensor_assoc C _ X X X).
Proof.
  apply spider_mu_assoc.
Qed.

(** Dually, the 1-into-3 spider. *)
Lemma spider_1_to_3 (X : C) :
  bimap (scfa_delta (scfa X)) id[X] ∘ scfa_delta (scfa X)
  ≈ from (@tensor_assoc C _ X X X)
      ∘ bimap id[X] (scfa_delta (scfa X)) ∘ scfa_delta (scfa X).
Proof.
  apply spider_delta_coassoc.
Qed.

(** The 2-into-2 spider: the heart of the Frobenius equation. *)
Lemma spider_2_to_2 (X : C) :
  scfa_delta (scfa X) ∘ scfa_mu (scfa X)
  ≈ bimap (scfa_mu (scfa X)) id[X]
      ∘ from (@tensor_assoc C _ X X X)
      ∘ bimap id[X] (scfa_delta (scfa X)).
Proof.
  apply spider_frobenius.
Qed.

End Spider.

(** ** Tensor powers and canonical spiders

    Tensor powers are right-associated: [X^⨂0 = I] and
    [X^⨂(S n) = X ⨂ X^⨂n], so [X^⨂1] is [X ⨂ I], not definitionally
    [X].  The connected spider folds all positive inputs to [X] and
    unfolds [X] to positive outputs; [eta] and [epsilon] cover the
    respective zero arities. *)

Section TPower.
Context {C : Category}.
Context `{M : @Monoidal C}.

Fixpoint tpower (X : C) (n : nat) : C :=
  match n with
  | O   => I
  | S k => X ⨂ tpower X k
  end.

End TPower.

Notation "X '^⨂' n" := (tpower X n) (at level 30, no associativity) : object_scope.

(** Spider data from one Frobenius object; no symmetry, specialness or
    category-wide hypergraph structure is needed to form these maps. *)
Section SingleFrobenius.
Context {C : Category} `{M : @Monoidal C}.
Context {X : C} (F : @Frobenius C M X).

Fixpoint fold_mu_of (n : nat) : tpower X (S n) ~> X :=
  match n with
  | O => to (@unit_right C M X)
  | S k => frob_mu F ∘ bimap id[X] (fold_mu_of k)
  end.

Fixpoint unfold_delta_of (n : nat) : X ~> tpower X (S n) :=
  match n with
  | O => from (@unit_right C M X)
  | S k => bimap id[X] (unfold_delta_of k) ∘ frob_delta F
  end.

Fixpoint fold_eta_of (n : nat) : I ~> tpower X n :=
  match n with
  | O => id[I]
  | S k => bimap (frob_eta F) (fold_eta_of k) ∘ from (@unit_left C M I)
  end.

Fixpoint fold_eps_of (n : nat) : tpower X n ~> I :=
  match n with
  | O => id[I]
  | S k => to (@unit_left C M I) ∘ bimap (frob_epsilon F) (fold_eps_of k)
  end.

Definition canonical_spider_of (m n : nat) : tpower X m ~> tpower X n :=
  match m, n with
  | O, O => frob_epsilon F ∘ frob_eta F
  | O, S k => unfold_delta_of k ∘ frob_eta F
  | S k, O => frob_epsilon F ∘ fold_mu_of k
  | S k, S l => unfold_delta_of l ∘ fold_mu_of k
  end.

Lemma canonical_spider_of_0_0 : canonical_spider_of 0 0 ≈ frob_epsilon F ∘ frob_eta F.
Proof. reflexivity. Qed.
Lemma canonical_spider_of_0_1 : canonical_spider_of 0 1 ≈ from (@unit_right C M X) ∘ frob_eta F.
Proof. reflexivity. Qed.
Lemma canonical_spider_of_1_0 : canonical_spider_of 1 0 ≈ frob_epsilon F ∘ to (@unit_right C M X).
Proof. reflexivity. Qed.
Lemma canonical_spider_of_1_1 : canonical_spider_of 1 1 ≈ from (@unit_right C M X) ∘ to (@unit_right C M X).
Proof. reflexivity. Qed.
Lemma canonical_spider_of_1_1_id : canonical_spider_of 1 1 ≈ id[X ⨂ I].
Proof. simpl; apply iso_from_to. Qed.
Lemma canonical_spider_of_2_1 : canonical_spider_of 2 1 ≈
  from (@unit_right C M X) ∘ (frob_mu F ∘ bimap id[X] (to (@unit_right C M X))).
Proof. reflexivity. Qed.
Lemma canonical_spider_of_1_2 : canonical_spider_of 1 2 ≈
  (bimap id[X] (from (@unit_right C M X)) ∘ frob_delta F) ∘ to (@unit_right C M X).
Proof. reflexivity. Qed.
Lemma canonical_spider_of_2_2 : canonical_spider_of 2 2 ≈
  (bimap id[X] (from (@unit_right C M X)) ∘ frob_delta F) ∘
  (frob_mu F ∘ bimap id[X] (to (@unit_right C M X))).
Proof. reflexivity. Qed.
End SingleFrobenius.

Section SpiderConstructions.
Context {C : Category}.
Context `{Sym : @SymmetricMonoidal C}.
Context `{H : @Hypergraph C Sym}.

Definition fold_mu (X : C) (n : nat) : tpower X (S n) ~> X :=
  @fold_mu_of C _ X (scfa X) n.
Definition unfold_delta (X : C) (n : nat) : X ~> tpower X (S n) :=
  @unfold_delta_of C _ X (scfa X) n.
Definition fold_eta (X : C) (n : nat) : I ~> tpower X n :=
  @fold_eta_of C _ X (scfa X) n.
Definition fold_eps (X : C) (n : nat) : tpower X n ~> I :=
  @fold_eps_of C _ X (scfa X) n.
Definition canonical_spider (X : C) (m n : nat) : tpower X m ~> tpower X n :=
  @canonical_spider_of C _ X (scfa X) m n.

(** ** Small-case spiders

    The displayed expressions reduce by computation.  The zero-arity
    statements use [≈] with their corrected connected formulas; the
    unchanged positive-arity equalities are retained for compatibility. *)

Lemma canonical_spider_0_0 (X : C) :
  canonical_spider X 0 0 ≈ scfa_epsilon (scfa X) ∘ scfa_eta (scfa X).
Proof. exact (@canonical_spider_of_0_0 C _ X (scfa X)). Qed.

Lemma canonical_spider_0_1 (X : C) :
  canonical_spider X 0 1 ≈ from (@unit_right C _ X) ∘ scfa_eta (scfa X).
Proof. exact (@canonical_spider_of_0_1 C _ X (scfa X)). Qed.

Lemma canonical_spider_1_0 (X : C) :
  canonical_spider X 1 0 ≈ scfa_epsilon (scfa X) ∘ to (@unit_right C _ X).
Proof. exact (@canonical_spider_of_1_0 C _ X (scfa X)). Qed.

Lemma canonical_spider_1_1 (X : C) :
  canonical_spider X 1 1
  = from (@unit_right C _ X) ∘ to (@unit_right C _ X).
Proof. reflexivity. Qed.

(** The 1-1 spider is the identity (a special case of the un-bracketed
    1-1 spider law, here verified by direct cancellation of [unit_right]
    with its inverse). *)
Lemma canonical_spider_1_1_id (X : C) :
  canonical_spider X 1 1 ≈ id[X ⨂ I].
Proof. exact (@canonical_spider_of_1_1_id C _ X (scfa X)). Qed.

Lemma canonical_spider_2_1 (X : C) :
  canonical_spider X 2 1
  = from (@unit_right C _ X)
      ∘ (scfa_mu (scfa X) ∘ bimap id[X] (to (@unit_right C _ X))).
Proof. reflexivity. Qed.

Lemma canonical_spider_1_2 (X : C) :
  canonical_spider X 1 2
  = (bimap id[X] (from (@unit_right C _ X)) ∘ scfa_delta (scfa X))
      ∘ to (@unit_right C _ X).
Proof. reflexivity. Qed.

Lemma canonical_spider_2_2 (X : C) :
  canonical_spider X 2 2
  = (bimap id[X] (from (@unit_right C _ X)) ∘ scfa_delta (scfa X))
      ∘ (scfa_mu (scfa X) ∘ bimap id[X] (to (@unit_right C _ X))).
Proof. reflexivity. Qed.

(** ** Basic fold/unfold equalities

    These are computational equalities for the displayed maps; they are not
    a general spider-fusion theorem. *)

(** The 1→1 spider is just the identity (modulo the [unit_right] cast
    introduced by [tpower X 1 = X ⨂ I]). *)
Lemma fold_mu_unfold_delta_1 (X : C) :
  unfold_delta X 0 ∘ fold_mu X 0
  ≈ from (@unit_right C _ X) ∘ to (@unit_right C _ X).
Proof. simpl; reflexivity. Qed.

(** The named map is the one-output form of the two-input fold.  This
    statement unfolds definitions; it does not itself compose two spiders
    or use the specialness law. *)
Lemma spider_2_to_1_then_1_to_2 (X : C) :
  unfold_delta X 0 ∘ fold_mu X 1
  ≈ from (@unit_right C _ X)
      ∘ (scfa_mu (scfa X) ∘ bimap id[X] (fold_mu X 0)).
Proof. simpl; reflexivity. Qed.

(** The 0→0 spider is the identity only when its scalar is. *)
Lemma canonical_spider_0_0_id (X : C)
  (Hscalar : scfa_epsilon (scfa X) ∘ scfa_eta (scfa X) ≈ id[I]) :
  canonical_spider X 0 0 ≈ id[I].
Proof. exact Hscalar. Qed.

(** At [X = I], folding η over n copies followed by ε over n copies
    gives [id[I]], using the hypergraph's unit coherence.  This is not an
    identity for an arbitrary [X], nor does it identify disconnected
    diagrams with connected spiders.

    Particular case: n = 1.  Here [fold_eta X 1 = bimap η id ∘ unit_left⁻¹]
    and [fold_eps X 1 = unit_left ∘ bimap ε id], so the composite
    [fold_eps X 1 ∘ fold_eta X 1
       = unit_left ∘ bimap ε id ∘ bimap η id ∘ unit_left⁻¹
       = unit_left ∘ bimap (ε ∘ η) id ∘ unit_left⁻¹].
    Reducing this to [id] requires knowing [ε ∘ η ≈ id], which is part
    of the SCFA hypothesis on a hypergraph category (specifically, the
    unit-coherence axioms [scfa_unit_eta]/[scfa_unit_epsilon] guarantee
    [scfa_eta I ≈ id], [scfa_epsilon I ≈ id] — but for an arbitrary X
    [scfa_eta X], [scfa_epsilon X] need not be inverses).

    We therefore prove this only at [X = I], using the unit coherence. *)
Lemma fold_eps_eta_I (n : nat) :
  fold_eps (I (C := C)) n ∘ fold_eta (I (C := C)) n ≈ id[I].
Proof.
  induction n as [|k IH]; simpl.
  - apply id_left.
  - (* (unit_left ∘ bimap ε (fold_eps I k))
       ∘ (bimap η (fold_eta I k) ∘ unit_left⁻¹) ≈ id *)
    rewrite <- !comp_assoc.
    change (frob_epsilon (scfa I)) with (scfa_epsilon (scfa I)).
    change (frob_eta (scfa I)) with (scfa_eta (scfa I)).
    rewrite (comp_assoc (bimap (scfa_epsilon _) (fold_eps I k))).
    rewrite <- bimap_comp.
    rewrite scfa_unit_epsilon.
    rewrite scfa_unit_eta.
    rewrite IH.
    rewrite id_left.
    rewrite bimap_id_id.
    rewrite id_left.
    rewrite iso_to_from.
    reflexivity.
Qed.

End SpiderConstructions.

Arguments tpower {C M} X n.
Arguments fold_mu {C Sym H} X n.
Arguments unfold_delta {C Sym H} X n.
Arguments fold_eta {C Sym H} X n.
Arguments fold_eps {C Sym H} X n.
Arguments canonical_spider {C Sym H} X m n.

(** ** Syntactic spider expressions and normal forms

    The connected spider theorem concerns connected diagrams in a special
    commutative Frobenius algebra.  The following syntax includes parallel
    compositions and has no connectivity predicate, so its expressions are
    not all equivalent to a single [canonical_spider].  No general
    connected-diagram normal-form theorem is proved here. *)

Section SpiderExpr.

Context {C : Category}.
Context `{Sym : @SymmetricMonoidal C}.
Context `{Hyp : @Hypergraph C Sym}.

(** Syntactic representation of spider expressions on a single object [X],
    indexed by input arity and output arity.

    [SE_id], [SE_mu], [SE_eta], [SE_delta], [SE_eps], [SE_braid] are the
    generators; [SE_seq] and [SE_par] are sequential and parallel
    composition. *)
Open Scope nat_scope.

(** [SpiderExpr X m n]: the syntactic shape of a spider diagram on object
    [X] with [m] input legs and [n] output legs.

    [X] is taken as an explicit parameter via an indexed family (rather
    than a true parameter) to ensure that all constructors carry [X] in
    their type signature — necessary so that [denote_spider] can recover
    [X] from a constructor's type. *)
Inductive SpiderExpr (X : C) : nat -> nat -> Type :=
  | SE_id_X    : SpiderExpr 1 1
  | SE_mu_X    : SpiderExpr 2 1
  | SE_eta_X   : SpiderExpr 0 1
  | SE_delta_X : SpiderExpr 1 2
  | SE_eps_X   : SpiderExpr 1 0
  | SE_braid_X : SpiderExpr 2 2
  | SE_seq_X   : forall {m k n},
      SpiderExpr m k -> SpiderExpr k n -> SpiderExpr m n
  | SE_par_X   : forall {m1 n1 m2 n2},
      SpiderExpr m1 n1 -> SpiderExpr m2 n2
      -> SpiderExpr (m1 + m2) (n1 + n2).

Arguments SE_id_X    {X}.
Arguments SE_mu_X    {X}.
Arguments SE_eta_X   {X}.
Arguments SE_delta_X {X}.
Arguments SE_eps_X   {X}.
Arguments SE_braid_X {X}.
Arguments SE_seq_X   {X m k n} _ _.
Arguments SE_par_X   {X m1 n1 m2 n2} _ _.

Close Scope nat_scope.

(** Tensor power addition: [tpower X (m1 + m2)] is canonically isomorphic
    to [tpower X m1 ⨂ tpower X m2].  We need this for the SE_par case of
    the denotation function below.

    Built by induction on [m1]: the base case uses [unit_left], the
    inductive step uses [tensor_assoc] plus [bimap]-of-iso (via
    [bifunctor_respects]) to push the iso through the inner tensor. *)
Program Fixpoint tpower_add_iso (X : C) (m1 m2 : nat) {struct m1} :
  (tpower X m1 ⨂ tpower X m2)%object ≅ tpower X (m1 + m2) :=
  match m1
        return (tpower X m1 ⨂ tpower X m2)%object ≅ tpower X (m1 + m2)
  with
  | O      => @unit_left C _ (tpower X m2)
  | S m1'  =>
      iso_compose
        (@bifunctor_respects _ _ _ (@tensor C _)
           (X, (tpower X m1' ⨂ tpower X m2)%object)
           (X, tpower X (m1' + m2))
           (@iso_id C X, tpower_add_iso X m1' m2))
        (@tensor_assoc C _ X (tpower X m1') (tpower X m2))
  end.

(** ** Semantic interpretation of [SpiderExpr]

    Each generator denotes the corresponding scfa_* witness, suitably
    sandwiched by [unit_right] isos to land in the right tpower-shape.

    Concretely, [tpower X 0 = I], [tpower X 1 = X ⨂ I], [tpower X 2 =
    X ⨂ (X ⨂ I)] etc.; each generator's underlying scfa_* lives at
    [X ⨂ X ~> X] etc., so we need unit_right insertions to bridge. *)
Fixpoint denote_spider {X : C} {m n : nat}
  (e : SpiderExpr X m n) : tpower X m ~> tpower X n :=
  match e with
  | SE_id_X        => id
  | SE_mu_X        =>
      from (@unit_right C _ X)
        ∘ scfa_mu (scfa X)
        ∘ bimap id[X] (to (@unit_right C _ X))
  | SE_eta_X       =>
      from (@unit_right C _ X) ∘ scfa_eta (scfa X)
  | SE_delta_X     =>
      bimap id[X] (from (@unit_right C _ X))
        ∘ scfa_delta (scfa X)
        ∘ to (@unit_right C _ X)
  | SE_eps_X       =>
      scfa_epsilon (scfa X) ∘ to (@unit_right C _ X)
  | SE_braid_X     =>
      bimap id[X] (from (@unit_right C _ X))
        ∘ braid
        ∘ bimap id[X] (to (@unit_right C _ X))
  | SE_seq_X e1 e2 => denote_spider e2 ∘ denote_spider e1
  | SE_par_X e1 e2 =>
      to (tpower_add_iso X _ _)
      ∘ bimap (denote_spider e1) (denote_spider e2)
      ∘ from (tpower_add_iso X _ _)
  end.

(** ** Connectedness and normal form

    The spider theorem concerns connected diagrams.  [SpiderExpr] above
    also includes parallel composites with disconnected components, and it
    has no connectivity predicate; in particular, it is not sound to claim
    that every [SpiderExpr X m n] equals one connected spider.  This file
    does not state or prove that unrestricted normal-form claim.  A genuine
    connected-diagram theorem requires a syntax and connectivity invariant.
    The necessity is witnessed in finite-set cospans at the singleton:
    [spider868_wires_not_spider] refutes collapse of two parallel identity
    wires, and [spider868_zero_glue_not_spider] refutes fusion through zero
    wires.  Their cospan apexes have two points versus one for the proposed
    single spiders; both proofs are in [Test/ProbeSpider868.v]. *)

(** ** The k-ary specialness lemma

    Unfolding [X] to [k+1] copies via [δ] and then folding them back
    via [μ] gives the identity on [X].  The induction uses [bimap_comp],
    [bimap_id_id] and [spider_collapse]: it uses specialness, not a
    Frobenius law.  The reverse composite need not be an identity.

    [fold_mu] and [unfold_delta] both operate on [tpower X (S k)], so
    [fold_mu k ∘ unfold_delta k] is an endomorphism on [X].  We show
    it equals [id[X]]. *)

Lemma fold_mu_unfold_delta_id (X : C) (k : nat) :
  fold_mu X k ∘ unfold_delta X k ≈ id[X].
Proof.
  induction k as [|k IH]; simpl.
  - (* k = 0:  to unit_right ∘ from unit_right ≈ id *)
    apply iso_to_from.
  - rewrite <- comp_assoc.
    (* Goal: μ ∘ (bimap id (fold_mu k) ∘ (bimap id (unfold_delta k) ∘ δ)) *)
    setoid_rewrite (comp_assoc (bimap id[X] (fold_mu X k))).
    rewrite <- bimap_comp.
    rewrite id_left.
    rewrite IH.
    rewrite bimap_id_id.
    rewrite id_left.
    apply spider_collapse.
Qed.

(** The k-ary identity above is a specialness calculation, not a proof
    of the connected-spider normal-form theorem.  The semantic smoke tests
    below do not assert that arbitrary (possibly disconnected) expressions
    are a single spider. *)

(** ** Smoke-test corollaries of [denote_spider] on identity sequences

    Direct consequences of the [SE_seq_X] / [SE_par_X] reduction rules.
    These exercise the semantic interpretation without requiring the
    full normal-form theorem. *)

(** A sequence of two identity wires denotes the identity. *)
Lemma denote_spider_id_seq_id (X : C) :
  denote_spider (SE_seq_X (X := X) SE_id_X SE_id_X) ≈ id.
Proof. simpl; apply id_left. Qed.

(** A 3-fold identity sequence still denotes the identity. *)
Lemma denote_spider_id_seq_3 (X : C) :
  denote_spider
    (SE_seq_X (X := X) SE_id_X (SE_seq_X SE_id_X SE_id_X))
  ≈ id.
Proof. simpl; rewrite id_left; apply id_left. Qed.

(** μ followed by ε denotes [ε_X ∘ μ_X] (modulo the unit_right cast).
    Direct unfolding of [denote_spider]. *)
Lemma denote_spider_mu_seq_eps (X : C) :
  denote_spider (SE_seq_X (X := X) SE_mu_X SE_eps_X)
  ≈ scfa_epsilon (scfa X) ∘ to (@unit_right C _ X)
      ∘ (from (@unit_right C _ X)
           ∘ scfa_mu (scfa X)
           ∘ bimap id[X] (to (@unit_right C _ X))).
Proof. simpl; reflexivity. Qed.

End SpiderExpr.

Arguments SpiderExpr {C} X.
Arguments denote_spider {C Sym Hyp X m n} e.

(* A connected-spider normal-form theorem is not proved here.  The present
   syntax includes disconnected expressions and supplies no connectivity
   predicate; neither unrestricted tensor nor zero-wire composition may be
   identified with fusion of connected spiders. *)
