Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Functor.Bifunctor.
Require Import Category.Construction.Product.
Require Import Category.Structure.Monoidal.
Require Import Category.Structure.Monoidal.Braided.
Require Import Category.Structure.Monoidal.Symmetric.
Require Import Category.Structure.Monoidal.Strict.
Require Import Category.Structure.Monoidal.Hypergraph.

Generalizable All Variables.

(** * PROPs (PROducts and Permutations) *)

(* nLab:      https://ncatlab.org/nlab/show/PROP
   Wikipedia: https://en.wikipedia.org/wiki/PROP_(category_theory)

   A PROP, in the sense of MacLane and the modern PROP/operad literature,
   is a strict symmetric monoidal category whose objects are the natural
   numbers and whose tensor on objects is addition (object monoid (ℕ,+,0),
   unit I = 0); permutations act as endomorphisms, not necessarily faithfully. *)

(**
    A PROP, in the sense of MacLane and the modern PROP/operad literature,
    is a strict symmetric monoidal category whose objects are the natural
    numbers and whose tensor on objects is addition:

      I = 0,    m ⨂ n = m + n.

    The object set is therefore the free monoid [(ℕ, +, 0)] on one
    generator — discrete AS AN OBJECT SET — while the hom-sets carry the
    rich symmetric monoidal structure; in particular each symmetric group
    [S_n] gives endomorphisms of [n], and every PROP receives a
    canonical strict symmetric monoidal functor from the free PROP of
    permutations.  Neither action nor functor need be faithful.

    In this library's setoid-based, universe-polymorphic setting, we do not
    assert [obj prop_cat = nat] directly; instead we supply a naming function
    [prop_of_nat : nat -> obj] together with the strictness equalities

      prop_unit_zero    : I = prop_of_nat 0
      prop_tensor_plus  : prop_of_nat m ⨂ prop_of_nat n = prop_of_nat (m + n)

    These bind the monoidal structure to the additive monoid on ℕ at the
    Leibniz level — which is exactly what makes strict-monoidal arguments
    on PROPs work.  (Non-strict monoidal "weak PROPs" would weaken these to
    isomorphisms; the literature uniformly takes strict.)

    Downstream applications — Frobenius PROPs, hypergraph PROPs, the ZX
    PROP — refine [PROP] with extra structure on each object. *)

(** ** The PROP class

    Bundles a category, its strict symmetric monoidal structure, and the
    object correspondence with [nat].  The object correspondence is given
    by [prop_of_nat : nat -> obj], with [prop_unit_zero] / [prop_tensor_plus]
    pinning down [I] and [(⨂)] on objects.

    Note that this class does NOT assert the full "objects are exactly ℕ"
    condition — namely that [prop_of_nat] is a bijection on objects.  Omitting
    it captures a relaxed "PROP-like" notion: the naming map preserves zero
    and addition, but can identify numbers and need not reach every object.
    Nor is the canonical permutation functor required to be faithful.  The
    concrete counterexamples in [Test/ProbeStrictPROP826.v] demonstrate all
    three distinctions.  [Construction/PROP/StrictPROP.v] adds a bijective
    object correspondence without changing this class. *)

Class PROP : Type := {
  prop_cat : Category;

  prop_strict : @StrictMonoidal prop_cat;
  prop_symmetric : @SymmetricMonoidal prop_cat;

  (** Coherence between the two [Monoidal] paths through a PROP.
      [prop_strict] supplies a [Monoidal] via [strict_is_monoidal];
      [prop_symmetric] supplies one via
      [braided_is_monoidal ∘ symmetric_is_braided].  Without an axiom
      relating them, downstream tensor expressions resolve
      ambiguously.  We require these to be EQUAL as [Monoidal]
      records:

        [prop_monoidal_coherence] :
            [strict_is_monoidal prop_strict
             = braided_is_monoidal (symmetric_is_braided prop_symmetric)]

      so a [rewrite] (or [subst]) brings any term phrased via one path
      into agreement with the other.

      ** Known limitation (deferred refactor)

      This coherence is PROPOSITIONAL, not DEFINITIONAL: a tensor
      expression like [braid : (T ⨂ T) ~> (T ⨂ T)] in a [HypergraphPROP]
      context typically resolves [T ⨂ T] via [prop_symmetric]'s
      Monoidal, while the hypergraph SCFA on [T ⨂ T] is phrased via
      [prop_strict]'s.  Bridging requires an explicit
      [rewrite prop_monoidal_coherence] (or [subst]) at every use
      site.  See [Test/HypergraphPROPResolution.v] for the test case
      that documents this friction.

      The literature-correct DEFINITIONAL fix is to re-parameterise the
      library's [BraidedMonoidal] and [SymmetricMonoidal] classes to
      take an [@Monoidal C] as an explicit parameter rather than
      projecting one (similar to how [DepFun] takes its source
      explicitly).  That would let [prop_symmetric] inherit
      [strict_is_monoidal prop_strict] verbatim, making
      [prop_monoidal_coherence] reduce to [eq_refl] definitionally.

      This is a multi-file library refactor (touches every site that
      uses [BraidedMonoidal]/[SymmetricMonoidal] today) and is
      deferred to a separate PR. *)
  prop_monoidal_coherence :
    (@strict_is_monoidal prop_cat prop_strict)
    = (@braided_is_monoidal prop_cat
         (@symmetric_is_braided prop_cat prop_symmetric));

  (** The canonical object correspondence: every natural number names an
      object of [prop_cat], with [0] the monoidal unit and addition
      reflecting tensor. *)
  prop_of_nat : nat -> @obj prop_cat;

  prop_unit_zero :
    @I prop_cat (@strict_is_monoidal prop_cat prop_strict)
    = prop_of_nat 0;

  prop_tensor_plus : forall (m n : nat),
    ((prop_of_nat m) ⨂[@strict_is_monoidal prop_cat prop_strict]
     (prop_of_nat n))%object
    = prop_of_nat (m + n)
}.

#[export] Existing Instance prop_strict.
#[export] Existing Instance prop_symmetric.

Coercion prop_cat : PROP >-> Category.

(** ** Smart accessors

    With [P : PROP], the canonical view sends every natural number to its
    PROP-object; in particular the tensor of [m] and [n] is literally the
    object named by [m + n].  Downstream files use these accessors to
    state PROP-morphism types as e.g. [prop_of_nat 2 ~{P}~> prop_of_nat 3]. *)

Section PROPLemmas.

Context (P : PROP).

(** The PROP-object [⟦n⟧] is the canonical object indexed by [n : nat]. *)
Notation "⟦ n ⟧" := (@prop_of_nat P n) (at level 0, format "⟦ n ⟧").

(** Sanity: the unit object of [P] is [⟦0⟧]. *)
Lemma prop_I_eq_zero : @I P _ = ⟦0⟧.
Proof. exact prop_unit_zero. Qed.

(** Sanity: tensor on objects is addition. *)
Lemma prop_tensor_eq_plus (m n : nat) :
  (⟦m⟧ ⨂ ⟦n⟧)%object = ⟦m + n⟧.
Proof. exact (prop_tensor_plus m n). Qed.

(** Tensor of three PROP-objects collapses to the sum. *)
Lemma prop_tensor_triple (m n p : nat) :
  ((⟦m⟧ ⨂ ⟦n⟧) ⨂ ⟦p⟧)%object = ⟦m + n + p⟧.
Proof.
  rewrite prop_tensor_plus.
  apply prop_tensor_plus.
Qed.

(** The unit object on the left of a tensor is absorbed. *)
Lemma prop_tensor_unit_left_obj (n : nat) :
  (⟦0⟧ ⨂ ⟦n⟧)%object = ⟦n⟧.
Proof.
  rewrite prop_tensor_plus.
  reflexivity.
Qed.

(** The unit object on the right of a tensor is absorbed, modulo [n + 0 = n]. *)
Lemma prop_tensor_unit_right_obj (n : nat) :
  (⟦n⟧ ⨂ ⟦0⟧)%object = ⟦n + 0⟧.
Proof. apply prop_tensor_plus. Qed.

(** ** PROP-arity ergonomics

    The Leibniz equality [prop_tensor_plus : ⟦m⟧ ⨂ ⟦n⟧ = ⟦m+n⟧] is
    the right primitive, but using it to translate between the
    "single-object" view [⟦m+n⟧] and the "tensor of wires" view
    [⟦m⟧ ⨂ ⟦n⟧] is verbose at the use site.  The following helpers
    give downstream code a uniform way to flip between the two. *)

Open Scope nat_scope.

(** Iterated tensor of [n] copies of [⟦1⟧], starting from [I]. *)
Fixpoint iter_tensor (n : nat) : @obj P :=
  match n with
  | O    => @I P _
  | S n' => (@prop_of_nat P 1 ⨂ iter_tensor n')%object
  end.

(** Every PROP object [⟦n⟧] is Leibniz-equal to [iter_tensor n].

    Base: [⟦0⟧ = I] by [prop_unit_zero].
    Step: [⟦S n⟧ = ⟦1 + n⟧ = ⟦1⟧ ⨂ ⟦n⟧ = ⟦1⟧ ⨂ iter_tensor n] by IH. *)
Lemma prop_of_nat_iter : forall n, @prop_of_nat P n = iter_tensor n.
Proof.
  induction n; cbn.
  - exact (eq_sym (@prop_unit_zero P)).
  - rewrite <- IHn.
    exact (eq_sym (@prop_tensor_plus P 1 n)).
Qed.

(** The successor decomposition: [⟦S n⟧ = ⟦1⟧ ⨂ ⟦n⟧]. *)
Lemma prop_of_nat_S :
  forall n, @prop_of_nat P (S n)
            = (@prop_of_nat P 1 ⨂ @prop_of_nat P n)%object.
Proof. intro n. exact (eq_sym (@prop_tensor_plus P 1 n)). Qed.

Close Scope nat_scope.

End PROPLemmas.

(** ** Hypergraph PROPs

    A hypergraph PROP is a PROP whose underlying symmetric monoidal category
    carries a [Hypergraph] instance.  This is the standard setting for the
    ZX-calculus, the calculus of relations, and Fong-style decorated cospans:
    every object [⟦n⟧] is equipped canonically with a special commutative
    Frobenius algebra, coherent under the tensor.

    Because [Hypergraph] is parameterised by [SymmetricMonoidal] and a PROP
    already carries [prop_symmetric], the class composes cleanly. *)

Class HypergraphPROP : Type := {
  hpprop : PROP;

  hpprop_hyper : @Hypergraph
                   (@prop_cat hpprop)
                   (@prop_symmetric hpprop)
}.

#[export] Existing Instance hpprop_hyper.

Coercion hpprop : HypergraphPROP >-> PROP.

(** ** Discussion: concrete PROP instances

    Three illustrative kinds of PROP instance:

    1. **Free PROP on a signature** ([Construction/PROP/Free.v]).
       Given a signature [S : Signature], the free PROP on [S] has
       morphisms [m ~> n] the equivalence classes of [Term S m n]
       under [TermEq].  [Construction/PROP/Free.v] delivers the
       underlying [Category] layer ([FreeCat S]) from the inductive
       [Term] datatype, and the successor files complete it to an
       actual [PROP]: the tensor functor ([Construction/PROP/Tensor.v]),
       the structural isomorphisms ([Construction/PROP/Structural.v])
       and their naturality lemmas ([Construction/PROP/Naturality.v]),
       the shared [Monoidal] record ([Construction/PROP/Monoidal.v])
       with its braided/symmetric/strict structure ([Braided.v] /
       [Symmetric.v] / [Strict.v]), and finally the bundled
       [FreePROP S : PROP] with definitional coherence
       ([Construction/PROP/Instance.v]), together with interpretation,
       the universal property, and presentations ([Interp.v],
       [Universal.v], [Presentation.v]).  See also
       [Construction/PROP/Term.v] for the syntax and
       [Construction/PROP/TermEq.v] for the quotient.

    2. **Permutation PROP** (literature canonical, not yet in the
       library).  Its morphisms [m ~> n] are nonempty exactly when
       [m = n], in which case they are the symmetric group [S_n] of
       permutations of [Fin n].  Building [Perm n] requires
       either an inductive presentation of permutations as a quotient
       of [list (Fin n × Fin n)] adjacency generators, or the
       bijection presentation [{ p : Fin n -> Fin n | bij p }] under
       extensional equality.  [Instance/FinSet.v] now supplies part of
       the finite-combinatorics substrate (skeletal [FinSet] with
       computable coproducts and a [Fin.t] case-analysis toolkit), but
       the permutation subcategory [Perm n] itself remains unbuilt;
       downstream consumers needing [Perm n] morphisms supply their
       own datatype while retaining all theorems proven against the
       [PROP] class.

    3. **Trivial / discrete-thin PROP** (the terminal PROP).  Objects
       are [nat], every hom-set is a singleton (the unique morphism is
       an [m = n] equality proof).  Equipping this with full [PROP]
       structure ([StrictMonoidal] + [SymmetricMonoidal] +
       [prop_monoidal_coherence] + the [prop_of_nat] / [prop_unit_zero]
       / [prop_tensor_plus] data) is mechanical but volumetric.  It
       is omitted from this file since it adds no theoretical content
       beyond what the [PROP] class already specifies; should a
       downstream test need it, a minimal stub-instance can be
       inhabited per-test. *)
