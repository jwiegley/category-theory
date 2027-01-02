# Axiom audit

A complete enumeration of every `Axiom`, `Parameter`, and
`Conjecture` declaration in the library — what each is, where it
lives, and why it is acceptable in a library that otherwise aims to be
axiom-free.

## Summary

The headline definitions checked by the `print-assumptions` make
target — `Hypergraph`, `PROP`, `Cospan_Hypergraph`,
`DecoratedCospan_Hypergraph`, `spider_collapse`, `spider_frobenius`,
`Hypergraph_CompactClosed`, and `ZX_Cat` — together with the phase
5-17 flagship theorems and the further definitions added to the target,
all listed under [How to audit](#how-to-audit) — are reported as CLOSED UNDER THE
GLOBAL CONTEXT (with the sole exception of `ZX_Cat`, which lists the
three `Phase` parameters described below).  This can be verified by

```coq
Require Import Category.Structure.Monoidal.Hypergraph.
Print Assumptions Hypergraph.
(* prints:  Closed under the global context *)
```

and similarly for the other audited definitions.

Read this scope precisely.  "Closed under the global context" is a
statement about a *particular* definition's assumption set; it is NOT
a claim that the library as a whole — every instance, every
construction — is free of stdlib axioms.  It is not.  Several concrete
instance layers do invoke stdlib axioms; these are enumerated in the
[Stdlib axioms](#stdlib-axioms) section below.  See also the
[Caveats](#caveats-what-closed-under-the-global-context-does-and-does-not-establish)
section for what the audit does and does not certify.

The only `Axiom`/`Parameter` declarations in the library are the
`Phase` parameterisation in the ZX-calculus instance — a bare phase
type, a distinguished zero, and a binary addition — which a concrete
user would realise concretely (e.g. as `R / 2π` for the standard ZX
calculus or as `bool` for the Clifford fragment).

## Complete list

All declared in `Instance/ZX.v`:

| Declaration             | Kind       | Type                              | Purpose                                                 |
|-------------------------|------------|-----------------------------------|---------------------------------------------------------|
| `Phase`                 | `Parameter` | `Type`                            | The phase type used to label ZX spiders                 |
| `phase_zero`            | `Parameter` | `Phase`                           | Neutral phase                                           |
| `phase_add`             | `Parameter` | `Phase -> Phase -> Phase`         | Phase addition (used by spider fusion)                  |

That's 3 declarations total: 3 `Parameter`, 0 `Axiom`.  They provide a
bare phase type, a distinguished zero element, and a binary addition
operation.  No algebraic laws are declared on them: there is no
monoid, group, or semiring structure asserted — `phase_add` is not
even claimed to be associative or to have `phase_zero` as a unit.
They are simply the data interface that ZX-calculus is generic over.
Note that [zx_eq] currently compares phases by syntactic equality
only; the standard real-number-mod-2π equivalence and the
corresponding congruence rules are a deliberate omission (see the
header of `Instance/ZX.v` for the full list of missing rules).

A concrete instantiation supplying these (e.g. `Phase := R`,
`phase_add := Rplus`, `phase_zero := 0`) reduces them all to standard
Coq stdlib facts.

## Caveats: what "Closed under the global context" does and does not establish

The audit conflates two genuinely different situations, and it is
important to keep them apart.

1. **Axiom-free AND inhabited by a concrete model.**  Here a "Closed
   under the global context" report certifies a result about something
   the library actually contains.  The genuine example is
   `classifier_classifies`: it is proven for any `ElementaryTopos`, and
   the library exhibits one unconditionally — `FinSet_Topos :
   ElementaryTopos FinSet` in `Instance/FinSet/Topos.v` — whose sanity
   examples compute by `eq_refl` (for instance `Pow 2 = 4`).  It also
   exhibits two CONDITIONAL ones, `Sets_Topos` (`Instance/Sets/Topos.v`)
   and `Presheaf_Topos` (`Instance/Fun/Topos.v`), each resting on a
   hypothesis with no axiom-free in-tree inhabitant; they leave this
   example untouched, since `classifier_classifies` is refused at both
   on universe grounds (pinned in `Test/ProbeToposInstances404.v`).  A
   full ledger of which headline results carry an in-tree witness and
   which are conditional-only is kept in
   [INHABITATION.md](INHABITATION.md).

   Note that feeding `Cospan_Hypergraph` the `Sets` pushout instance
   `Sets_HasPushouts`, as earlier editions of this file suggested, does
   not type-check: a cospan's hom carries an apex object, so `CospanCat`
   requires objects to sit at or below homs, whereas `Sets` places its
   objects one universe above its homs, and `CospanCat Sets HP` reports
   a universe inconsistency for any `HP`.  The route that fits is
   skeletal `FinSet`, and `FinSet_HasPushouts`
   (`Instance/FinSet/Pushout.v`) supplies it: over `FinSet` the cospan
   hypergraph and both spider results are inhabited and axiom-free.  See
   the cospan note in [INHABITATION.md](INHABITATION.md).

   An earlier revision recorded `DecoratedCospan_Hypergraph` as
   conditional on an uninhabited coherence class. Since #872 the six
   coherence instances follow from the functor laws for the canonical
   decoration. The audit checks those instances, `dec_cospan_scfa`, the
   general theorem, its finite-colimit `Sets` form and both concrete
   `FinSet` witnesses in `Test/ProbeDecoratedCospan872.v`. Arbitrary
   choices of identity and merge still require their own proofs.

2. **Auditing a class is not auditing a witness.** `Hypergraph` is a
   `Class : Type` declaration. The constructions above give inhabitants;
   the check on the class itself does not.

   Running `Print Assumptions` on a `Class` *type* reports the
   assumptions of the type expression, not of any inhabitant — a type
   has no proof content to depend on axioms.  Likewise, a definition
   quantified over an uninstantiated section hypothesis reports
   "Closed" only because that hypothesis is lambda-bound: the
   assumption is discharged into the definition's own signature rather
   than satisfied.  In neither case does the audit establish that any
   inhabitant exists.

   `CreatesLimit` is likewise a `Class` type, so its entry in the audit
   certifies nothing on its own; the inhabitant to read alongside it is
   `em_forget_CreatesAllLimits`, which is audited here too, and the
   fully concrete instantiation at `Id_Monad` over `Coq` recorded in
   [INHABITATION.md](INHABITATION.md).

## How to audit

Run

```bash
make print-assumptions
```

The gate grows with the library, and the figure is a measurement with a
criterion: `grep -c 'Print Assumptions' Makefile` returns
**14507** on 2026-11-05. CORRECTION (#1387): the previous **14509**
loses exactly the two queries for `sets_elem_term` and
`sets_elem_term_obligation_1`, removed when `Sets_terminal_separates`
was proved through the already gated `sets_elem`; 14509 − 2 = 14507.
This literal count includes the banner: there are 14506 executable
queries. A private single-quoted-echo regex counted 14503 before this
change and 14501 after; it omits five queries with apostrophes in their
names (one double-quoted and four assembled from shell quote segments),
so that narrower figure is not the gate total. The surviving separator
and map remain gated.
The earlier **14509** was measured on 2026-10-22, after #1377 (`pcc_Prop`, the setoid of truth
values of `Instance/Top/Cocomplete/Refutations.v`, given its
`setoid_equiv` field explicitly, so that no `Program` obligation exists
on any toolchain) removed ONE name from #458's block,
`pcc_Prop_obligation_1`, which no longer exists; the removal is not a
shrinkage of coverage, `pcc_Prop` itself staying gated and "Closed
under the global context", and the recipe carries an in-recipe note
saying why, keyed to the phrase "pcc_Prop_obligation_1 was gated
here"; 14510 − 1 = 14509.
An earlier revision of this paragraph gave
**14510**, the figure on 2026-10-08, after #482 (Mac Lane §VI.7, the definition of a
comparison of two resolutions of one monad and the Lemma: a comparison
is a map of adjunctions with Mε' ≈ εM that commutes with adjoint
transposition, and when G creates the coequalizers of G-split pairs
every resolution has a comparison into F ⊣ G, unique up to a unique
compatible isomorphism; the Eilenberg–Moore resolution terminal in that
sense, and Awodey's uniqueness of its comparison functor, true over the
identity identification of the two monads and refuted without it, in
the issue's reading and in his printed one) added ONE block of 117
names, every constant of two new modules,
`Monad/Comparison/Resolution.v` (75) and
`Instance/Fun/Action/Monad/Comparison.v` (42), every one "Closed under
the global context" (the list below); 14393 + 75 + 42 = 14510.
An earlier revision of this paragraph gave
**14393**, the figure on 2026-10-08, after #481 (Mac Lane §VI.7, the Definition of
reflecting colimits and Exercises 1 and 3: reflection quantified over a
shape, a class of shapes, a class of diagrams and every diagram,
creation giving reflection, Mac Lane's own creation read literally, a
conservative functor reflecting the limits and colimits it preserves,
and the reflection of coequalizers, per parallel pair, by a functor that
creates them and by a conservative one that preserves them; Riehl's
Exercise 3.4.iii for a class of diagrams and the colimit half of his
Lemma 3.4.5) added ONE block of 59 names, every head of one new module,
`Structure/Limit/Reflection.v` (55), and the four it adds to
`Structure/Coequalizer.v` (1) and `Theory/Equivalence/Limit.v` (3),
every one "Closed under the global context" (the list below);
14334 + (49 + 10) = 14393, the ten being the forms over a class of
diagrams and their maps to and from the forms over a class of shapes.
An earlier revision of this paragraph gave
**14334**, the figure on 2026-10-08, after #480 (Mac Lane §VI.6, Exercise 2: the
contractible pairs, the pair of every split fork contractible, every
coequalizer of a contractible pair split on its own arrow, and so every
coequalizer of a pair that has a split one, with the characterization
of the pairs that have a split coequalizer; the pair (1, i) of an
idempotent i, whose every coequalizer splits i; the coequalizer of a
contractible pair absolute, and contractible pairs preserved by every
functor) added ONE block of 24 names, every constant of one new module,
`Structure/Coequalizer/Contractible.v` (23), and the one #480 adds to
`Structure/Coequalizer/Absolute.v`, every one "Closed under the global
context" (the list below); 14310 + 24 = 14334.
An earlier revision of this paragraph gave
**14310**, the figure on 2026-10-08, after #479 (Mac Lane §VI.6, the quotient group
G/N as the coequalizer in `Grp` of the pair G ×₀ N ⇉ G and the
quotient ring R/A likewise in `Rng`, the splitting after the forgetful
functor exactly when a transversal exists and, asked of every N, a
constructive taboo, U's preservation exactly when the coset relation
untruncates and, into `PropSets`, with no hypothesis, and the splitting
in `Grp` and `Rng` exactly at a homomorphic section, with witnesses;
with Awodey's Proposition 3.22 and §3.5 Exercise 3, every monoid the
coequalizer of T²M ⇉ TM → M, split after U by the units and preserved)
added ONE block of 199 names, every constant of three new modules,
`Instance/Grp/Coequalizer.v`, `Instance/Rng/Coequalizer.v` and
`Instance/Mon/Presentation.v`, every one "Closed under the global
context" (the list below); 14111 + 199 = 14310.
An earlier revision of this paragraph gave
**14111**, the figure on 2026-10-08, after #478 (Mac Lane §VI.6, the example of a
fork in Cat: the domain and codomain functors C² ⇉ C and the unique
functor C → 1 form a fork for every C, split when C has a terminal
object, in `StrictCat` and in `Cat`, with e an absolute coequalizer,
carried to a coequalizer by every functor into a category whose hom and
proof levels coincide at or above the source's hom level; and, not the
book's, a category without objects for which e is not a coequalizer)
added ONE block of 45 names, every
constant of one new module, `Instance/Cat/SplitFork.v`, every one
"Closed under the global context" (the list below); 14066 + 45 = 14111.
An earlier revision of this paragraph gave
**14066**, the figure on 2026-10-08, after #477 (Mac Lane §VI.6, the absolute
coequalizer as a predicate, an absolute coequalizer automatically a
coequalizer, and split coequalizers absolute; with Riehl's Exercise
3.4.vi(iii), absolute limits and colimits at cone level with their
closure theory, the absolute coequalizer as the cofork-shaped absolute
colimit, a universe lift of categories, and the coequalizer conversions
at any diagram of parallel-pair shape) added ONE block of 65 names,
every constant #477 adds: those of three new modules,
`Construction/Lift.v`, `Structure/Limit/Absolute.v` and
`Structure/Coequalizer/Absolute.v`, and twelve added to
`Structure/Coequalizer.v`, `Structure/Limit/Preservation.v`,
`Structure/Limit/Comparison.v` and `Structure/Limit/Constant.v`, every
one "Closed under the global context" (the list below);
14001 + 65 = 14066.
An earlier revision of this paragraph gave
**14001**, the figure on 2026-10-08, after #475 (Mac Lane §VI.5, the restriction of
an adjunction to a full subcategory containing the free objects, which
defines the same monad, Theorem 2's comparison functor L : X_T → A from
the Kleisli category with its uniqueness and its image FX, Exercises 1
to 3, the equivalence X_T → FX and an adjunction for which it is not an
isomorphism; with Riehl's Lemma 5.2.14, K : C_T → C^T full and faithful
onto the free algebras, and the biconditional after it, its premise
witnessed at the one-point monad) added ONE block of 129 names, every
constant of two new modules, `Monad/Kleisli/Comparison.v` and
`Monad/Kleisli/Comparison/Examples.v`, every one "Closed under the
global context" (the list below); 13872 + 129 = 14001.
An earlier revision of this paragraph gave
**13872**, the figure on 2026-10-08, after #474 (Mac Lane §VI.4, Exercise 4, with
Riehl's Example 5.5.7(ii): the tensor-algebra monad T on Ab as the
monad of the free ring adjunction Ab ⇀ Rng in a hom-set form added to
`Instance/Rng/Free.v`, its direct description as the direct sum of the
n-fold tensor powers, words modulo multilinearity proved the coproduct
in Ab of the tensor powers of `Instance/Ab/Tensor.v`'s tensor product,
with the monad on them built directly and isomorphic to T as a monad,
rings as its algebras with Rng isomorphic in `Cat` to Ab^T with
identity components and monadic over Ab, and the algebras as Mac
Lane's systems ⟨A, ν₀, ν₁, …⟩ of multilinear operations in a category
isomorphic in `Cat` to Ab^T and to Rng) added ONE block of 296 names,
the six constants #474 adds to `Instance/Rng/Free.v` and every constant
of four new modules, `Instance/Ab/TensorPower.v`,
`Instance/Rng/FreeMonad.v`, `Instance/Rng/FreeMonad/Words.v` and
`Instance/Rng/FreeMonad/System.v`, every one "Closed under the global
context" (the list below); 13576 + 296 = 13872.
An earlier revision of this paragraph gave
**13576**, the figure on 2026-10-07, after #472 (Mac Lane §VI.4, Exercise 2, with
Riehl's Example 5.1.4(iii) and her §5.3 opening construction: the free
R-module monad T_R on Set as the monad of the free module adjunction in
a hom-set form added to `Instance/Mod/Free.v`, read as formal linear
combinations, by coefficients under a decider for ≈, and as the
finitely supported functions X → R, its laws verified directly as well,
R-Mod isomorphic in `Cat` to Set^{T_R} with identity components and
monadic over Set; and the case R = ℤ, the monad ℤ[−] of the free abelian
group adjunction in a hom-set form added to `Instance/Ab/Free.v`, Ab
isomorphic in `Cat` to Set^{ℤ[−]} and monadic over Set) added ONE block
of 236 names, the six constants #472 adds to `Instance/Mod/Free.v`, the
six it adds to `Instance/Ab/Free.v` and every constant of three new
modules, `Instance/Mod/FreeMonad.v`, `Instance/Mod/FreeMonad/FinSupp.v`
and `Instance/Ab/FreeMonad.v`, every one "Closed under the global
context" (the list below); 13340 + 236 = 13576.
An earlier revision of this paragraph gave
**13340**, the figure on 2026-10-07, after #471 (Mac Lane §VI.4, Exercise 1, with
Awodey's Example 10.7 and Exercise 10.6.6 and Riehl's Examples
5.1.4(ii), 5.1.5(ii), 5.2.6(iii) and 5.2.11(ii): the monoid monad W₀ as
the monad of the free monoid adjunction at Sets in a hom-set form
added to `Instance/Mon/Free.v`, its algebras as monoids and as Mac
Lane's strings ν₀, ν₁, …, Mon isomorphic in `Cat` to Set^{W₀} with
identity components and monadic over Set, the Kleisli category of W₀,
and the free commutative monoid on a setoid with its multiset monad,
CMon isomorphic in `Cat` to its algebras) added ONE block of 250 names,
the six constants #471 adds to `Instance/Mon/Free.v` and every constant
of three new modules, `Instance/Mon/Word.v`,
`Instance/Mon/Word/System.v` and `Instance/CMon/Free.v`, every one
"Closed under the global context" (the list below); 13090 + 250 = 13340.
An earlier revision of this paragraph gave
**13090**, the figure on 2026-10-07, after #470 (Mac Lane §VI.4, "Words and Free
Semigroups": the free semigroup on words, its insertion of generators as
a universal arrow and the adjunction Set ⇀ Smgrp, the word monad W, its
laws verified directly as well, without reference to the adjunction, the
W-algebras as the systems ⟨S, ν1, ν2, …⟩ in a category isomorphic in
`Cat` to the Eilenberg–Moore category, the Corollary, and the comparison
functor an isomorphism in `Cat` with identity components — by
`Instance/Cat.v` an equivalence of categories, which the identity
components bring toward Mac Lane's isomorphism — so that semigroups are
monadic over Set) added ONE block of 198 names over three new modules,
`Theory/Algebra/Semigroup.v`, `Instance/Smgrp.v` and
`Instance/Smgrp/Word.v`, every one "Closed under the global context"
(the list below); 12892 + 198 = 13090.
An earlier revision of this paragraph gave
**12892**, the figure on 2026-10-07, after #1348 (`Monad/Morphism/Monoid.v`'s
object bridges taking the shared route through `Monad/Monoid.v`'s
`Monoid_Monad`, rewritten so that its four universes can be named on
every version) added four names to #468's block, `Monad/Monoid.v`'s
`Endofunctors`, `monoidobject_monad`, `monad_monoidobject` and
`Monoid_Monad`, every one "Closed under the global context";
12888 + 4 = 12892. #1349, which unified #462's `PSets` with #469's
`PropSets` and moved the restated choice constants and the squash
setoid into `Instance/Sets/Propositional/Full.v`, rewrote six lines of
the #462 and #469 blocks to the moved constants' new paths and left the
figure as it was.
An earlier revision of this paragraph gave
**12888**, the figure on 2026-09-30, after #469 (Mac Lane §VI.3's example of
an adjunction whose comparison functor is not an equivalence: the
discrete-space adjunction over `PTopCat` induces the identity monad,
and its right adjoint is not monadic for any adjunction; with Awodey
§10.3's poset example over the propositional setoids and over `Sets`,
where the identity monad becomes the truncation monad) added ONE block
of 172 names over five new modules, `Monad/Identity.v`,
`Instance/Top/Monadicity.v`, `Instance/Top/Monadicity/TypeValued.v`,
`Instance/Sets/Propositional/Full.v` and `Instance/Pos/Monadicity.v`,
every one "Closed under the global context" (the list below);
12716 + 172 = 12888.
An earlier revision of this paragraph gave
**12716**, the figure on 2026-09-30 after #468 (Mac Lane §VI.2 Exercise 3:
morphisms of monads on one category, the category of monads, proved
equivalent to Mac Lane's own Mon_{X^X}, and the functor θ* between
Eilenberg–Moore categories that a morphism induces, with G^T ∘ θ* =
G^{T'} at `eq_refl` on objects and on arrows and at `Cat`'s ≈, and the
transformation F^T ⇝ θ* ∘ F^{T'}; with bridges to the laws of a monad
transformer and to the functors on algebras that #464 and #466 built
by hand) added ONE block of 97 names over six new modules,
`Monad/Morphism.v`, `Monad/Morphism/Algebra.v`,
`Monad/Morphism/Monoid.v`, `Monad/Morphism/Transformer.v`,
`Instance/Fun/Action/Monad/BG/Morphism.v` and
`Instance/SupLat/Free/Morphism.v`, every one "Closed under the global
context" (the list below); 12619 + 97 = 12716.
An earlier revision of this paragraph gave
**12619**, the figure on 2026-09-30 after #467 (Mac Lane §VI.2 Exercise 2, "Show
that G^T : X^T → X creates limits": the Eilenberg–Moore forgetful
functor creates limits, a development that had shipped with #406 and
that #467 ties to the exercise, with the uniqueness clause of Mac Lane's
Definition proved at `≈` and its on-the-nose form refuted) added ONE
block of 65 names over two modules that already existed,
`Monad/Eilenberg/Moore/Limit.v` and
`Monad/Eilenberg/Moore/Limit/Examples.v`, every one "Closed under the
global context" (the list below); 12554 + 65 = 12619. An earlier
revision of this paragraph gave
**12554**, the figure on 2026-09-30 after #466 (Mac Lane §VI.2 Exercise 1,
"Complete semi-lattices (E. Manes; thesis)": the covariant power set
is a monad on `Sets`, its algebras are the complete semilattices, and
the category of complete semilattices and sup-preserving maps is
isomorphic in `Cat` to its Eilenberg–Moore category, with Awodey's
Example 10.5 and Exercise 10.6.5, Riehl's (2nd ed.) Example 5.1.5(i)
by her own route as well, the free/forgetful adjunction and the
monadicity of the forgetful functor) added ONE block of 152
names over five new modules, `Instance/Sets/Powerset/Monad.v`,
`Instance/Sets/Powerset/Monad/Riehl.v`, `Instance/SupLat.v`,
`Instance/SupLat/Free.v` and `Instance/SupLat/Examples.v`, every one
"Closed under the global context" (the list below); 12402 +
152 = 12554. An earlier revision of this paragraph gave
**12402**, the figure on 2026-09-30 after #465 (Mac Lane §VI.2's
example "Modules": the monad R ⊗ (−) on `Ab` is the monad of the
free/forgetful adjunction of the left R-modules and its algebras are
the modules, with Riehl's (2nd ed.) Examples 5.2.6(ii) and 5.5.7(i), the
forgetful functor monadic directly and by Beck's precise theorem, and
her Corollary 5.6.10, the forgetful functor creating every colimit
that exists in `Ab`, proved directly, with the premises of her own
route) added ONE block of 94 names over three new modules,
`Instance/Mod/TensorMonad.v`, `Instance/Mod/TensorMonad/Cocontinuous.v`
and `Instance/Mod/Colimit/Creation.v`, every one "Closed under the
global context" (the list below); 12308 + 94 = 12402. An earlier
revision of this paragraph gave **12308**,
the figure on 2026-09-29 after #464 (Mac Lane §VI.2's example
"Group actions": the monad G × (−) on `Sets` is the monad of the
free/forgetful adjunction of the G-sets and its algebras are the G-sets,
with Riehl's Exercise 5.5.iv, the forgetful functor monadic by Beck's
precise theorem, at the G-sets and at her literal functor category)
added ONE block of 104 names over two new modules,
`Instance/Fun/Action/Monad.v` and `Instance/Fun/Action/Monad/BG.v`,
every one "Closed under the global context" (the list below);
12204 + 104 = 12308. An earlier revision of this
paragraph gave **12204**, the figure on 2026-09-29 after #463
(Mac Lane §VI.1's display
(3) and §VI.2's example "Closure": a monad on a preorder is a closure
operator and its algebras are the closed elements, with Awodey's
adjunction on the closed elements, the interior-operator duals, Seven
Sketches' modal operator on propositions, and Riehl's interior and
closure on the subsets of a space over `PTopCat`) added ONE block of
201 names over seven new modules, `Structure/Thin/Monad.v`,
`Construction/Reflective/Idempotent/Induced.v`,
`Instance/Proset/Monad.v`, `Instance/Proset/Monad/Awodey.v`,
`Instance/Proset/Monad/Interior.v`, `Instance/Props/Modal.v` and
`Instance/Top/Interior.v`, the record `ClosureOperator` with its
constructor and projections included, every one "Closed under the
global context" (the list below); 12003 + 201 =
12204. An earlier revision of this paragraph gave **12003**,
the figure on 2026-09-29 after #462 (Mac Lane §V.9 Exercise 1,
the connected components of locally connected spaces left adjoint to
the discrete space and without a left adjoint of their own, with
Riehl's Example 3.3.2, the path components as the colimit functor
after P) added ONE block of 256 names over three new modules,
`Adjunction/Continuity/Equalizer.v`, `Instance/Top/Components.v` and
`Instance/Top/Components/Paths.v`, the `Program` obligations and the
inductive `zig_pt` with its constructors and schemes included, every
one "Closed under the global context" (the list below);
11747 + 256 = 12003. An earlier revision of this
paragraph gave **11747**, the figure the same day after #410 (Mac
Lane §V.1's p-adic solenoid, the limit
of the tower of circles under the p-fold wrapping map, with the second
half of Riehl's Example 3.6.3) added ONE block of 336 names over
three new modules, `Instance/Top/Circle.v`, `Instance/Top/Solenoid.v`
and `Instance/Top/Solenoid/Presentations.v`, the `Program` obligations
included, every one "Closed under the global context" (the list
below); 11411 + 336 = 11747. An earlier revision
of this paragraph gave **11411**, the figure on 2026-09-27 after #370
(Mac Lane §IV.3's examples of reflective and
coreflective subcategories, with Riehl's Example 4.6.13 (ii) and (iv)
and Exercise 5.3.ii) added 236 names over eight of its nine new
modules, every one "Closed under the global context" (the list below),
the ninth, `Instance/Met/Uniform.v`, being reals-bound and priced in the
metric-space section instead; 11175 + 236 = 11411.
An earlier revision of this paragraph gave **11175**, the figure on
2026-09-25 after #461 (Mac Lane §V.9's Proposition 2 and Exercises 4
and 5: the separation axioms and Hausdorff spaces over the Prop-valued
spaces of `Instance/Top/Prop.v`, with the Hausdorff reflection by the
general adjoint functor theorem) added ONE block of 268 names over
three new modules, `Instance/Top/Separation.v`,
`Instance/Top/Hausdorff.v` and `Instance/Top/Hausdorff/TypeValued.v`,
the records' `Build_` constructors and the inductive's constructors
and schemes included, every one "Closed under the global context" (the
list below); 10907 + 268 = 11175. An earlier
revision of this paragraph gave **10907**, the figure the same day
after #459 (Mac Lane §V.9's Constructions 5 and 6: the
collapse X/A as a wide coequalizer in the Type-valued `Top`, and the
category of pairs with the quotient left adjoint into pointed spaces)
added ONE block of 154 names over two new modules,
`Instance/Top/Quotient.v` and `Instance/Top/Quotient/Pairs.v`, the
`Program` obligations, the inductive's constructors and schemes and the
records' `Build_` constructors included, every one "Closed under the
global context" (the list below); 10753 + 154 =
10907. An earlier revision of this paragraph gave **10753**, the
figure the same day after #458 (Mac Lane §V.9's Remarks 1 and 2 and Exercise 3:
the completeness and cocompleteness of the Prop-valued spaces of
`Instance/Top/Prop.v`, and their refutations above the points) added ONE
block of 326 names over six new modules, `Instance/Top/Complete.v`,
`Instance/Top/Complete/ConeComma.v`, `Instance/Top/Complete/Refutations.v`,
`Instance/Top/Cocomplete.v`, `Instance/Top/Cocomplete/Refutations.v` and
`Instance/Top/Cocomplete/TypeValued.v`, `Program` obligations included,
every one "Closed under the global context" (the list below);
10427 + 326 = 10753. An earlier revision of this
paragraph gave **10427**, the figure on
2026-09-24 after #457 (Mac Lane §V.9's sliced adjoint inverses:
Proposition 1 and its dual, and the subspace and quotient topologies
over the Prop-valued spaces of `Instance/Top/Prop.v`) added ONE block
of 343 names over five new modules, `Structure/SlicedInverse.v`,
`Structure/SlicedInverse/Strict.v`, `Instance/Top/Prop.v`,
`Instance/Top/Subspace.v` and `Instance/Top/Subspace/TypeValued.v` —
90 `Program` obligations among them, counted by the substring
`_obligation_` — every one "Closed under the global context" (the list
below); 10084 + 343 = 10427. An earlier revision
of this paragraph gave **10084**, the figure the same day after #455
(the Stone–Čech development, Mac Lane §V.6 and
§V.8 Construction 1 and Exercise 4) added ONE block of 74 names
over two new modules, `Instance/Top/StoneCech.v` and
`Instance/Top/StoneCech/Refutations.v`, with no `Program` obligation
among them, every one "Closed under the global context" (the list
below); 10010 + 74 = 10084. An earlier revision
of this paragraph gave **10010**, the figure the same day after #454
(Watt's theorem with Mac Lane §V.8 Exercises 2 and 3) added ONE block
of 469 names over seven new modules — 113 `Program` obligations and
356 other names, counted over the block's `Print Assumptions` lines,
the obligations by the substring `_obligation_` — every one "Closed
under the global context" (the list below); 9541 + 469 = 10010. An
earlier revision still gave
**9541**, the figure on 2026-09-23 after #453 (the special adjoint
functor theorem as a characterization, Mac Lane §V.8 Theorem 2 and its
Corollary) added ONE block of 93 names over four new modules, every one
"Closed under the global context" (the list below). An earlier
revision still gave **9448**, the figure the same day after #452 (the
special initial-object theorem, Mac Lane §V.8 Theorem 1) added ONE
block of 70 names over four new modules, every one "Closed under the
global context" (the list below); 9448 + 93 = 9541. An earlier
revision still gave **9378**, the figure the same
day after #451 (well-powered and co-well-powered categories,
Mac Lane §V.8) added ONE block of 138 names over ten modules, every one
"Closed under the global context"; the ten modules' other 22 names, all
in `Adjunction/SAFT.v`, were gated before, so the gate carries all 160
of their constants (the list below); 9378 + 70 = 9448. An earlier
revision still gave **9240**, the figure the same day after #450 (colimits
in algebraic categories by the adjoint functor theorem) added ONE block
of 258 names over nine modules, every one "Closed under the global
context"; 9240 + 138 = 9378. An earlier revision still gave **8982**,
the figure on 2026-09-17, against **8773**
immediately before the PR "algebraic carriers are sets". That PR's
phases moved it 8773 → 8808 (universe hygiene on the adjoint-functor
path) → 8815 (the CMon, Ab, RMod and rig fields) → 8929 (the
unconditional tensor, balanced tensor and free rings) → 8965 (the
non-circular free group) and on to 8982 with the
documentation-and-guards pass. Everything the PR added is gated
and every gated constant reports "Closed under the global context" —
the `PropEquiv` class and its transports, the three new object-record
fields (`cmon_prop`, `rig_prop`, `grp_prop`) and the hom, limit,
kernel and product transports built on them, `Adjunction/GAFT/Resize.v`
and `Theory/Size.v`'s `SmallType`, and every constant of the
unconditional tensor, free-ring and free-group applications. Two gate
lines were REMOVED and the removal is not a shrinkage of coverage:
`bs_eq_rect` and `bs_eq_rec` (`Instance/Mod/Bimodule.v`) no longer
exist, `bs_eq` having become a `Prop` inductive, which generates
`_ind` and `_sind` only — both of those were already gated two lines
away, and the recipe carries an in-recipe note saying why, keyed to the phrase "bs_eq_rect and bs_eq_rec were gated here". The
target stopped compiling until those two lines went. Correction (#1416):
`make check` includes `print-assumptions`, as does the default Nix package's
`checkPhase`, reached by CI and the lefthook `nix-check` command.

This (re-)builds the library and prints the assumption set of the
following specific definitions:

- `Hypergraph`
- `PROP`
- `Cospan_Hypergraph`
- `DecoratedCospan_Hypergraph`
- `spider_collapse`
- `spider_frobenius`
- `Hypergraph_CompactClosed`
- `ZX_Cat`

For decorated cospans (#872), the target also checks
`Coproduct_SymmetricMonoidal`, `add_decoration_exchange`,
`DecCospan_Coherent_from_lax`, `DecCospan_Bifunctor_Coherent_from_lax`,
`DecCospan_Monoidal_Coherent_from_lax`, `DecCospan_Braided_Coherent_from_lax`,
`DecCospan_Symmetric_Coherent_from_lax`, `DecCospan_Hypergraph_Coherent_from_lax`,
`dec_cospan_scfa`, `DecoratedCospan_Hypergraph_Sets`, and both witnesses
`FinSetIdentityHypergraph` and `BookHypergraph` in `Test/ProbeDecoratedCospan872.v`.

For the single-object spider (#867), the target also checks
`fold_mu_of`, `unfold_delta_of`, `fold_eta_of`, `fold_eps_of`,
`canonical_spider_of`, and its small cases `canonical_spider_of_0_0`,
`canonical_spider_of_0_1`, `canonical_spider_of_1_0`,
`canonical_spider_of_1_1`, `canonical_spider_of_1_1_id`,
`canonical_spider_of_2_1`, `canonical_spider_of_1_2`, and
`canonical_spider_of_2_2`.  It checks the hypergraph wrappers `fold_mu`,
`unfold_delta`, `fold_eta`, `fold_eps`, `canonical_spider` and their
small cases `canonical_spider_0_0`, `canonical_spider_0_1`,
`canonical_spider_1_0`, `canonical_spider_1_1`,
`canonical_spider_1_1_id`, `canonical_spider_2_1`,
`canonical_spider_1_2`, `canonical_spider_2_2`, and the conditional
`canonical_spider_0_0_id`; and the results `fold_mu_unfold_delta_id` and
`fold_eps_eta_I`.  From `Test/ProbeSpider867.v` it checks
`old_fold_mu_agrees`, `old_unfold_delta_agrees`, `old_fold_eta_agrees`,
`old_fold_eps_agrees`, `old_positive_spider_agrees`, `SpiderZFrobenius`,
`spider_z_not_special`, `spider_z_zero_scalar`,
`spider_z_zero_to_two_not_independent`,
`spider_z_two_to_zero_not_independent`, and `connected_zero_not_identity`.
Each is closed under the global context; the two last examples distinguish
the connected spider from independent branches or an identity scalar.

For connected spider normal forms (#868), `make print-assumptions` checks
all declarations below in `Structure/Monoidal/Hypergraph/Spider/NormalForm.v`:
`spider_fold`, `spider_unfold`, `spider_fold_step`, `spider_unfold_step`, `spider_fold_add`,
`spider_unfold_add`, `canonical_spider_as_fold_unfold`, `fold_mu_of_unfold_delta_of_id`,
`spider_compose_canonical_of`, `spider_compose_canonical`, `spider_tensor_factor`,
`spider_par_canonical_of`, `spider_par_canonical`, `SpiderWirePerm`, `denote_spider_perm`,
`spider_fold_two_pre`, `spider_unfold_two_post`, `spider_fold_perm`, `spider_unfold_perm`,
`spider_perm_absorb`, `ConnectedSpiderExpr`, `denote_connected_net`, `spider_normal_form`,
`seven_sketches_656_left`, `seven_sketches_656`, `seven_sketches_657_four`,
`seven_sketches_657_four_equal_one`, `spider_swap2`, `spider_rotate4`, `spider_rotate4_twice`,
`spider_rotate3_right`, `seven_sketches_657_six_AB`, `seven_sketches_657_six_DAB`,
`seven_sketches_657_six_layout`, `seven_sketches_657_six`, `seven_sketches_657_six_equal_one`,
`seven_sketches_657_four_equal_six`, `seven_sketches_657_top`, `seven_sketches_657_bottom_three`,
`seven_sketches_657_bottom_five`, `spider_tensor_net`, `seven_sketches_657_three_equal_five`.
The `Instance/FinSet/Monoidal.v` declarations `FinSet_Monoidal`,
`FinSet_BraidedMonoidal`, `FinSet_SymmetricMonoidal`, `FinSet_shared_monoidal`,
`finset_position`, `finset_transport_position`, `finset_split_position`,
`FinSet_StrictMonoidal`, `FinSet_tensor_is_cover` and `FinSet_braid_is_paws`
are checked too.  From `Instance/FinSet/PROP.v` the gate checks
`FinSet_PROP`, `FinSet_StrictPROP`, `FinSet_prop_data`, `FinSet_prop_hom`,
`FinSet_prop_id`, `FinSet_prop_sym`, `FinSet_prop_comp`, `FinSet_prop_tensor`,
`FinSet_prop_tensor_is_cover`, `FinSet_prop_tensor_left`,
`FinSet_prop_tensor_right`, `FinSet_prop_sym_is_paws`, `finset_ex55_f`,
`finset_ex55_g`, `finset_ex55_tensor`, `finset_ex55_comp`, `finset_ex55_sym`,
`finset_ex55_f_values`, `finset_ex55_g_values`, `finset_ex55_tensor_values`,
`finset_ex55_comp_values`, `finset_ex55_id_values` and `finset_ex55_sym_values`.
It checks the 17 named definitions and examples in `Test/ProbeFinSetPROP827.v`
(the `Definition` and `Example` declarations), too.  Each is closed under the
global context; the strictness proof uses finite-position injectivity and
transport, not functional extensionality.

For #828 the gate checks `Groupoid_Forget` and its three obligations in
`Construction/Groupoid.v`, retaining the checks on the `ForgetCore` alias,
its faithfulness and the core adjunction. It checks `Bij_empty`, `Bij_PROP`,
`Bij_StrictPROP` and the permutation normal form in the empty-signature
construction, including both directions of `FreePROP_Empty_iso_Bij` and
the examples in `Test/ProbeBij828.v`. The arity transports use decidable
equality of natural numbers, not a general proof irrelevance axiom.

For #830 the gate checks the finite-relation PROP and its strict refinement,
the fully faithful inclusion in `Rel`, skeletality, the operations and worked
tables in `Instance/FinRel.v`, and the examples in `Test/ProbeFinRel830.v`.
The finite selection in `FinRel_Skeletal` stays in `Prop` and needs no choice
axiom.

It also checks `StrictPROP`, `prop_of_nat_bijective`, `prop_index`,
`prop_named_index`, `prop_index_named`, `strict_prop_injective`,
`strict_prop_every_object_iter`, `prop_object_setoid`, `prop_object_monoid`,
`prop_nat_to_obj`, `prop_obj_to_nat`, `prop_object_monoid_iso`,
`PROPBookData`, `prop_book_data`, `StrictPROP_of_FreePROP` and
`StrictPROP_of_PresentedPROP` in `Construction/PROP/StrictPROP.v`.  Its
bijection uses the Type-valued `Unique` witness and needs no choice axiom.
It also checks the named definitions, counterexamples, nonliteral-object
witness, larger-universe probe and book accessor probes in
`Test/ProbeStrictPROP826.v`: `ConstantPROP`, `constant_names`,
`constant_omits_one`, `constant_not_strict`, `AllEquations`,
`presented_all_parallel`, `strict_swap_collapses`, `RepeatStrictPROP`,
`repeat_index_two`, `repeat_round_trip`, `free_iso`, `presented_iso`,
`repeat_iso`, `large_object_monoid_iso`, `book_identity`, `book_composition`,
`book_symmetry` and `book_tensor`.  Each reports "Closed under the global
context".

It also checks `FinSetCospan`, `CospanOperad`, `CospanOperad_types`,
`CospanOperad_operations`, `CospanOperad_substitution`,
`CospanOperad_identity_unitor`, `CospanOperad_identity`, `ex696_f`,
`ex696_g`, `ex696_substitution`, `ex696_nesting`, `ex696_result_arity`,
`ex696_pushout`, `ex696_direct`, `ex696_fold_as_mor`, `ex696_fold_h2_id`,
`ex696_fold_identity`, `ex696_substitution_reduced`, `ex696_reduced_direct`
and `ex696_substitution_direct` in `Instance/FinSet/Cospan/Operad.v`; each reports "Closed under the global
context".  List UIP for `CospanOperad` follows from decidability of equality
on naturals.

For the circuit algebra (#881), the closed-only audit checks:

- `Instance/Circuit/Marked.v`: `MarkedCirc`, `wire_circuit`, `wire_tensor`, `wire_decorated`.
- `Instance/Circuit/Algebra.v`: `assemble`, `assemble_identity`, `assemble_substitution`, `assemble_symmetry`, `CircAction`, `CircAlgebra_with_UIP`, `assemble_decorated`.
- `Instance/Circuit/Example6100.v`: `ex6100_edges`, `ex6100_vertex_count`, `ex6100_rows`, `closed_circuit_assembly`, `ex688_edges`, `exercise_6_88`.

The concrete results that depend on list UIP are recorded separately under
“Stdlib axioms” below.

It also checks these declarations in `Test/ProbeSpider868.v`:
`spider868_single_object_fusion`, `spider868_two_wires`, `spider868_full`, `spider868_zero_glue`,
`spider868_wire`, `spider868_no_fin_two_one`,
`spider868_wires_not_spider`, `spider868_zero_glue_not_spider`, `spider868_perm_reverse`,
`spider868_route`, `Spider868Graph`, `spider868_graph`, `spider868_parallel_graph`,
`spider868_exercise_657_three_graph`, `spider868_exercise_657_five_graph`,
`spider868_example_656_graph`, `spider868_exercise_657_four_graph`, `spider868_mutant_DAB`,
`spider868_mutant_layout`, `spider868_mutant_six`, `spider868_six_port_probe_detects_swap_mutation`,
`spider868_exercise_657_six_graph`, `spider868_member`, `spider868_add`, `spider868_visit`,
`spider868_flood`, `spider868_graph_connected`, `spider868_example_656_connected`,
`spider868_exercise_657_four_connected`, `spider868_exercise_657_six_connected`,
`spider868_exercise_657_three_disconnected`, `spider868_exercise_657_five_disconnected`,
`spider868_two_identity_wires_disconnected`, `spider868_cospan_scfa`, `spider868_cospan_656`,
`spider868_cospan_657_six`, `spider868_scalar_connected`.
The audit also covers the permutation inverse and its two categorical
inverse laws (`spider_perm_inverse`, `spider_perm_inverse_involutive`,
`spider_perm_inverse_left`, `spider_perm_inverse_right`) and the probe
agreement `spider868_perm_reverse_agrees`.
All are closed under the global context.  The normal-form theorem is for
`ConnectedSpiderExpr`; no general translation from every graph-connected
`SpiderExpr` is certified by this audit.

For the Frobenius PROP equivalence (#869), `make print-assumptions`
checks the general `sme_quasi_inverse`, `sme_counit_unit` and
`sme_counit_tensor`; `FinSetCospan_PROP` and `FinSetCospan_HomEqProp`;
`FrobSMT`, `Presented_SCFA`, `FrobInterp_Symmetric`,
`FrobInterp_presented_spider`, `FrobInterp_Full`,
`presented_forward_comp`, `presented_backward_comp`,
`presented_cospan_respects`, `presented_cospan_braid`,
`RouteInterchange.factor_span`, `presented_pushout_interchange`,
`presented_cospan_compose`, `presented_cospan_retraction`,
`FrobInterp_Faithful` and `frobenius_prop_equiv_cospan_finset`.
It checks the three exercise-separation theorems, `loop_not_id`, the
nontriangular-counit probe and its two computed inverse comparisons, and
the symmetric inverse witness in `Test/ProbeFrob869.v` as well. The
precise qualified list is in the target in `Makefile`. This is an audit of
those named constants, not of every declaration in their modules.

For the simplified signal-flow free PROP (#842), `make print-assumptions`
checks `RigCarrierLeibniz`, `rig_equiv_eq`, the natural and boolean
instances, `SFSig`, `SFG`, the five exported arrows and the source and
functor-image Properness proofs, the arity classifier and its soundness,
completeness and decision proofs, and the packed pairwise-distinctness
statement in `Instance/SignalFlow.v`. It also checks the named witnesses
and counterexamples in `Test/ProbeSignalFlow842.v`, including the
nonseparated rig and the proof that free generators of the same arity
reflect label equality. The exact qualified list is in `Makefile`. The
separation class is a hypothesis of `SFG` and its exported arrows, not an
axiom or a property of arbitrary `RigObject` carriers.

For symmetric monoidal preorders (#771), `make print-assumptions` checks
the thin isomorphism equivalences, `StrictTensorCommutative`, the weak
order data and its categorical constructions, the strict book data and
its skeletal comparison, the Prop-valued hom-preorder constructions, and
the ordinary and symmetric Type-valued thin-category characterizations.
It checks the named natural-addition, nonskeletal and noncommutative word
witnesses in `Test/ProbeMonoidalPreorder771.v` as well. The exact qualified
list is in `Makefile`; no choice of arrows from Prop-inhabited homs is
asserted, and no arbitrary quotient or skeleton existence is assumed.

For the free and commutative squares (#804), `make print-assumptions` checks the declarations in `Instance/Square/Free.v` and the examples in `Test/ProbeFreeSquare804.v`, including the decision procedures, strict uniqueness, reverse refutation and strict isomorphism eliminating the diagonal. The exact qualified list is in `Makefile`. All are closed under the global context.

For binary preservation and generative effects (#764), `make print-assumptions`
checks the comparisons in `Structure/Limit/BinaryComparison.v`, the order
predicates and their consequences in `Instance/Poset/Preservation.v`, the
finite adjunction and its counterexample in `Instance/Poset/Generative.v`,
and the controls in `Test/ProbeGenerative764.v`. All 59 queries (the `Print
Assumptions` entries for these four modules in `Makefile`) report “Closed
under the global context”.

For the meet and join calculus (#761), `make print-assumptions` checks the named definitions and proofs in `Instance/Poset/Meet.v`, `Instance/Poset/Examples.v` and `Test/ProbeMeet761.v`, including the nonexistence and non-skeletality witnesses. The subset comparisons use the two given bounds, not choice or completeness. The exact qualified list is in `Makefile`.

For discrete commutative monoids (#772), `make print-assumptions` checks the named constructions and exercise lemmas in `Instance/Discrete/Monoidal.v` and the witnesses in `Test/ProbeDiscreteMonoidal772.v`. Thinness on `DiscreteCat A` is an explicit hypothesis of that coherence proof, discharged on naturals by decidable equality; the discrete preorder and the setoid construction need no such hypothesis.

For the fixed-carrier free preorder (#763), `make print-assumptions` checks `multi_least_preorder`, `multi_monotone` and the declarations of `Instance/Poset/RelClosure.v` and `Test/ProbeRelClosure763.v`. `decode_complete` takes pointwise decidability explicitly. The probe proves that unrestricted mask completeness is equivalent to excluded middle, not that excluded middle holds. The adjunction and maps-out isomorphism need no decidability or choice.

For finite chains (#765), `make print-assumptions` checks all named declarations in `Instance/Poset/Chain.v` and `Test/ProbeChain765.v`. They are closed under the global context. The comparison uses the finite enumeration's retraction, and the choice of ordinal arrows uses the two conversions between `le_t` and natural-number ≤.

For the preorder adjoint functor theorem (#737), `make print-assumptions`
checks the named declarations in `Instance/Pos/AFT.v`, its meet and binary
satellites, and `Test/ProbePosetAFT737.v`. The constructed adjoints use
chosen bounds as Type-valued data; no choice axiom is assumed. The Boolean
complete-target probe takes informative weak excluded middle as an explicit
argument. The exact qualified gate is in `Makefile`.

For divisibility (#758), `make print-assumptions` checks the named declarations of `Instance/Poset/Divisibility.v` and `Test/ProbeDivisibility758.v`, including the finite arrow and cover specifications, both binary universal properties, both arbitrary-diagram characterizations and the refuted bounds. They are closed under the global context. The exact qualified list is in `Makefile`.

For unital commutative quantales (#799), `make print-assumptions` checks
all named non-local declarations of `Structure/Quantale.v`, its product and
thin-category dictionary, `Instance/Quantale/Bool.v`, and the non-real
`Test/ProbeQuantale799.v` examples. They are closed under the global
context. `bool_quantale` takes informative weak excluded middle as an
explicit argument; `bool_quantale_iff_wlem` proves it necessary for that
Boolean quantale's chosen arbitrary joins. The exact gate is in `Makefile`.

`Instance/Poset/Numeric.v` (#759) is split across the closed gate. A
per-declaration `Print Assumptions` sweep of its 28 named definitions,
lemmas and theorems reports:

- Closed under the global context, and gated in `Makefile`: `Z_Setoid`,
  `Z_PreOrder`, `Z_Proset`, `Z_TotalOrder`, `nat_in_Z`,
  `comprehension_nat_nonneg`, `comprehension_nat_not_positive`,
  `comprehension_empty` and `R_PropEquiv`.
- `sig_forall_dec` only: `R_PreOrder`, `R_Proset`, `R_order_preserving`,
  `R_additive`, `R_monotone_functor`, `shift` and `negate`.
- `sig_forall_dec` and `functional_extensionality_dep`: `R_TotalOrder`,
  `inv_succ_infimum_zero`, `inv_succ_meet_zero`, `R_Add_CMon`,
  `R_additive_hom`,
  `shift_order_preserving`, `shift_not_additive`, `negate_additive`,
  `negate_not_order_preserving`, `order_preserving_not_additive`,
  `additive_not_order_preserving` and `identity_both`.

Both are inherited from the standard library's classical real line; the
file declares no axiom.

For the ordered-commutative-monoid recipe (#774), the 9 `Print Assumptions`
queries in `Makefile` for `Structure/Monoidal/Preorder/OrderedMonoid.v`
report “Closed under the global context”. Its instance at the reals,
`Instance/Reals/Monoidal.v`, is outside that gate: each of its 8 named
constants (`Reals_Additive_OrderedMonoid`, `Reals_Additive_MonoidalPreorder`, `Reals_Additive_SymmetricMonoidal`, `reals_add_monotone`, `reals_add_unit`, `reals_add_assoc`, `reals_add_comm`, `reals_tensor_unit`) reports
`sig_forall_dec` and `functional_extensionality_dep`, the footprint already
recorded above for the real-arithmetic constants of
`Instance/Poset/Numeric.v`.

`Instance/Poset/Numeric/Monoidal.v` (#783) is split across the closed gate.
A per-declaration `Print Assumptions` sweep of its 18 named constants
reports `Z_Add_OrderedMonoid`, `Z_Add_MonoidalPreorder`, `Z_add_weak` and
`nat_add_base` closed under the global context, and these are gated in
`Makefile`. Each of the other 14 (`reals_add_weak`, `nat_into_R_strict_monotone`, `floorZ`, `floorZ_spec`, `floorZ_unique`, `floorZ_monotone`, `floor_lax_monotone`, `floorZ_half`, `floorZ_two_halves`, `floor_not_strong`, `floorN`, `clamped_floor_not_lax`, `floorN_superadditive_nonneg`, `floorZ_INR`) reports
`sig_forall_dec` and `functional_extensionality_dep`, the footprint of the
classical real line recorded above for `Instance/Poset/Numeric.v`.

The concrete extended-real `Instance/Quantale/Cost.v` is deliberately
outside that closed gate. A per-declaration `Print Assumptions` sweep of
its 18 named definitions and lemmas reports:

- `Cost`, `cost_order`, `cost_zero`, and `cost_infinity`: `sig_forall_dec`.
- `cost_preorder`, `cost_plus_nonnegative`, `cost_plus`, `cost_residual`,
  and `cost_residuation`: `sig_forall_dec` and
  `functional_extensionality_dep`.
- `cost_ext` and `cost_antisymmetric`: `sig_forall_dec` and
  `proof_irrelevance`.
- `Cost_OrderedMonoid`, `cost_monoidal` and `cost_closed`: `sig_forall_dec`,
  `functional_extensionality_dep`, and `proof_irrelevance`.
- `cost_bound_dec` and `cost_joins`: `sig_forall_dec`, `sig_not_dec`,
  and `functional_extensionality_dep`.
- `cost_quantale` and `cost_skeletal`: all four, `sig_forall_dec`, `sig_not_dec`,
  `functional_extensionality_dep`, and `proof_irrelevance`.

The two `sig_*` names are `ClassicalDedekindReals` assumptions of the
standard real construction and completeness; `proof_irrelevance` is
used by `cost_ext` to identify nonnegativity proofs. These are inherited
only by the concrete real model and its probes, not by generic quantales.

`Instance/Cost.v` (#781), Cost as a symmetric monoidal preorder with its
opposite, is outside the gate for the same reason. The same sweep of its
14 named constants reports `sig_forall_dec` alone for
`cost_infinity_bottom`, `cost_zero_top` and `cost_le`, and
`sig_forall_dec`, `functional_extensionality_dep` and `proof_irrelevance`
for the other 11: `Cost_TotalOrder`, `Cost_SymmetricMonoidalPreorder`,
`Cost_SymmetricMonoidal`, `cost_unit_tensor`, `cost_plus_infinity`,
`cost_plus_monotone`, `cost_plus_unit`, `cost_plus_assoc`,
`cost_plus_comm`, `Cost_op_SymmetricMonoidal` and
`Cost_op_identification`.

`Instance/Cost/Bool.v` (#784), the monoidal monotones between Bool and
Cost, is split across the gate. The same sweep of its 27 named constants
reports `two_of_bool`, `bool_two_order`, `bool_two_unit`,
`bool_two_tensor` and `bool_weak` closed, and these are gated in
`Makefile`. The other 22 report:

- `bool_to_cost`, `cost_to_bool_finite` and
  `cost_to_bool_finite_section`: `sig_forall_dec`.
- `cost_to_bool_zero`, `cost_one` and `cost_to_bool_maps_differ`:
  `sig_forall_dec` and `functional_extensionality_dep`.
- `cost_to_bool_finite_spec`: `sig_forall_dec` and `proof_irrelevance`.
- the remaining 15 (`cost_weak`, the three `*_strict` monotones, their
  nine `*_monotone`, `*_unit` and `*_tensor` clauses,
  `cost_to_bool_zero_spec` and `cost_to_bool_zero_section`):
  `sig_forall_dec`, `functional_extensionality_dep` and
  `proof_irrelevance`.

`Instance/Cost/Metric.v` (#787), Lawvere metric spaces as categories
enriched in Cost, is outside the gate: none of its 26 named constants is
closed. The same sweep reports:

- `FinCost`, `fincost_order`, `fincost_preorder`, `FinCost_Category` and
  `cost_of_fin`: `sig_forall_dec`.
- `Cost_Category` and `R_dist`: `sig_forall_dec` and
  `functional_extensionality_dep`.
- `fincost_ext` and `fin_of_cost`: `sig_forall_dec` and
  `proof_irrelevance`.
- the remaining 17 (`Cost_Monoidal`, `LawvereMetricSpace`,
  `lawvere_dist`, `lawvere_dist_refl`, `lawvere_triangle`,
  `lawvere_of_dist`, `R_LawvereMetricSpace`, `short_map`,
  `cost_functor_iff_short`, `FinCost_OrderedMonoid`, `FinCost_Monoidal`,
  `fin_enriched_on`, `fin_enriched`, `fin_enriched_on_of`,
  `finite_cost_enrichment_iff`, `lawvere_of_fin` and
  `lawvere_of_fin_finite`): `sig_forall_dec`,
  `functional_extensionality_dep` and `proof_irrelevance`.

For the Hausdorff distance of a quantale (#794), `make print-assumptions`
checks every named constant of `Structure/Quantale/Hausdorff.v` and
`Instance/Quantale/BoolHausdorff.v`. All are closed; the Boolean reading
takes #799's hypothesis, and for its plain existential excluded middle, as
arguments. `Instance/Cost/Regions.v` is outside the gate. `Print Assumptions`
reports `sig_forall_dec` for `spain`, `boston` and `us`, and the four
assumptions of `cost_quantale` for its other seven constants.

For the change of base from Cost to Bool (#793), `make print-assumptions`
checks the four closed constants of `Instance/Cost/BaseChange.v`:
`bool_related`, `bool_related_preorder`, `Region` and `region_below`. The
other twelve are outside the gate:

- `region_points`: `sig_forall_dec`.
- `zero_monotone`, `finite_monotone`, `basechange_zero`,
  `basechange_finite`, `basechange_zero_preorder`,
  `basechange_finite_preorder` and `basechange_zero_vs_finite_differ`:
  `sig_forall_dec`, `functional_extensionality_dep` and
  `proof_irrelevance`.
- `ThreeRegions`, `region_dist_nonzero`, `regions_preorder` and
  `regions_preorder_containment`: the four assumptions of `cost_quantale`.

For the rig of a quantale (#840), `make print-assumptions` checks all
non-local definitions and lemmas in `Theory/Algebra/Rig/Quantale.v`,
including `Rig_of_Quantale` and `Bool_Rig_iso_Rig_of_Bool_quantale`.
All are closed; the Boolean isomorphism takes #799's hypothesis explicitly.
In `Instance/Quantale/CostRig.v`, `Print Assumptions` on each of `Cost_Rig`,
`cost_rig_one`, `cost_rig_mul`, `cost_rig_zero` and `cost_rig_min` reports
the same four assumptions as `cost_quantale` above.

For quantale matrices (#789), `make print-assumptions` checks the non-local
declarations in `Structure/Quantale/Matrix.v`, `Instance/Quantale/BoolMatrix.v`
and `Instance/Quantale/Identities.v`. They are closed. `Mat_Bool_is_Rel`
takes both #799's Boolean join hypothesis and ordinary excluded middle as
arguments. In `Instance/Quantale/CostMatrix.v`, `Print Assumptions` reports
`sig_forall_dec` for `cost_identity_two` and the four assumptions of
`cost_quantale` for `cost_identity_entries`.

For the closed-preorder calculus and self-enrichment (#798),
`make print-assumptions` checks all five clauses, the general
symmetric-monoidal composition and beta equation, the preorder and
cartesian comparisons, the Sets comparison, and the named finite-cost
join and enrichment probes. The exact qualified list is in `Makefile`.
The general composition does not assert general self-enrichment or
naturality of `exp_iso`.

For closed symmetric monoidal preorders (#797), `make print-assumptions`
checks `ClosedMonoidalPreorder`, its constructor and fields, the three
order-theoretic exercise steps, `closed_preorder_SymMonClosed`, the
Galois connection, the genuine tensor-hom adjunction and both directions
of `closed_iff_tensor_has_right_adjoint`. It also checks the named finite
natural-cost witness, the noncartesian and nonclosed examples, and the
object and hom-operation round-trip probes in
`Test/ProbeClosedPreorder797.v`. The exact qualified list is in `Makefile`.
The chosen right adjoints are Type-valued data; the result does not extract
them from Prop-level existence by a choice axiom.

The audit target was extended to also cover the phase 5-17 flagship
theorems, each stated parametrically over abstract structure and
each reported "Closed under the global context":

- `lambek` (`Theory/Lambek.v`) — Lambek's lemma
- `GAFT` (`Adjunction/GAFT.v`) — the general adjoint functor theorem;
  since #442 it is also APPLIED at concrete instances and every
  application is itself closed — `free_group_via_GAFT`
  (`Instance/Grp/FreeAFT.v`), Freyd's theorem at `Grp_Forget` on
  `Grp_Complete` and `Grp_Forget_continuous`, and since #443
  `free_rng_ab_via_GAFT` and `free_ring_via_GAFT`
  (`Instance/Rng/AFT.v`) on the new `Rng_Complete`.  All 29 constants
  of the #442 file (20 `.glob` heads plus 9 `Program` obligations)
  and all 241 of #443's three files (75 + 10 for
  `Instance/Ab/Limit.v`, 104 + 18 for `Instance/Rng/Limit.v`, 34 + 0
  for `Instance/Rng/AFT.v`, which uses no `Program` at all) are
  closed and gated.  An earlier revision of this entry added
  "Axiom-freedom is NOT existence here: the solution set fed to the
  theorem is derived from the free-group adjunction the theorem is
  meant to produce, and the file's header says so in capitals —
  doc/INHABITATION.md's `GAFT` row carries the same disclosure".
  That was true when written and is now superseded: in the PR
  "algebraic carriers are sets" (2026-09-17) all three applications
  were retargeted onto solution sets indexed by the `Prop`-valued
  congruences on the relevant term model
  (`Grp_Forget_solution_set_prop`, `Rng_Forget_Ab_solution_set_prop`,
  `Rng_Forget_solution_set_prop`), which presuppose no adjunction.
  Correction (#1416): the three `*_solution_set_from_adjunction` witnesses
  are retained inputs to the corresponding `*_via_GAFT_from_adjunction`
  comparisons in `Instance/Grp/FreeAFT.v` and `Instance/Rng/AFT.v`, not
  pending cleanup. Each new
  constant of that work reports "Closed under the global context", and
  so does every application built on it, so axiom-freedom and
  existence now coincide at these three instances.  The same PR adds
  the unconditional tensor product of modules and balanced tensor
  (`Instance/Mod/TensorAFT.v`) through `representability_theorem`,
  likewise closed and gated.  Since #450 `GAFT` is also applied at the
  DIAGONAL `Δ[J]` of `Grp`, `Rng` and every setoid variety `SVariety E`,
  for every shape within `Cocomplete@{u u0 u u1}` — shape homs AT the
  carrier universe, shape objects at or below it; `Two_Discrete`, whose
  homs sit at `Set`, is refused — (`Grp_colim_via_GAFT`,
  `Rng_colim_via_GAFT`, `SVariety_colim_via_GAFT`, and the cocompleteness
  results `Grp_Cocomplete_via_GAFT`, `Rng_Cocomplete_via_GAFT`,
  `SVariety_Cocomplete_via_GAFT` read off them), and at `SVariety_Forget`
  (`Free_Variety_via_GAFT`), on congruence-indexed solution sets; the
  preservation input is the new `Diagonal_continuous`
  (`Adjunction/Diagonal/Limit.v`) at the diagonal and
  `SVariety_Forget_continuous` (`Instance/Variety/Limit.v`) for the free
  algebra; all 258 names of that PR's gate block are closed and gated
- `beck_monadicity` and `monadic_creates`
  (`Monad/Monadicity/Beck.v`) — Beck's precise monadicity theorem
- `RoundTrip_Equivalence` (`Construction/Grothendieck/RoundTrip.v`) —
  the fibred/indexed round-trip equivalence
- `markov_all_deterministic_iff_cartesian`
  (`Structure/Monoidal/Markov/Fox.v`) — Fox's theorem
- `classifier_classifies` (`Structure/SubobjectClassifier.v`) — the
  subobject classification theorem
- `relations_iso` (`Structure/Topos.v`) — the power-object relations
  isomorphism
- `mate_iso` (`Theory/Bicategory/Mates.v`) — the mates bijection
- `image_mediator_epic` (`Structure/Abelian.v`) — the abelian
  epi-mono factorization mediator
- `CreatesLimit`, `creation_preserves_limit` and
  `creates_limits_Complete` (`Structure/Limit/Creation.v`) — creation
  of limits and Mac Lane's §V.4 Theorem 2
- `em_forget_CreatesAllLimits` and `EM_Complete`
  (`Monad/Eilenberg/Moore/Limit.v`) — limits of algebras are
  computed on carriers

The skeleton development (Mac Lane §IV.4) adds:

- `skeleton_inclusion_is_equivalence`, `skeletons_are_isomorphic`,
  `skeletons_isomorphic_iff_equivalent`, `skeletal_equivalence_is_isomorphism`,
  `skeleton0_skeletal_forces_UIP` (`Theory/Skeleton.v`)
- `skeletality_is_not_equivalence_invariant` (`Theory/Skeleton/Separation.v`)
- `FinSet_Skeletal` (`Instance/FinSet/Skeleton.v`)
- `Proset_Skeletal_iff_Antisymmetric` (`Instance/Proset/Skeletal.v`)
- The `Category.Instance.Poset.Dagger.*` block (#767) checks the dagger preorder round trips and the reconstruction boundary. The equality preorder needs no rigidity hypothesis. The `DiscreteCat` comparison takes `DiscreteRigid`; the converse for thin discrete categories derives object UIP from the existence of an isomorphism, without assuming UIP.

The target further covers the Mac Lane exercise layer — the category of
groups, and the fixed-factor product functor built over it.  These sit
outside the `Theory/`/`Structure/`/`Construction/` scope in which the
library's zero-axiom claim holds: `Instance/Grp.v` is squarely in the
instance layer, which *is* permitted stdlib axioms, and
`Functor/Product/Fixed.v` is a `Functor/` file that depends on it.  The
definitions below are audited precisely because, permission
notwithstanding, each of them turns out to need no axiom at all.  This
is a claim about these named definitions, not about every definition in
either file:

- `Grp`, `Grp_Forget`, `Grp_Zero` (`Instance/Grp.v`) — the category of
  groups, its underlying-set functor, and its zero object; since #450,
  which wrote out the universes of the zero-object constants and of `Z2`
  in place, the seven zero-object constants behind `Grp_Zero` that were
  not gated before (`Grp_trivial`, `Grp_one`, `Grp_one_unique`,
  `Grp_Terminal`, `Grp_zero_hom`, `Grp_zero_hom_unique`, `Grp_Initial`)
  are gated too, with `bool_setoid` and `Z2`, all closed
- `fixed_product_functor`, `fixed_product_transform`,
  `fixed_product_transform_faithful`, `alt_transform`,
  `alt_is_inj_left` (`Functor/Product/Fixed.v`) — the fixed-factor
  product functor `H × −`, the induced transformation `H × − ⟹ K × −`,
  its faithfulness in `f`, the `split f id` spelling of the component,
  and its agreement on the nose with the binoidal composite the tree
  already reaches
- `Grp_fixed_product`, `Grp_fixed_product_transform`,
  `Grp_fixed_product_transform_not_id`, `Grp_Z2_zero_not_iso`
  (`Functor/Product/Fixed.v`) — the same two constructions instantiated
  at `Grp`, together with the two non-vacuity witnesses at `Z/2`
- `Exp_Functor`, `eval_natural`, `Curry_Adjunction`,
  `Curry_Representable` (`Structure/Cartesian/Closed/Adjunction.v`) —
  the currying adjunction `(− × S) ⊣ (−)^S` with `eval` as counit, and
  the representation of `C(− × S, B)` by `B^S`
- `exp_unit` (`Structure/Cartesian/Closed.v`), `curry_eval_fmap` and
  `curry_via_unit` (`Structure/Cartesian/Closed/Adjunction.v`), and
  `Sets_exp_unit_apply` (`Instance/Sets/Cartesian/Closed/Adjunction.v`) —
  the transpose of the identity on a product, the factorization of any
  transpose through it, and its value as an ordered pair in `Sets`
- `exp_global_points`, `exp_global_points_to`, `exp_global_points_from`,
  `exp_global_points_apply`, `exp_global_points_square` and
  `exp_global_points_natural` (`Structure/Cartesian/Closed/Points.v`) —
  arrows as global points of an exponential, naturally in both objects
- `Conjugate`, `conjugate_characterizations` and `conjugate_bijection`
  (`Adjunction/Conjugate.v`) — Mac Lane §IV.7 conjugate natural
  transformations: the hom-set square, its four equivalent
  characterizations, and the conjugation bijection

The target also covers the Mac Lane I.3 witnesses — two functors with
the same object function and different arrow functions — each likewise
"Closed under the global context":

- `S3_two_functors_distinct` and `S3_two_functors_weakly_equal`
  (`Instance/Grp/TwoFunctors.v`) — the strict separation, and the weak
  (natural-isomorphism) identification, of the conjugation-twisted pair
  over the full subcategory of `Grp` on the symmetric group S3
- `Grp_op_twist_is_Id` (`Instance/Grp/TwoFunctors.v`) — the collapse of
  the inversion twist of the whole of `Grp`, which is why that uniform
  candidate does not separate anything
- `free_two_functors_distinct` (`Construction/Free/TwoFunctors.v`) —
  the group-free witness of Fong and Spivak's Exercise 3.40

The target additionally audits three CONCRETE results (not parametric
over abstract structure, and belonging to no numbered phase), because
they are the headline statements of the preorder-transformation
development:

- `proset_transform_iff` and `proset_transform_unique`
  (`Instance/Proset/Transform.v`) — existence and uniqueness of a
  natural transformation into a preorder (Mac Lane §I.4, exercise 4)
- `proset_out_not_unique` (`Instance/Proset/Transform.v`) — the
  refutation of the dual: two distinct transformations *out of* a
  preorder

The well-poweredness development (Mac Lane §V.8, #451) adds every
constant of its ten modules — 161, enumerated by `Print Module` with the
six `Program` obligations of `Instance/Grp/WellPowered.v`, the only ones
`strings` finds in their `.vo` files — each reported "Closed under the
global context" by its fully qualified name (re-run on 2026-09-23 in one
scratch file, 161 of 161, beside the instrument
`Print Assumptions functional_extensionality`, which prints its axiom).
Among them:

- `WellPowered`, `CoWellPowered`, `wellpowered_complete_has_intersections`
  and `cowellpowered_cocomplete_has_cointersections`
  (`Structure/WellPowered.v`) — well-poweredness at the pin and the §V.8
  intersection theorem with its dual
- `complete_wide_pullback` and `Complete_HasWidePullbacks`
  (`Structure/Pullback/Wide/Complete.v`) — wide pullbacks from
  completeness
- `FinSet_WellPowered`, `Subsets_has_intersections`,
  `Grp_WellPoweredAt_up`, `Sets_WellPoweredAt_up`,
  `Sets_WellPowered_untruncate` and `Sets_wellpowered_intersection` (the
  `Instance/` satellites).  The last two take `Untruncate` as a
  hypothesis in their statements, so their "Closed" is the second kind
  of the [Caveats](#caveats-what-closed-under-the-global-context-does-and-does-not-establish)
  above: `Untruncate` is a `Definition` (a Π-type), not an `Axiom`, and
  has no axiom-free in-tree inhabitant (doc/INHABITATION.md)
- `empty_SubobjectIndex` and `SubobjectIndex_not_exhaustive`
  (`Adjunction/SAFT.v`), `WellPowered_SubobjectIndex` and
  `SAFT_of_WellPowered` (`Adjunction/SAFT/WellPowered.v`), and
  `SubobjectCover_Id_Sets_absurd` (`Adjunction/SAFT/Sets.v`) — SAFT's
  subobject index is strictly weaker than well-poweredness, and its
  covering datum is refuted at the identity of `Sets`
- `AntichainTop_not_WellPowered` and `retract_paradox`
  (`Structure/WellPowered/Counterexample.v`) — a category that is not
  well-powered.  The file requires the stdlib module
  `Coq.Logic.Hurkens`, and that is not an axiom import: Hurkens'
  paradox is a THEOREM there, the stdlib file taking its premises as
  `Section` variables and declaring no `Axiom`, `Parameter` or
  `Conjecture` (a grep for those three keywords at the start of a line
  finds none in the 9.1 stdlib's copy or in 8.19's).  `retract_paradox`
  restates `TypeNeqSmallType.paradox` over a retract through the
  universe-polymorphic `Generic.paradox`, and every constant of the file
  reports closed.  Twenty-four files under `Theory/`, `Structure/`,
  `Construction/`, `Adjunction/`, `Functor/`, `Natural/`, `Monad/`,
  `Comonad/` and `Lib/` require a module of the stdlib's `Logic`
  directory directly (a module reached only transitively, as through
  `Program`, is not counted), counted over their own `Require` commands
  in every spelling those files use — `Require Import Coq.Logic.X` (six
  files), `From Coq Require Import X` (seventeen) and `From Coq Require
  Import Logic.X` (one) — with `X` checked against the file names of
  that directory in the 9.1 stdlib: twenty-two require `Eqdep_dec`,
  `Construction/Coproduct/Indexed.v` requires `EqdepFacts`, and this one
  alone requires `Hurkens`

The special initial-object theorem (Mac Lane §V.8 Theorem 1, Riehl
Lemma 4.7.11, #452) adds every constant of its four modules — 70,
enumerated by `Print Module` (29 in `Adjunction/SAFT/InitialObject.v`,
12 in `Adjunction/SAFT/InitialObject/Examples.v`, 7 in
`Instance/Sets/Cogenerator.v`, 22 in `Instance/Sets/SpecialInitial.v`;
none of the four uses `Program`, and `Print Module` lists no
obligation) — each reported "Closed under the global context" by its
fully qualified name (re-run on 2026-09-23 in one scratch file, 70 of
70, beside the instrument `Print Assumptions functional_extensionality`,
which prints its axiom). None of the four files declares an `Axiom`
or a `Parameter`, and every proof in them closes with `Qed` or
`Defined`. Among them:

- `special_initial_object`, `special_initial_object_least`,
  `special_initial_object_book`, `special_initial_object_wellpowered`,
  `special_initial_object_small` and `least_sub_arrows_agree`
  (`Adjunction/SAFT/InitialObject.v`) — the theorem in its hypothesis
  forms and its uniqueness half, stated over an arbitrary category;
  which forms a concrete category witnesses is recorded in the
  `special_initial_object` row of doc/INHABITATION.md
- `special_vs_freyd` and `freyd_of_cogenerator` — the comparison with
  Freyd's construction of `Theory/WeaklyInitial.v`, parametric and
  applied at no concrete category
- `Subsets_special_initial_empty`, `Subsets_special_initial_bot` and
  `Indiscrete_types_special_initial`
  (`Adjunction/SAFT/InitialObject/Examples.v`; `Subsets_special_initial`
  itself takes the cogenerator as an argument) and
  `setsop_special_initial` (`Instance/Sets/SpecialInitial.v`) — the
  theorem applied with every premise supplied in tree and no
  hypothesis, at the powerset lattice of a setoid, at an indiscrete
  category and at `Sets^op`; doc/INHABITATION.md records what each
  witnesses and the circularity caveat on the last
- `Sets_Cogenerator_large` and `Sets_terminal_not_cogenerates`
  (`Instance/Sets/Cogenerator.v`) — an unconditional, large cogenerator
  of `Sets`, and the refutation of a family of copies of the terminal
  object as one
- `Sets_Cogenerator_untruncate`, `Sets_Cogenerator_IEM`,
  `sets_special_initial_untruncate`, `sets_special_initial_wellpowered`,
  `sets_special_initial_book`, `sets_special_initial_IEM` and
  `sets_special_initial_IEM_at_Set` — the small cogenerators of `Sets`
  and the theorem at `Sets`. These take `Untruncate` or `IEM`
  (`Instance/Sets/Classifier/OneLevel.v`) as a hypothesis in their
  statements, so their "Closed" is the second kind of the
  [Caveats](#caveats-what-closed-under-the-global-context-does-and-does-not-establish)
  above: `Untruncate` and `IEM` are `Definition`s (Π-types), not
  `Axiom`s, and neither has an axiom-free in-tree inhabitant
  (doc/INHABITATION.md)

The special adjoint functor theorem as a characterization (Mac Lane
§V.8 Theorem 2, the Lemma in its proof and the Corollary; Awodey
Remark 9.35; Riehl Corollary 4.7.13; #453) adds every constant of its
four modules — 93, enumerated by `Print Module` (47 in
`Adjunction/SAFT/Characterization.v`, 22 in
`Adjunction/SAFT/Characterization/Cover.v`, 8 in
`Adjunction/SAFT/Characterization/Corollaries.v`, 16 in
`Adjunction/SAFT/Characterization/Examples.v`; none of the four uses
`Program`, and `Print Module` lists no obligation) — each reported
"Closed under the global context" by its fully qualified name (re-run
on 2026-09-23 in one scratch file, 93 of 93, beside the instrument
`Print Assumptions functional_extensionality`, which prints its
axiom). None of the four files declares an `Axiom` or a `Parameter`;
the 8 constants `Print Module` renders as `Parameter` are `Qed` proofs,
five in `Characterization.v` and three in `Cover.v`. The block is the
enumeration; among them:

- `comma_monic_of_underlying`, `underlying_monic_of_comma_monic` and
  `comma_monic_iff_underlying_monic` (`Characterization.v`) — Mac Lane's
  monos lemma for the comma category, over `HasPullbacks C` and nothing
  about the functor
- `SAFT_wellpowered` and `SAFT_wellpowered_iff` — Mac Lane's Corollary,
  a left adjoint from `Complete`, `PreservesImageLimit`, a
  `Cogenerator` and `WellPowered` with no covering datum, and its
  biconditional; `SAFT_left_obj` is its `eq_refl` readback
- `HasSubobjectWidePullbacks`, `Complete_HasSubobjectWidePullbacks`,
  `SAFT_thm2`, `right_adjoint_PreservesWidePullbacks` and `SAFT_iff` —
  Mac Lane's Theorem 2 and the necessity of its second clause, stated
  over an arbitrary category; which of these a concrete category
  witnesses is recorded in the `SAFT_wellpowered` and `SAFT_thm2` rows
  of doc/INHABITATION.md
- `SubobjectCoverAt`, `saft_cover_at` and `SAFT_cover_wp` (`Cover.v`) —
  the covering datum over a product depending on the object, proved,
  and the theorem through `GAFT`
- `continuous_Set_functor_representable` (with `_iff` and `_at`) and
  `saft_cocomplete` (`Corollaries.v`) — the representability and
  cocompleteness corollaries
- `subsets_inverse_image_saft`, `subsets_inverse_image_thm2`,
  `subsets_saft_cocomplete`, `indiscrete_saft` and
  `indiscrete_saft_cocomplete` (`Examples.v`) — the theorems applied
  with every premise supplied in tree and no hypothesis, at the
  powerset lattice of a setoid and at an indiscrete category, both
  thin; doc/INHABITATION.md records the circularity of their
  continuity premises
- `sets_id_saft`, `sets_id_saft_cover`, `sets_hom_saft`,
  `sets_id_repr_saft`, `sets_hom_repr_saft`, `sets_saft_cocomplete`,
  `sets_id_cover_separation` and the other constants of `Examples.v`
  whose names begin `sets_` — the theorems at `Sets`. These take
  `Untruncate` (`Instance/Sets/Classifier/OneLevel.v`) as a hypothesis
  in their statements, so their "Closed" is the second kind of the
  [Caveats](#caveats-what-closed-under-the-global-context-does-and-does-not-establish)
  above: `Untruncate` is a `Definition` (a Π-type), not an `Axiom`, and
  has no axiom-free in-tree inhabitant (doc/INHABITATION.md)

Watt's theorem with Mac Lane §V.8 Exercises 2 and 3 (#454) adds ONE
block of 469 names over its seven modules, counted over the block's
`Print Assumptions` lines: 38 in `Functor/Representable/Additive.v`,
159 in `Instance/Mod/HomTensor.v`, 100 in `Instance/Mod/Cogenerator.v`,
36 in `Instance/Mod/WellPowered.v`, 39 in `Instance/Mod/Colimit.v`, 27
in `Instance/Mod/Watts.v` and 70 in `Instance/Mod/Watts/Unconditional.v`,
113 of them `Program` obligations (the lines containing `_obligation_`:
3, 85, 16, 0, 0, 0 and 9). `make print-assumptions` passes, each
reported "Closed under the global context". Compared name by name with
a `Print Module` of the seven modules, the block carries every constant
listed there, the four eliminators `MSObj_rect`, `MSObj_ind`,
`MSObj_rec` and `MSObj_sind` of `Instance/Mod/Watts/Unconditional.v`'s
inductive `MSObj` included; record constructors, shown
by `Print Module` inside their records, are not gated. None of the seven
files declares an `Axiom` or a `Parameter`. `rocqchk -o -R . Category
Category.Instance.Mod.Watts`, whose closure contains the other six,
reports "Modules were successfully checked"; its context summary lists
three stdlib axioms the closure LOADS (`proof_irrelevance`,
`functional_extensionality_dep`, `eq_rect_eq`), none of which any of
the 469 gated names uses, every one being closed. Among the 469:

- `watts_theorem_unconditional` and `RModop_continuous_representable`
  (`Instance/Mod/Watts/Unconditional.v`) — Watt's theorem in the book's
  contravariant form, and every continuous `K : (RMod R)^op ⟶ Sets`
  representable, with NO hypothesis beyond the book's (and `Set < c`):
  no `Untruncate`, no cogenerator, no choice; witnessed, as the
  `watts_theorem_unconditional` row of doc/INHABITATION.md records
- `watt_ab_iso`, `HomAb`, `CoHomAb`, `HomAb_continuous` and
  `CoHomAb_continuous` (`Functor/Representable/Additive.v`), the
  Exercise 2(a) adjunctions `tensor_homZ_adjunction`,
  `homZ_tensor_adjunction` and `hom_tensor_adjunction`
  (`Instance/Mod/HomTensor.v`), `RMod_Cocomplete_via_GAFT`
  (`Instance/Mod/Colimit.v`), and `RMod_WellPoweredAt_up`,
  `RMod_CoWellPowered_up`, `RMod_Generator` and `RModop_Cogenerator`
  (`Instance/Mod/WellPowered.v`) — unconditional
- `watts_theorem`, `watts_theorem_adjoint`, `watts_theorem_Fz`,
  `watts_ex3`, `watts_ex3_QZ` and the other constants of
  `Instance/Mod/Watts.v` that take `U`, with `RMod_WellPowered_untruncate`
  and `RMod_CoWellPowered_untruncate` (`Instance/Mod/WellPowered.v`).
  These take `Untruncate` (`Instance/Sets/Classifier/OneLevel.v`) as a
  hypothesis in their statements, so their "Closed" is the second kind
  of the
  [Caveats](#caveats-what-closed-under-the-global-context-does-and-does-not-establish)
  above: `Untruncate` is a `Definition` (a Π-type), not an `Axiom`, and
  has no axiom-free in-tree inhabitant (doc/INHABITATION.md). The
  text form's CONCLUSION needs no such hypothesis:
  `watts_theorem_via_unconditional` derives `watts_theorem`'s statement
  from `watts_theorem_unconditional` with `U` carried and not consumed
- `QZ_injective_cogenerator` (with `_via_2a` and `_ML`) — Exercise 2(b),
  with the book's fact about ℚ/ℤ taken as the hypotheses
  `Injective Ab QZ` and `QZ_family_cogenerates` (for `_ML`, Mac Lane's
  ≠ form `ML_cogenerates`), closed in the same second sense
- `QZ_cogenerates_Ab_DNE`, `QZ_injective_WLEM`, `cogenerator_stable_DNE`
  (with `_Z`), `coext_QZ_cogenerates_DNE` and `coext_QZ_injective_WLEM`
  (`Instance/Mod/Cogenerator.v`) — METATHEOREMS, closed theorems ABOUT
  classical principles and not axioms: each has the shape "premise ⇒
  ∀ P, ¬¬P → P" or "premise ⇒ ∀ P, (¬P) + (¬¬P)", assumes neither
  principle, and shows that Exercise 2(b)'s premises cannot be proved
  without an axiom unless double-negation elimination (respectively the
  informative weak excluded middle) can, both principles being
  independent of the core (that file's header). They refute nothing

The Stone–Čech development (Mac Lane §V.6 and §V.8 Construction 1 and
Exercise 4; #455) adds ONE block of 74 names over its two
modules, `Instance/Top/StoneCech.v` and
`Instance/Top/StoneCech/Refutations.v`: every constant `Print Module`
lists for the two, each reported "Closed under the global context" by
its fully qualified name. Neither file uses `Program`, so there is no
obligation, and neither declares an `Axiom` or a `Parameter`. Neither
`Require`s the standard-library reals: StoneCech.v's seventeen
`Require` lines and Refutations.v's twenty name no `Reals` module
(measured by a grep of the `Require` lines), and the one occurrence of
the word in StoneCech.v is inside its header comment, naming an axiom
of `I_Top`. So the interval form of Exercise 4 and the SAFT route with
the interval cogenerator, which would inherit
`ClassicalDedekindReals.sig_forall_dec` and
`functional_extensionality_dep` from `Instance/Top/Interval.v`'s
`I_Top` (verify:
`Print Assumptions Category.Instance.Top.Interval.I_Top`), are not
built, nothing ungated was added in their place, and the nine
reals-importing development files of the stdlib-axioms section below
stay nine. Among the 74:

- `StoneCech_finite` with its `eq_refl` readbacks, `Discrete_Hausdorff`,
  `Discrete_Compact_of_FinEnum`, `FinEnum_of_Discrete_Compact`,
  `Discrete_nat_not_compact`, `CompHaus_Forget_PreservesImageLimit`,
  `taut_sols`, and Exercise 4's `unit_injective_of_separated`,
  `separated_of_unit_injective`, `unit_injective_of_dec`,
  `StoneCech_unit_injective_completely_regular` and
  `KSeparated_of_unit_injective_local` (`Instance/Top/StoneCech.v`) —
  unconditional, or over hypotheses that are data of the statement (a
  finite enumeration, a universal arrow, a separating space);
  doc/INHABITATION.md records which of them a concrete object
  exercises
- `GAFT_CompHaus_only_complete` (`Instance/Top/StoneCech.v`) and
  `SAFT_CompHaus_Incl` (`Instance/Top/StoneCech/Refutations.v`) —
  conditionals whose completeness hypothesis sits in their statements,
  so their "Closed" is the second kind of the
  [Caveats](#caveats-what-closed-under-the-global-context-does-and-does-not-establish)
  above; worse, that hypothesis is REFUTED under informative excluded
  middle (the next item): at `GAFT_CompHaus_only_complete`'s whole
  instance, and at `SAFT_CompHaus_Incl`'s only at the instances
  `Instance/Top/StoneCech/Refutations.v`'s COVERAGE records (the `Top`
  slot at the hom universe, the proof slot at the object universe, the
  Hausdorff proof's separating opens at the points' universe).
  `SAFT_CompHaus_Incl` is a conditional at more instances than that,
  where its premise stays classically false by a meta-argument, not by a
  theorem. So both are closed conditionals with a classically false
  premise, kept as the measured reduction
- `CompHaus_not_complete_IEM`, `CompHaus_not_complete_IEM_below`,
  `CompHaus_not_complete_IEM_above`, `Top_not_complete_IEM`,
  `StoneCech_adjunction_refuted_IEM`,
  `StoneCech_adjunction_refuted_IEM_above`, `GAFT_CompHaus_IEM_vacuous`,
  `GAFT_CompHaus_IEM_vacuous_above`, `SAFT_Incl_IEM_vacuous` and
  `SAFT_Incl_IEM_vacuous_below` (`Instance/Top/StoneCech/Refutations.v`)
  — METATHEOREMS, closed theorems ABOUT a classical principle and not
  axioms. `IEM` (`Instance/Sets/Classifier/OneLevel.v`) is a
  `Definition`, the Π-type `∀ P : Type, P + ¬P`, taken as a hypothesis
  in each statement, never assumed and never an `Axiom`; each theorem
  says that wherever `IEM` holds, in every classical model among them,
  the completeness or the adjunction it names is false (for `CompHaus`,
  at the instances that file's COVERAGE records). Their index forms
  (`CompHaus_not_complete`, `Top_not_complete`,
  `large_universal_arrow_refuted`, `SAFT_Incl_vacuous`) take an
  `ArrowIndex` in place of `IEM`, and `CompHaus_ArrowIndex_of_Top`
  builds one for `CompHaus` from one for `Top`
- `big_inj_injective` — from completeness alone, with neither `IEM`
  nor an index; that no set-theoretic model with a Grothendieck
  universe of points has such an injection is a meta-argument, not a
  theorem of the file
- `CompHaus_cogenerator_stable_DNE` and
  `CompHaus_point_separator_stable_DNE` — METATHEOREMS of the shape
  "premise ⇒ ∀ P : Prop, ¬¬P → P", assuming neither principle; they
  show that a cogenerating family of `CompHaus`, or a single space
  separating the points of every compact Hausdorff space, with
  ¬¬-stable equality of points cannot be built without an axiom unless
  double-negation elimination can. They refute nothing

The sliced-adjoint-inverse development (Mac Lane §V.9: Proposition 1
and its dual, the subspace and quotient constructions; Seven Sketches
Exercise 7.32; #457) adds ONE block of 343 names over its five
modules, `Structure/SlicedInverse.v` (73), its satellite
`Structure/SlicedInverse/Strict.v` (39), `Instance/Top/Prop.v` (51),
`Instance/Top/Subspace.v` (111) and `Instance/Top/Subspace/TypeValued.v`
(69): every constant `Print Module` lists for each, the 90 `Program`
obligations included (19, 11, 8, 26 and 26, which the `.glob` heads do
not list), with the three records' `Build_` constructors
(`Build_RightAdjointRightInverse`, `Build_PTop`, `Build_PMor`), each
reported "Closed under the global context" by its fully qualified name,
with no `Axioms:` line (the stdlib `functional_extensionality`, queried
in the same run as the instrument, prints its axiom). None of the five
declares an `Axiom` or a `Parameter` (a grep of the sources), and none
of the three records has an elimination scheme to gate (`Locate` of the
`_rect`, `_ind` and `_rec` names finds none). No module of their
closure is a standard-library reals module (`Print Libraries` of a
file requiring all five), so the nine reals-importing development files
of the stdlib-axioms section below stay nine; the open-subspace case,
`Instance/Top/Presheaf.v`'s `OpenSub`, is cited by
`Instance/Top/Subspace/TypeValued.v` and not imported, for that reason.
Among the 343:

- `equalizers_from_sliced_RARI`, `coequalizers_from_sliced_LARI`, the
  forms over whole adjoints and the pointwise cores
  (`Structure/SlicedInverse.v` and its satellite) — axiom-free
  conditionals over an abstract faithful functor with sliced adjoints,
  their premises in the statements, so their "Closed" is the second
  kind of the
  [Caveats](#caveats-what-closed-under-the-global-context-does-and-does-not-establish)
  above; both premises are witnessed in tree at `PForget` (the next
  item), and doc/INHABITATION.md records how
- `subspace_RARI`, `quotient_LARI`, `PTop_HasEqualizers` and
  `PTop_HasCoequalizers` (`Instance/Top/Subspace.v`) — unconditional
  over `Instance/Top/Prop.v`'s `PTopCat`, whose opens are `Prop`-valued.
  That encoding costs no axiom: the subspace's union axiom is witnessed
  by the union of ALL the witnessing opens, a `Prop`-valued family, so
  no choice principle is used, and no constant of the two files
  eliminates membership in an open into data. The four are exercised
  at variable spaces and at the named discrete spaces `PPoint` and
  `PBool` of `Instance/Top/Prop.v`, by `PBool_equalizer` and
  `PBool_coequalizer`, the equalizer and the coequalizer of two pairs
  of different maps, which are unconditional too
- `prop1_needs_faithfulness` and `prop1_dual_needs_faithfulness` —
  closed refutations of a STATEMENT (Proposition 1 and its dual with
  faithfulness deleted) at the concrete countermodel `Erase Parallel`,
  assuming no principle, unlike the metatheorems of the #455 paragraph
  above
- the 69 of `Instance/Top/Subspace/TypeValued.v` — the readings of the
  two constructions that are formable over `Instance/Top.v`'s
  Type-valued `Top`, unconditional; the walls that stop the rest are
  refusals pinned in `Test/ProbeSubspace457.v`, not constants, and so
  are not in the gate

The completeness and cocompleteness development (Mac Lane §V.9 Remarks 1
and 2 and Exercise 3, Awodey §2.6, Riehl §3.1 Example 3.1.10 and §3.6
Proposition 3.6.2 and Example 3.6.3; #458) adds ONE block of 325
names over its six modules, `Instance/Top/Complete.v`,
`Instance/Top/Complete/ConeComma.v`, `Instance/Top/Complete/Refutations.v`,
`Instance/Top/Cocomplete.v`, `Instance/Top/Cocomplete/Refutations.v` and
`Instance/Top/Cocomplete/TypeValued.v`: every constant `Print Module`
lists for each, the `Program` obligations included, each reported
"Closed under the global context" by its fully qualified name (an
earlier revision said 326, counting `pcc_Prop_obligation_1`, which no
longer exists since #1377 gave `pcc_Prop`'s `setoid_equiv` explicitly;
#1377 removed its gate line). None of
the six declares a record or an inductive, so there is no `Build_`
constructor and no elimination scheme to gate, and none declares an
`Axiom` or a `Parameter` (a grep of the sources). Their standard-library
`Require`s are `Coq.Arith.PeanoNat` (for the convergent sequence of the
box non-example) and `Coq.Logic.Eqdep_dec` (`UIP_dec` and
`inj_pair2_eq_dec`, proved from decidable equality), and a file
requiring all six loads 182 `Category` modules, the six included, none
of them a standard-library reals module (`Print Libraries`), so the nine
reals-importing development files of the stdlib-axioms section below
stay nine. Among the 325:

- `PTop_Complete`, `PTop_Cocomplete`, the recipe lemmas
  `pinit_cone_limiting` and `pfinal_cocone_colimiting`, the book's
  routes `PTop_Complete_via_products` and
  `PTop_Cocomplete_via_coproducts`, the products, coproducts and binary
  products (`PTop_HasIndexedProducts`, `PTop_HasIndexedCoproducts`,
  `PTop_Cartesian`) and the adjunctions `PDisc_PForget` and
  `PForget_PIndisc` with `PForget_Continuous` and
  `PForget_Cocontinuous` — unconditional over `Instance/Top/Prop.v`'s
  `PTopCat`. No choice principle is used: the initial topology of a
  family quantifies over topologies impredicatively in `Prop`, and the
  final topology is a conjunction of openness conditions; the box
  topology's `pbox_proj_cont` takes decidable equality of the index as
  a hypothesis in its statement, discharged at `nat` by `Nat.eq_dec` in
  `box_not_indexed_product`
- `limit_from_cone_right_adjoint` and `terminal_of_right_adjoint`
  (`Instance/Top/Complete/ConeComma.v`) — conditionals over an abstract
  right adjoint, so their "Closed" is the second kind of the
  [Caveats](#caveats-what-closed-under-the-global-context-does-and-does-not-establish)
  above; the premise is witnessed at `PForget` by `pcone_adjunction`,
  and doc/INHABITATION.md records how
- `ex3a_left_adjoint_literal_refuted`, `box_not_indexed_product`,
  `cone_adjoints_differ_at_empty_shape`, `PTop_no_ArrowIndex_below` and
  `PTop_no_ArrowIndex_at_points` — closed refutations of a STATEMENT at
  a concrete countermodel (the printed Exercise 3(a) at the empty
  diagram into `Roof`; the box topology as a product; an arrow index of
  `PTopCat` at or below its points), assuming no principle
- `PTop_not_complete_IEM`, `PTop_not_complete_ObjDecEq`,
  `PTop_not_cocomplete_IEM`, `PTop_not_cocomplete_ObjDecEq`,
  `PTop_iprod_refuted_IEM`, `Sets_not_cocomplete_IEM`,
  `Top_not_complete_below_IEM`, `Top_not_complete_below_ObjDecEq`,
  `Top_not_cocomplete_IEM`, `Top_not_cocomplete_ObjDecEq`,
  `Top_iprod_refuted_below_IEM`, `CompHaus_not_complete_below_IEM` and
  the `_canonical` and `_Cantor_` forms beside them — METATHEOREMS,
  closed theorems ABOUT a classical principle and not axioms, as in the
  #455 paragraph above: `IEM` (`Instance/Sets/Classifier/OneLevel.v`)
  and `ObjDecEq` (`Construction/Quotient.v`) are hypotheses in each
  statement, never assumed, and each theorem says that wherever the
  hypothesis holds the completeness, cocompleteness or products it names
  are false above the points (for `CompHaus`, at the instances
  `Instance/Top/StoneCech/Refutations.v`'s COVERAGE records). Their
  `_Freyd` forms take an `ArrowIndex`
  in place of the hypothesis; `top_rebuild`, which rebuilds a continuous
  map between hom universes, and the two transports
  `PTop_ArrowIndex_transport` and `Top_ArrowIndex_transport`, which move
  an arrow index between universe levels, are closed data
- the constants of `Instance/Top/Cocomplete/TypeValued.v` — the
  coproducts indexed at or below the points and the coequalizers of
  `Instance/Top.v`'s Type-valued `Top`, unconditional; the three walls
  that stop the rest are refusals pinned in `Test/ProbeTopComplete458.v`,
  not constants, and so are not in the gate

The collapse and pairs development (Mac Lane §V.9 Constructions 5 and
6, book pp. 134–135; #459) adds ONE block of 154 names over its
two modules, `Instance/Top/Quotient.v` and
`Instance/Top/Quotient/Pairs.v`: every constant `Print Module` lists
for each, the `Program` obligations included, with the inductive
`wcoeq_rel`, its constructors and generated schemes, and the records
`PairTop` and `PairMap` with their `Build_` constructors and
projections, each reported "Closed under the global context" by its
fully qualified name. Neither declares an `Axiom` or a `Parameter` (a
grep of the sources). A file requiring `Instance/Top/Quotient.v` loads
54 `Category` modules, the file included, none of them a
standard-library reals module (`Print Libraries`).
`Instance/Top/Quotient/Pairs.v` requires `Instance/Top/Homotopy.v` for
the pointed spaces `Top_pointed`, so a file requiring both loads 61
`Category` modules and 25 standard-library reals modules, reached
through `Instance/Top/Interval.v` and `Instance/Top/Homotopy.v` as
`Instance/Top/Wedge.v` already reaches them. The reals enter no
assumption set: `Print Assumptions` reports every one of the
154 closed in a run where `Category.Instance.Top.Homotopy.Toph`,
queried as the instrument, prints its two reals axioms
(`sig_forall_dec` and `functional_extensionality_dep`), just as the
`Top_pointed` spine is closed in the `Instance/Top/Homotopy.v` table
of the stdlib-axioms section below. Neither module requires a reals
module itself, so the nine reals-importing development files of that
section stay nine (re-measured by `grep -l 'Coq.Reals'` over the `.v`
files outside `Test/`, the set that section's `rg` command names).
Among the 154:

- `collapse_coequalizer`, `collapse_family_coequalizer`,
  `collapse_colimit`, `collapse_empty_iso`, `collapse_iso_generic` and
  `Top_HasWideCoequalizers_small`, the tree's first inhabitant of
  `Structure/Coequalizer/Wide.v`'s `HasWideCoequalizers`
  (`Instance/Top/Quotient.v`) — unconditional over `Instance/Top.v`'s
  Type-valued `Top`, at the points' universe. No choice principle is
  used: the collapse identifies points through the saturated image of
  the family, and the wide quotient is an inductive relation eliminated
  into the Type-valued equality of the target's points
- `Top_pairs`, `PointPair`, `PairQuotient`, `pairs_quotient_iso` and
  `pairs_quotient_adjunction`, with `pquot_pushout`, the coequalizer
  of the point-inclusions read as a universal arrow, in colimit form,
  `pquot_wide_coequalizer_colimit` (every pair, no point of the subset
  assumed) and `collapse_colimit_point`,
  `pquot_coequalizer`, `pquot_collapse_iso`, its pointed form
  `pquot_collapse_iso_pointed` (over `collapse_pointed`) and
  `pquot_empty_sum_iso` (`Instance/Top/Quotient/Pairs.v`) —
  unconditional over `Top` and `Top_pointed`; the quotient
  (X ⊔ {∗})/(A ∼ ∗) is formed on `option X`
  with no decision whether the subset is empty, which is not decidable
  here, and `pquot_coequalizer` takes its point of the subset as a
  hypothesis in its statement
- `no_pointed_coequalizer_at_empty`,
  `no_pointed_elementary_coequalizers` and
  `empty_colimit_not_elementary`, with `pquot_empty_not_coequalizer`,
  `pquot_coequalizer_needs_point` and `Instance/Top/Quotient.v`'s
  `empty_wide_coequalizer_pointless` — closed refutations of a STATEMENT
  about the tree's elementary record `IsWideCoequalizer` (a point of an
  elementary wide coequalizer of the empty family at the empty space,
  and with it a pointed reading of that record, book p. 64's display
  (6) extended to a set of maps; at an empty family, a case the book
  does not treat, that reading parts from the universal-arrow reading
  of pp. 64–65, the colimit, under which Constructions 5 and 6 agree
  and which nothing here refutes) at the
  concrete countermodel `Empty_Top`, assuming no principle, like #457's
  `prop1_needs_faithfulness` and #458's
  `ex3a_left_adjoint_literal_refuted` above
- the walls that stop `HasWideCoequalizers` at `Top` above the points
  and the Prop-valued reading of a subset are refusals pinned in
  `Test/ProbeCollapse459.v`, not constants, and so are not in the gate

The Hausdorff-space development (Mac Lane §V.9 Proposition 2 and
Exercises 4 and 5, book pp. 135–136, with Riehl's Exercise 4.7.ii;
#461) adds ONE block of 268 names over its three modules,
`Instance/Top/Separation.v`, `Instance/Top/Hausdorff.v` and
`Instance/Top/Hausdorff/TypeValued.v`: every constant `Print Module`
lists for each, with the records' `Build_` constructors (`SepLaws`,
`TopPresentation`, `TSepLaws`) and the inductive `comb_pt` with its
constructors and generated schemes, each reported "Closed under the
global context" by its fully qualified name. None declares an `Axiom`
or a `Parameter` (a grep of the sources), none has a `Program`
obligation, and every `Require` of the three names a `Category`
module, so none requires a standard-library module of its own. A file
requiring all three loads 191 `Category` modules, the three
included, none of them a standard-library reals module
(`Print Libraries`), so the nine reals-importing development files of
the stdlib-axioms section below stay nine. Among the 268:

- `Haus_Complete`, `Haus_reflective`, `Haus_reflectors_iso`,
  `Haus_Cocomplete`, `Haus_Forget_left_adjoint`,
  `separation_axiom_reflections`, `PT2_Reflective` and the other
  reflections, direct and by `GAFT` — unconditional over
  `Instance/Top/Prop.v`'s `PTopCat`. No choice principle is used: the
  largest separated quotient identifies two points by the intersection
  of all separating relations, a proposition by impredicativity, and
  the solution sets are indexed by presentations of quotients, a
  relation and a family of predicates on the points
- `Haus_inclusion_no_right_adjoint`, `Haus_forget_no_right_adjoint`,
  `GlueQ_not_PHaus`, `GlueQ_not_PIsHausdorff` and the named
  non-examples of each separation axiom (`PTwoIndisc_not_PT0`,
  `PSierpinski_not_PT1`, `PCofinite_not_PHaus`, `PComb_not_PReg`) —
  closed refutations of a STATEMENT at a concrete countermodel (the
  coequalizer `GlueQ` in `PTopCat` of two Hausdorff spaces; the named
  spaces), assuming no principle, like #459's refutations above
- `PIsHausdorff_PHaus` and `PHaus_PIsHausdorff` — conditionals over a
  classical principle stated as a hypothesis (stability of the points'
  equality under double negation; excluded middle for propositions),
  never assumed; doc/INHABITATION.md records that neither is applied
- `PHaus_coproduct` — a conditional over uniqueness of identity proofs
  at the loops of the coproduct's index, `∀ k (e : k = k), e = eq_refl`,
  a hypothesis in its statement and never assumed; `PHaus_coproduct_dec`
  discharges it at every index with decidable equality by Hedberg's
  theorem (`sep_dec_uip`, proved from the prelude), so that corollary
  asks only a decision procedure for the index's equality, which `bool`
  has
- `TopHaus_not_complete_below_IEM` and `GAFT_TopHaus_vacuous`
  (`Instance/Top/Hausdorff/TypeValued.v`) — METATHEOREMS, closed
  theorems ABOUT `IEM` (`Instance/Sets/Classifier/OneLevel.v`), a
  hypothesis in each statement, as in the #455 and #458 paragraphs
  above, the second at every universe instance of `GAFT_TopHaus` (up
  to three added stdlib caps on its hom universe);
  `GAFT_TopHaus`, `GAFT` stated at the inclusion of
  `HausdorffSpaces` into the Type-valued `Top`, is a conditional over
  abstract hypotheses, so its "Closed" is the second kind of the
  [Caveats](#caveats-what-closed-under-the-global-context-does-and-does-not-establish)
  above
- the walls that stop the route by `GAFT` at points in `Set`, and the
  readbacks refused at `eq_refl`, are refusals pinned in
  `Test/ProbeHausdorff461.v`, not constants, and so are not in the gate

The six-file universal-arrow development (#312) was recounted separately
on 2026-11-04 at `36a3ead23ce0bf0aa13a8c1ccd180123559d10f3`
(#1385). `Print Module Category.<module>` followed by
`Print Assumptions Category.<module>.<name>` for every declaration gives:

| Module | Named definitions/lemmas | Program obligations | Total closed |
|---|---:|---:|---:|
| `Instance/Grp/Abelianize.v` | 65 | 27 | 92 |
| `Instance/Sets/Pointed/Free.v` | 60 | 6 | 66 |
| `Instance/Top/Discrete.v` | 9 | 0 | 9 |
| `Instance/CMon/Grothendieck.v` | 71 | 20 | 91 |
| `Instance/Grp/Completion.v` | 71 | 5 | 76 |
| `Instance/Mod/Extension.v` | 53 | 44 | 97 |
| **Total** | **329** | **102** | **431** |

All 431 report "Closed under the global context" on ordinary Rocq 9.1.1
and the saved rocq-prover/rocq#22575-patched 9.1.1 stand-in, not genuine
Rocq master. The census counts each module-owned declaration once, including
opaque proofs printed as `Parameter`; that spelling alone is not an axiom.
These six module summaries contain only `Definition` and `Parameter` heads,
with no local inductive or record declarations requiring additional
constructors, eliminators or projections. Source/glob names alone are not
the census. CORRECTION: the earlier INDEX total 429 used 90 for Abelianize.v
where 92 already held before the S3 repair, and transposed Completion.v's
and Extension.v's totals. The former 327 glob-only figure omitted obligations.
The queries used explicitly imported products from accepted builds bound to
the same source hashes and tool runtimes; they are not fresh library builds.
This resolves the INDEX bullet's pending six-file accounting, does not
expand the `print-assumptions` gate, and certifies no other module.

The reflective-subcategory development (Mac Lane §IV.3's examples, book
p. 92, with Seven Sketches' Example 3.74, Riehl's Example 4.6.13 (ii)
and (iv) and her Exercise 5.3.ii; #370) adds 236 names over eight
of its nine new modules, `Construction/Reflective/Coreflective.v`,
`Construction/Reflective/Monadic.v`,
`Construction/Reflective/Universal.v`,
`Instance/Grp/Abelianize/Reflective.v`, `Instance/Ab/Torsion.v`,
`Instance/Rng/Commutativize.v`, `Instance/Rng/Commutativize/UT2.v` and
`Instance/Mod/RingEpi.v`: every constant `Print Module` lists for each,
with the `Program` obligations and the inductive `InCommIdeal` with its
six constructors and generated eliminators (none of the eight declares a
record), each reported "Closed under the global context" by its fully
qualified name.
The ninth module, `Instance/Met/Uniform.v`, is not in the gate: all
55 of its constants carry the standard library's reals axioms,
priced by group in the metric-space section below, the 28/3/24 split
measured per constant. None of the nine
declares an `Axiom` or a `Parameter` (a grep of the sources). Among the
236:

- `Ab_Reflective_in_Grp` (the issue's pinned name),
  `Torsion_Coreflective`, `CRng_Reflective_in_Rng`,
  `QMod_Reflective_in_ZMod` and `Restrict_Full_iff_Epic` —
  unconditional. No choice principle is used: a torsion element carries
  its exponent as data (#371's `torsion_mem`), and the commutator ideal
  `InCommIdeal` is an inductive generation eliminated only into the
  target ring's own equality
- `TMod_Reflective_in_RMod`, `TMod_adj` and `TMod_equiv_UnitFixed` —
  conditionals over `Epic φ` and `CentralImage φ`, hypotheses in the
  statement and never assumed (the second is `Instance/Mod/Extension.v`'s
  hypothesis on its extension of scalars), both discharged at ℤ → ℚ by
  `ZtoQ_epic` and `Q_central`; `localization_epic` is a conditional over
  `IsLocalization`, met at ℤ → ℚ by `ZtoQ_IsLocalization` for target
  rings at carrier level `Set`
- `Coreflective_of_adjunction`, `Reflective_EM_Equivalence`,
  `Reflective_Monadic`, `Reflective_of_UniversalArrows` and
  `Coreflective_of_CouniversalArrows` — general constructions quantified
  over an abstract category and record, "Closed" in the second sense
  of the Caveats section above; doc/INHABITATION.md records their
  concrete inhabitants
- `S3_not_IsAbelian`, `abgrp_unit_S3_not_iso`,
  `S3_reflection_nontrivial`, `torsion_counit_MixedAb_not_iso`,
  `crng_unit_UT2_not_iso`, `Commutativize_UT2_nonzero` and
  `ZMod_not_UnitFixed` — closed non-vacuity theorems at named objects,
  assuming no principle
- the strictness walls (the unit as a record against the named map, the
  op-typed and covariant subcategories not convertible, `Ab_to_Grp` not
  a `Sub` inclusion) are refusals pinned in
  `Test/ProbeReflective370.v`, not constants, and so are not in the gate
  (CORRECTION (#1347): of those walls, the setoid-morphism components
  of three units and the `MetU` unit as a whole record, the probe's N8,
  N10, N12 and N13, now hold at `eq_refl` and are controls, since
  Instance/Sets.v gives its identity's and composite's properness fields
  as terms; the other walls stand)

The p-adic solenoid development (Mac Lane §V.1 Construction 3, book
p. 111, with the second half of Riehl's Example 3.6.3; #410) adds ONE
block of 336 names over its three modules,
`Instance/Top/Circle.v`, `Instance/Top/Solenoid.v` and
`Instance/Top/Solenoid/Presentations.v`: every constant `Print Module`
lists for each, the `Program` obligations included, each reported
"Closed under the global context" by its fully qualified name. None
declares an `Axiom` or a `Parameter` (a grep of the sources). They are
the first development files whose `Require` lines name a
standard-library reals module to enter the gate: each requires three
modules of the standard library's CONSTRUCTIVE Cauchy reals,
ConstructiveCauchyReals, ConstructiveCauchyRealsMult and
ConstructiveCauchyAbs under Reals/Cauchy, and no module of its
classical `R`. The
constructive reals carry no axiom: `Print Assumptions` reports each of
the 248 constants `Print Module` lists for those three modules (110, 79
and 59), and the record constructor `mkCReal`, "Closed under the global
context", in a run where the classical `Rdefinitions.Rlt`, queried as
the instrument, prints `sig_forall_dec`, and `Raxioms.completeness`
prints `sig_forall_dec`, `sig_not_dec` and `functional_extensionality_dep`.
A file requiring all three
loads 156 `Category` modules, the three included, and six
standard-library reals modules, all under Reals/Cauchy, none of the
classical `R` (`Print Libraries`); so the ten development files of the
stdlib-axioms section below that import the classical `R` stay ten,
and three import the constructive reals only (that section's
CORRECTION (#410); CORRECTION (#462): four, with
`Instance/Top/Components/Paths.v`, the #462 paragraph below; for the subsequent
#685 examples see the stdlib-axioms section). Among the 336:

- `solenoid_limit` (the issue's pinned name: the limit in the
  Type-valued `Top`), `PTop_solenoid_limit` (the same limit over
  `PTopCat`), `solenoid_universal`, `solenoid_coarsest`,
  `solenoid_forget_preserves` and their `PTop_` counterparts, with the
  circle `Circle`, `PCircle` and its p-fold maps `wrap` and `pwrap` —
  unconditional at every positive `p`. No choice principle is used:
  the circle's equality keeps its integer as data, and its `Prop`
  mirror recomputes the integer by rounding a rational approximation
  of the real (`cround`, `circ_eq_of_peq`)
- `towers_agree`, `GroupSolenoid`, `solenoid_points_iso`, the
  covering in `PTopCat` (`pwrap_evenly_covered`, `pwrap_sheet_iso`) and
  in the Type-valued `Top` (`wrap_evenly_covered`, `wrap_sheet_iso`,
  over the ball subspaces `CSub` with their universal property
  `csub_universal`) — Riehl's box, unconditional; `Zp_fibre_iso`, the
  fibre over the base point isomorphic to the p-adic integers in `Ab`,
  is a conditional over `1 < p`, a hypothesis in its statement
  (Instance/Rng/Zp.v's own) and never assumed
- `solenoid_two_points`, `unit_string_not_zero` (under `1 < p`) and
  `circle_half_not_zero` — closed non-vacuity theorems at named points,
  assuming no principle
- the walls that stop the generic initial topology and the generic
  subspace over the Type-valued `Top`, and the readbacks refused at
  `eq_refl`, are refusals pinned in `Test/ProbeSolenoid410.v`, not
  constants, and so are not in the gate

The connected-components development (Mac Lane §V.9 Exercise 1, book
p. 135, with Riehl's Example 3.3.2; #462) adds ONE block of
256 names over its three modules,
`Adjunction/Continuity/Equalizer.v`, `Instance/Top/Components.v` and
`Instance/Top/Components/Paths.v`: every constant `Print Module` lists
for each, the `Program` obligations and the inductive `zig_pt` with its
constructors and generated schemes included, each reported "Closed
under the global context" by its fully qualified name. None declares
an `Axiom` or a `Parameter` (a grep of the sources). CORRECTION
(#1349): four of the 256, the squash setoid's `squash_rel`,
`squash_sym`, `squash_trans` and `SquashSetoid`, are
`Instance/Sets/Propositional/Full.v`'s now, and the block names them by
those paths.
`Instance/Top/Components/Paths.v` is the fourth development file whose
`Require` lines name the standard library's CONSTRUCTIVE Cauchy reals
and no module of its classical `R`: ConstructiveCauchyReals,
ConstructiveCauchyRealsMult and ConstructiveCauchyAbs, which the #410
paragraph above measured, and ConstructiveRcomplete, whose
`Rcauchy_complete` is the limit of the bisection that proves the
interval [0,1] connected for maps into the two-point space. The
interval adds no axiom: `Print Assumptions` reports each of the 40
constants `Print Module` lists for ConstructiveRcomplete, each of the
139 of the abstract interface Reals/Abstract/ConstructiveReals it
requires, and that interface's record constructor
`Build_ConstructiveReals`, "Closed under the global context", in a run
where the classical `Rdefinitions.Rlt`, queried as the instrument,
prints `sig_forall_dec`; and the interval `PInterval`,
`interval_bool_endpoints` and `interval_bool_constant` are in the block.
A file requiring all three loads 130 `Category` modules, the three
included (CORRECTION (#1349): 131, Full.v now among them), and eight
standard-library reals modules, seven under
Reals/Cauchy and the eighth Reals/Abstract/ConstructiveReals, none of
the classical `R` (`Print Libraries`); so the ten development files of the
stdlib-axioms section below that import the classical `R` stay ten,
and four import the constructive reals only (that section's
CORRECTION (#462); six with #685, as recorded below). Among the 256:

- `components_functor`, `components_left_adjoint_discrete` and
  `components_no_left_adjoint` (the issue's three names), with
  `discrete_left_adjoint_no_left_adjoint`,
  `discrete_no_left_adjoint_on_PTop`, `PDisc_no_left_adjoint` and the
  generic `right_adjoint_PreservesEqualizers` and
  `not_PreservesEqualizers_no_left_adjoint` — unconditional over
  `Instance/Top/Prop.v`'s `PTopCat`; the refutations assume no
  principle and quantify over every candidate adjoint
- `components_on_all_Sets_unsquashes`,
  `components_on_all_Sets_Untruncate`, `unsquash_choice` and
  `unsquash_Untruncate` — closed theorems whose CONCLUSIONS are choice
  principles (`inhabited (∀ Q, inhabited Q → Q)`,
  `inhabited Untruncate@{o}`, functional choice) drawn from a
  hypothesis in their statements (an adjunction, or the principle
  itself); none assumes one, and together they are the measurement
  that Mac Lane's Set cannot be read as the whole of `Sets` without one
  (CORRECTION (#1349): `unsquash_Untruncate` is now a transparent
  definition derived from `Instance/Sets/Propositional/Full.v`'s
  `untr_of_choice`, and still closed)
- `components_left_adjoint_discrete_Sets`, with `comp_respect_U` and
  `Untruncate_unsquash` — conditionals over `Untruncate@{o}`
  (Instance/Sets/Classifier/OneLevel.v's), a hypothesis in their
  statements and never assumed, like `Sets_Classifier`
  (CORRECTION (#1349): `Untruncate_unsquash` is now a transparent
  definition derived from Full.v's `choice_of_untr`, and still closed)
- `PPi0`, `PPi0_fmap`, the readback isomorphisms `PPi0_coeq_iso` and
  `PPi0_points_iso`, `interval_bool_constant`, `PPi0_PInterval_iso`,
  `Pi0_PBool_two` and `PPi0_PBool_iso` — Riehl's box, unconditional
- the walls over the Type-valued `Top` (a functor into `Sets@{o so}`,
  the Type-valued component relations), the elimination that forces
  the propositional setoids, and the readbacks refused at `eq_refl`,
  are refusals pinned in `Test/ProbeComponents462.v`, not constants,
  and so are not in the gate (CORRECTION (#1347): two of those
  readbacks, the probe's N10 and N11, now hold at `eq_refl` and are
  controls, since Instance/Sets.v gives its identity's and composite's
  properness fields as terms)

The monads-on-a-preorder development (Mac Lane §VI.1 display (3) and
§VI.2's example "Closure", book pp. 139 and 141, with Awodey §10.2,
Seven Sketches §1.4.4 and Riehl's Examples 5.1.7 and 5.2.6 (iv);
#463) adds ONE block of 201 names over its seven modules,
`Structure/Thin/Monad.v`, `Construction/Reflective/Idempotent/Induced.v`,
`Instance/Proset/Monad.v`, `Instance/Proset/Monad/Awodey.v`,
`Instance/Proset/Monad/Interior.v`, `Instance/Props/Modal.v` and
`Instance/Top/Interior.v`: every constant `Print Module` lists for
each, the record `ClosureOperator` with its constructor
`Build_ClosureOperator` and its projections included, each reported
"Closed under the global context" by its fully qualified name. None
declares an `Axiom` or a `Parameter`, and none declares a `Program`
definition, so there are no obligations to enumerate (a grep of the
sources). None requires a standard-library reals module, directly or
through another `Category` module (a traversal of the `Require` lines
from the seven files, 151 `Category` files in all, the seven among
them; `Print Libraries` after a `Require` of the seven alone lists the
same 151 `Category` modules), so the stdlib-axioms section below is
unchanged. An earlier revision of this sentence gave 150; both methods
measure 151. Among the 201:

- `ClosureOperator`, the correspondence `monad_closure_iff` and the
  algebra lemma `talgebra_iff_closed` (the three names the issue asks
  `Print Assumptions` of), with `thin_IdempotentMonad`,
  `idem_Monad_agrees`, `closed_adj`, `comonad_interior_iff`,
  `wcoalgebra_iff_open`, `modal_monad`, `curry_modal_iso` and
  `pint_coalgebra_iff_open` — unconditional; the thin-category layer
  takes `Thin C` and the order-level constants a stdlib `PreOrder`,
  both hypotheses of structure, not logical principles
- `closure_idem_eq`, `closed_eq`, `closed_tik_eq`, `int_idem_eq` and
  `open_eq` — conditionals over `Antisymmetric A eq eq_equiv R`, a
  property of the order in their statements (inhabited at (ℕ, ≤) by
  `Test/Poset.v`'s `poset_nat_antisym`; doc/INHABITATION.md)
- `pcl_closed_of_talgebra`, `closed_of_coopen_lem` and
  `pclosure_ncl_lem` — conditionals over `lem : ∀ P, P ∨ ¬P`, excluded
  middle as a HYPOTHESIS in their statements and never assumed, which
  is why `Print Assumptions` reports them closed; `pcl_true_false_dne`
  and `pcl_converse_nndne` are closed theorems whose conclusions are
  classical principles ((∀ q, ¬¬q → q) and ¬¬(∀ q, ¬¬q → q)
  respectively; an earlier revision gave the second for both) drawn
  from a hypothesis in their statements, the measurement that some
  classical principle is needed on Riehl's footnote-5 reading of the
  closure; the unconditional reading, `ncl_talgebra_iff_coopen`,
  assumes none
- `modal_idem_ext` and `curry_modal_fobj_ext` — conditionals over
  propositional extensionality, a hypothesis in their statements and
  never assumed; `modal_idem` and `curry_modal_iso` are their
  unconditional forms
- the refusals — at `eq_refl` (the monad → closure → monad functor
  equation, the induced unit and multiplication of the idempotent
  reflection, the isomorphism-field record, `(Proset P)^op = Proset
  (flip_PreOrder P)`, the curry and modal object maps,
  `Props = Proset impl_PreOrder` and the rest the doc/INDEX.md bullet
  lists), on universes (the bare thin route) and on typing (the
  endofunctor transfer) — are pinned in `Test/ProbeClosure463.v`, not
  constants, and so are not in the gate

The group-action development (Mac Lane §VI.2's example "Group
actions", book p. 141, with Riehl's Exercise 5.5.iv and, for the tie,
Mac Lane's §VI.2 Exercise 3(b); #464) adds ONE block of 104
names over its two modules, `Instance/Fun/Action/Monad.v` and
`Instance/Fun/Action/Monad/BG.v`: every constant `Print Module` lists
for each, each reported "Closed under the global context" by its fully
qualified name. None declares an `Axiom` or a `Parameter`, and none
declares a `Program` definition, a record or an inductive, so there are
no obligations, constructors or schemes to enumerate (a grep of the
sources). None requires a standard-library reals module, directly or
through another `Category` module (a traversal of the `Require` lines
from the two files, 112 `Category` files in all, the two among
them; `Print Libraries` after a `Require` of the two alone lists the
same 112 `Category` modules and no module under `Reals`), so
the stdlib-axioms section below is unchanged. Among the 104:

- `ActMonad` and `EM_MSet_iso` (the monad and the G-Set ≅ EM
  comparison the issue asks `Print Assumptions` of, the comparison's
  `to` leg being `EM_Comparison` at `eq_refl`), with
  `MSet_Forget_Monadic_direct`, `MSet_Forget_creates`,
  `MSet_beck_equivalence`, `MSet_Forget_Monadic`, `beck_vs_direct`,
  `Fun_EM_iso`, `U_BG_creates`, `BG_beck_equivalence`, `U_BG_Monadic`,
  `BG_EM_iso`, `BG_Act_EM` and `tie` — unconditional over a
  `MonObject`, a hypothesis of structure, not a logical principle;
  `MSet_beck_equivalence` and `BG_beck_equivalence` are the first two
  applications of `beck_monadicity`, gated above since before #464
- `GAct_Monad`, `GSet_Forget_Monadic`, `GSet_BG_Monadic` and their
  `_Grp` twins — unconditional over a group; the `_GroupObject` twins
  take `PropEquiv` of the carrier, a property of the setoid in their
  statements and never assumed
- the two `Qed` lemmas `split_absorb` and `created_absorb` are in the
  block like every other constant
- the refusals — by conversion at `eq_refl` (the round trips through
  the algebras on whole objects and on law fields, the composites as
  identity functors, the structure map as a function, Beck's
  quasi-inverse as the direct one, the two `Monadic` witnesses as one
  term, the hand-built functor, the unit (u, x) of the literal
  adjunction's monad, its functor as `ActF`, the two multiplications as
  one setoid morphism, evaluation as a composite, the tie on a whole
  object and on the properness proof of its structure map, and an
  instrument; one of them the opacity of Corelib's
  `subrelation_id_proper`) and on universes (the
  functor category at hom level so) — are pinned in
  `Test/ProbeGroupAction464.v`, not constants, and so are not in the
  gate (CORRECTION (#1347): that one, the probe's N3, now holds at
  `eq_refl` and is a control, since Instance/Sets.v gives its
  identity's and composite's properness fields as terms)

The R ⊗ (−) development (Mac Lane §VI.2's example "Modules", book
p. 142, with Riehl's (2nd ed.) Examples 5.2.6(ii) and 5.5.7(i) and her
Corollary 5.6.10; #465) adds ONE block of 94 names over its
three modules, `Instance/Mod/TensorMonad.v`,
`Instance/Mod/TensorMonad/Cocontinuous.v` and
`Instance/Mod/Colimit/Creation.v`: every constant `Print Module` lists
for each, each reported "Closed under the global context" by its fully
qualified name. None declares an `Axiom` or a `Parameter`, and none
declares a `Program` definition, a record or an inductive, so there are
no obligations, constructors or schemes to enumerate (a grep of the
sources). None requires a standard-library reals module, directly or
through another `Category` module (`Print Libraries` after a `Require`
of the three alone lists 95 `Category` modules, the three among them,
and no module under `Reals`), so the stdlib-axioms section below is
unchanged. Among the 94:

- `TensorMonad` and `EM_RMod_iso` (the monad and the R-Mod ≅ EM
  comparison the issue asks `Print Assumptions` of, the comparison's
  `to` leg being `EM_Comparison` at `eq_refl`), with
  `RMod_comparison_equivalence`, `RMod_Forget_Ab_Monadic`,
  `RMod_Forget_Ab_creates_split`, `RMod_beck_equivalence`,
  `RMod_Forget_Ab_Monadic_beck`, `RMod_Forget_Ab_reflects` and
  `rmod_beck_vs_direct` — unconditional over a `RingObject`, a
  hypothesis of structure, not a logical principle;
  `RMod_beck_equivalence` is the third application of
  `beck_monadicity`, gated above since before #464
- `RMod_Forget_Ab_StrictlyCreatesColimit`,
  `RMod_Forget_Ab_CreatesColimit` and `RMod_Forget_Ab_creates_colimits`
  (Riehl's Corollary 5.6.10, and the tree's first inhabitants of the
  three colimit-creation classes of `Structure/Limit/Creation.v`),
  with `mcol_reflect` and the terminal-shape witness
  `rmod_terminal_colimit` — unconditional over a `RingObject` and a
  shape; like `CreatesLimit` above, the classes are types, and these
  are the inhabitants to read beside them
- `TensorF_left_adjoint`, `TensorF2_left_adjoint`,
  `TensorF_cocontinuous`, `TensorF2_cocontinuous` and their apex-level
  forms `TensorF_preserves_colimits` and `TensorF2_preserves_colimits`
  — over a `RingObject@{c c c}`, a universe restriction inherited from
  `Instance/Mod/Coextension.v` (doc/INDEX.md), not a logical
  principle; the theorem they would feed, Riehl's Theorem 5.6.5(ii)
  (#1008's clause (ii)), is not in the tree, so no gated constant
  states her route to the corollary
- the `Qed` lemmas, among them `rmod_split_absorb`,
  `rmod_created_absorb`, `mcol_ext` and `mcol_smul_unique`, are in the
  block like every other constant
- the refusals — by conversion at `eq_refl` (the round trips through
  the algebras on whole objects and on law fields, the composites as
  identity functors, the tensor mediator at a variable formal sum and
  the two `Bilinear` records beneath it with their law fields, one of
  those fields by the opacity of a `Qed` proof, Beck's action and
  quasi-inverse, the two `Monadic` witnesses as one term, the created
  action on an inserted element, the reflected module as the given one,
  two colimit witnesses' modules as one, the terminal-shape witness's
  action, the tensor–hom transposes without the ring's unit, U^T ◯ K as
  `RMod_Forget_Ab` on the functor records and on each law field, and
  two instruments) and on universes (the tensor–hom adjunction at a
  ring whose three universes are kept apart) — are pinned in
  `Test/ProbeTensorMonad465.v`, not constants, and so are not in the
  gate

The complete-semilattice development (Mac Lane §VI.2 Exercise 1,
"Complete semi-lattices (E. Manes; thesis)", book p. 142, with
Awodey's Example 10.5 and Exercise 10.6.5 and Riehl's (2nd ed.)
Example 5.1.5(i); #466) adds ONE block of 152 names over its
five modules, `Instance/Sets/Powerset/Monad.v`,
`Instance/Sets/Powerset/Monad/Riehl.v`, `Instance/SupLat.v`,
`Instance/SupLat/Free.v` and `Instance/SupLat/Examples.v`: every
constant `Print Module` lists for each, with the constructors
`Build_SupLatObject` and `Build_SupLatHom` of the two records
`SupLatObject` and `SupLatHom`, each reported "Closed under the global
context" by its fully qualified name. None declares an `Axiom` or a
`Parameter`, and none declares a `Program` definition, so there are no
obligations to enumerate; there is no `Inductive` command, and the two
records have primitive projections, which are in the block, and no
schemes (`Print Module` lists none). None requires a standard-library
reals module, directly or through another `Category` module (`Print
Libraries` after a `Require` of the five alone lists 100 `Category`
modules, the five among them, and no module under `Reals`, where a
`Require` of Instance/Top/Circle.v as the instrument lists six `Reals`
lines), so the stdlib-axioms section below is unchanged. Among the
152:

- `Powerset_Monad` and `SupLat_EM_iso` (the power-set monad and the
  SupLat ≅ EM comparison the issue asks `Print Assumptions` of, the
  comparison's legs being `SupLat_to_EM` and `EM_to_SupLat` at
  `eq_refl`), with `TAlgebra_SupLat`, `SupLat_TAlgebra`,
  `talg_le_iff`, `sl_sup_pair_le`, `sl_talg_le_iff` and
  `SupLat_EM_equivalence` — unconditional; `talg_PropEquiv` and
  `sl_PropEquiv` prove the carriers' equality propositional, a theorem
  here and never a hypothesis
- `SL_adj`, `SL_Forget_Monadic`, `SL_comparison_equivalence` and the
  induced monad `SL_induced` with its readbacks — unconditional;
  `SL_Forget_Monadic` is built by an explicit quasi-inverse, not by
  `beck_monadicity`, whose applications stay three
- `join_natural_via_image` and `join_natural_via_LAPC` (Riehl's route
  through #382's direct image as a left adjoint) — unconditional, with
  the universe caps doc/INDEX.md's #466 bullet records
- `suplat_two_points_WLEM`, `bool_SupLat_WLEM` and
  `Prop_SupLat_decidable_WLEM` — unconditional theorems whose
  CONCLUSION is informative weak excluded middle; `bool_SupLat` takes
  informative weak excluded middle, `∀ Q : Prop, (~ Q) + (~ ~ Q)`, as
  a HYPOTHESIS in its statement, never assumed, which is why it is
  closed too, and the two necessity theorems show that the hypothesis
  cannot be dropped (doc/INHABITATION.md)
- the refusals — by conversion at `eq_refl` (the round trips through
  the algebras on whole objects, on the order field and on the proof
  fields, the composites as identity functors, the redundant-law
  variant of the record, a bare-function sup, the three monad laws and
  the naturality of η and of μ, the induced monad's unit, join and
  functor, the comparison's composites and round trips, part (b) at
  the free algebra, part (c) at P X against the free algebra as a
  whole algebra and as a whole object, the P 1 round trip on a whole
  subset, and an instrument; one of them, the whole induced unit, by
  the opacity of Corelib's lemmas of generalized rewriting beneath
  Instance/Sets.v's properness proofs), on typing (the morphism round
  trip, and `Powerset_Monad` as a monad on the induced composite) and
  on universes (`@Monad Sets Powerset` over the proof-relevant
  carrier, and a `Type`-valued order, a sort refusal) — are pinned in
  `Test/ProbeSupLat466.v`, not constants, and so are not in the gate
  (CORRECTION (#1347): the whole induced unit, the probe's F1, now
  holds at `eq_refl` and is a control, since Instance/Sets.v gives its
  identity's and composite's properness fields as terms)

The Eilenberg–Moore creation development (Mac Lane §VI.2 Exercise 2,
"Show that G^T : X^T → X creates limits", book p. 142, read with the
unnumbered Definition of §V.1, p. 112; #467) adds ONE block of 65
names over two modules that already existed,
`Monad/Eilenberg/Moore/Limit.v` and
`Monad/Eilenberg/Moore/Limit/Examples.v` (#406's, commit bdce5ebe):
every constant `Print Module` lists for each (44 and 23), by its fully
qualified name, except `em_forget_CreatesAllLimits` and `EM_Complete`,
which the first block has gated by their short names since #406 (the
list above). Before #467, those two were the only constants of the two
modules gated by name, 2 of 49 (a grep of the Makefile for each short
name under any qualifier); #467 adds `em_lift_alg_unique` to the first
module and seventeen constants to the second. Neither declares an `Axiom`
or a `Parameter`, a `Program` definition, an `abstract` step, an
`Inductive` or a `Record` (a `strings` scan of the two `.vo` files
lists no obligation and no subproof). Neither requires a
standard-library reals module, directly or through another `Category`
module (`Print Libraries` after a `Require` of the two alone lists 59
`Category` modules and no module under `Reals`, where a `Require` of
Instance/Top/Circle.v as the instrument lists six `Reals` lines), so
the stdlib-axioms section below is unchanged. Among the 65:

- `em_created`, `em_alg_unique`, `em_reflects`, `em_strict_lift`,
  `em_forget_StrictlyCreatesLimit`, `em_forget_CreatesLimit` and
  `em_forget_StrictlyCreatesLimits` — parametric in the monad and the
  diagram, with no further hypothesis; the Coq identity-monad
  instantiation (`created_terminal_algebra`, `created_carrier`,
  `created_terminal`) is gated for the first time
- `em_lift_alg_unique` — the `≈`-form of the uniqueness clause at the
  carrier of an arbitrary strict lift: an isomorphism in
  `EilenbergMoore T` to the created apex lying over `slift_iso`; its
  instance at the counterexample below, `em_lift_alg_unique_Sets`, is
  in the block
- `em_lift_not_unique_leibniz` and `em_limiting_lift_not_unique_leibniz`
  — unconditional refutations, at `Sets` with the identity monad and
  the indiscrete two-point setoid, of the uniqueness clause with `=` on
  the apex and on the legs, the second among limiting lifts; their
  premise `N1_limiting`, the inequality `A_id_ne_A_true` (no Eqdep, no
  UIP) and the identity monad `IdSM` they use (built with every field
  given, not the library's `Id_Monad`, for the portability reason
  doc/INDEX.md's #467 bullet records) are in the block
- the refusals — by conversion at `eq_refl`, the image of a created
  cone against the given cone as a record (refused on the coherence
  field alone), and an instrument — are pinned in
  `Test/ProbeEMCreates467.v`, not constants, and so are not in the gate

The morphisms-of-monads development (Mac Lane §VI.2 Exercise 3, "(a)
For monads ⟨T, η, μ⟩ and ⟨T', η', μ'⟩ on X, define a morphism θ of
monads as a suitable natural transformation θ : T ⇝ T', and construct
the category of all monads in X. (b) From θ construct a functor θ* :
X^{T'} → X^T such that G^T ∘ θ* = G^{T'} and a natural transformation
F^T ⇝ θ* ∘ F^{T'}", book p. 142, read with §VI.1, pp. 138-139, and
§VII.3, p. 171; #468) adds ONE block of 97 names over its six
new modules, `Monad/Morphism.v`, `Monad/Morphism/Algebra.v`,
`Monad/Morphism/Monoid.v`, `Monad/Morphism/Transformer.v`,
`Instance/Fun/Action/Monad/BG/Morphism.v` and
`Instance/SupLat/Free/Morphism.v`: every constant `Print Module` lists
for each, with the constructor `Build_MonadHom` of the class
`MonadHom`, each reported "Closed under the global context" by its
fully qualified name. None declares an `Axiom` or a `Parameter`, and
none declares a `Program` definition, an `Inductive` or an `abstract`
step (a grep of the sources), so there are no obligations or subproofs
to enumerate; `MonadHom` is a class with primitive projections
(`mh_transform`, `mh_ret`, `mh_join`), which are in the block, and no
schemes (`Print Module` lists none). None requires a standard-library
reals module, directly or through another `Category` module (`Print
Libraries` after a `Require` of the six alone lists 135
`Category` modules, the six among them, and no module under `Reals`,
where a `Require` of Instance/Top/Circle.v as the instrument lists six
`Reals` lines), so the stdlib-axioms section below is unchanged.
(#1348: the block gained four names of `Monad/Monoid.v`, `Endofunctors`,
`monoidobject_monad`, `monad_monoidobject` and `Monoid_Monad`, each
"Closed under the global context", since `monad_monoid` and
`monoid_monad` are now read off `Monoid_Monad`. CORRECTION (#1348): the
six now list 137 `Category` modules, `Monad/Monoid.v` and
`Theory/Algebra/Monoid/Product.v` added, and still no module under
`Reals`.) Among
the 97:

- `MonadHom`, `Monads`, `mh_EM` and `mh_EM_forget` (the record, the
  category, θ* and G^T ∘ θ* ≈ G^{T'} in `Cat`, what the issue asks
  `Print Assumptions` of), with `mh_EM_forget_strict`, `mh_EM_free`,
  `mh_EM_free_transpose`, `Monads_Forget` and `Monads_EM` — parametric
  in the category and the two monads, with no further hypothesis
- `Monads_Mon` and `Monads_Mon_Equivalence` — unconditional over the
  category: `Monads C` is equivalent to Mac Lane's Mon_{C^C}, the
  internal monoids of `[C, C]` under composition
- `lift_natural`, `transformer_hom` and `hom_transformer` — parametric
  in a `MonadTransformer`, with no further hypothesis
- `BG_theta`, `BG_theta_inv`, `BG_theta_iso`, `BG_theta_EM` and
  `Act_BG_EM` — unconditional over a `MonObject`, a hypothesis of
  structure; `SL_theta`, `SL_theta_inv`, `SL_theta_iso`, `SL_EM_theta`
  and `SL_factor` — closed constants with no argument beyond their
  universes
- the refusals — by typing (the issue body's direction, F^{T'} ⇒ θ* ∘
  F^T) and by conversion at `eq_refl` (G^T ∘ θ* = G^{T'} as Leibniz
  equality of functors and each of its three proof fields, the (id)*
  and (φ ∘ θ)* objects, the transpose of η' against θ, the forgetful
  functor to `[C, C]` and the functor `Monads_Mon` to `Mon [C, C]` on
  an identity at a component, the first's composition law between
  whole transformations, the whole round trips of the monoid and
  transformer bridges, and the #464 and #466 structure maps as setoid
  morphisms and algebras as whole objects, four of them by the opacity
  of the standard library's CMorphisms lemmas beneath Instance/Sets.v's
  properness proofs) — are pinned in `Test/ProbeMonadMorphism468.v`,
  not constants, and so are not in the gate (CORRECTION (#1347): those
  four, the probe's R12, R14, R15 and R16, now hold at `eq_refl` and are
  controls, since Instance/Sets.v gives its identity's and composite's
  properness fields as terms)

The discrete-space and discrete-poset development (Mac Lane §VI.3's
example of a comparison functor that is "not an isomorphism, and not
even an equivalence", book p. 144, with Awodey §10.3's example of a
right adjoint that is not monadic, printed p. 278; #469) adds ONE block
of 172 names over its five new modules, `Monad/Identity.v`,
`Instance/Top/Monadicity.v`, `Instance/Top/Monadicity/TypeValued.v`,
`Instance/Sets/Propositional/Full.v` and `Instance/Pos/Monadicity.v`:
every constant `Print Module` lists for each, the twelve `Program`
obligations of `PropSets_trunc_iso`, `posdiscP_iso` and `posdisc_iso`
among them, each reported "Closed under the global context" by its
fully qualified name. None declares an `Axiom` or
a `Parameter` (a grep of the sources). None requires a standard-library
reals module, directly or through another `Category` module (`Print
Libraries` after a `Require` of the five lists 130 `Category` modules,
the five among them, and no module under `Reals`, where a `Require` of
Instance/Top/Circle.v as the instrument lists six `Reals` lines), so the
stdlib-axioms section below is unchanged. CORRECTION (#1349): the block
keeps its 172 lines, `untr_of_choice` and `choice_of_untr` named by
their `Instance/Sets/Propositional/Full.v` paths and `choice_setoid` now
`SquashSetoid` by definition; Full.v also holds the squash setoid's
four now, named by #462's block, so the five modules list 176 names, and
the 130 is unchanged.
Among the 172:

- `IdMonad` and `IdMonad_EM_equivalence` — the identity monad at every
  category and the equivalence of its Eilenberg–Moore category with the
  base, with no hypothesis
- `PDiscMonad`, `disc_id_iso`, `PDiscK`, `PDiscK_forget`,
  `EM_PDisc_equivalence`, `PDiscK_not_Equivalence`,
  `PDiscKI_not_Equivalence`, `PDiscK_not_Cat_iso` and
  `PForget_not_Monadic` — closed constants over `PTopCat` with no
  argument beyond their universes: the induced identity monad and the
  non-equivalence of the comparison, what the issue asks `Print
  Assumptions` of; and `Top_Forget_not_Monadic` over the Type-valued
  `Top`
- `PropSets`, `PropSets_Reflective`, `PropSets_lift`, `MPosP_Id_iso`,
  `MPos_trunc_iso`, `Pos_Forget_not_Monadic`, `PosPForget_not_Monadic`
  and `PropSets_Incl_Monadic` — unconditional
- `MPos_Id_iff`, the characterization, unconditional (an isomorphism
  with the identity monad ↔ the principle below); `MPos_to_Id` and
  `MPos_Id_iso` — conditional on
  `SetsTruncElim`, every setoid of `Sets` eliminating its own
  truncation, equivalently ∀ A, inhabited A → A (`trunc_choice`,
  `choice_trunc`), which any morphism of monads into the identity monad
  yields (`MPos_to_Id_trunc`, `any_adj_to_Id_trunc`) and which a
  `PropEquiv` on every object of `Sets` amounts to
  (`all_PropEquiv_trunc`, `trunc_all_PropEquiv`); and `MPos_IEM_Id_iso`,
  with `choice_of_IEM`, `untr_of_choice` and `choice_of_untr`, over
  Instance/Sets/Classifier/OneLevel.v's `IEM@{c}` and `Untruncate@{c}`
  written out (that file is not required; CORRECTION (#1349): the
  latter two are Full.v's now): these principles are
  HYPOTHESES in the statements and never axioms, so `Print Assumptions`
  reports the constants closed; none has an axiom-free in-tree
  inhabitant (doc/INHABITATION.md's `MPos_Id_iso` row), and the
  derivation of the choice principle from the standard library's axiom
  `constructive_indefinite_description` was run in a scratch file and is
  not shipped
- the refusals — by conversion at `eq_refl` (the induced monads against
  the identity monads as functors and as objects of the categories of
  monads, the comparison functor against the forgetful functor as a
  Leibniz equation of functors and each of its three proof fields, the
  truncated setoid against the setoid, the recomputed `PropEquiv`
  witness against the given one, a variable object against its rebuilt
  pair; one of them by the opacity of the standard library's
  generalized-rewriting lemmas beneath Instance/Sets.v's properness
  proofs (argued, not measured; CORRECTION (#1347): measured since, the
  probe's R15 now holding at `eq_refl` and being a control, the fields
  given as terms), and one, `TPos = PropSets_Incl ◯ PropSets_trunc`, by the
  opacity of the tree's own `Qed` obligations of `Compose`, `Incl` or
  `Pos_Forget`), by typing (the unit of the truncation monad against
  `id`) and by the sort discipline (the naive elimination of `inhabited`
  into ≈) — are pinned in `Test/ProbeMonadicity469.v`, not constants,
  and so are not in the gate

The words and free semigroups development (Mac Lane §VI.4, "Words and
Free Semigroups", book pp. 144-146: the free semigroup WX = ∐ Xⁿ of
words and the adjunction Set ⇀ Smgrp, Proposition 1's word monad W,
Proposition 2's W-algebras as the systems ⟨S, ν1, ν2, …⟩, the Corollary,
and the comparison functor K : Smgrp → Set^W, "an isomorphism"; #470)
adds ONE block of 198 names over its three new modules,
`Theory/Algebra/Semigroup.v`, `Instance/Smgrp.v` and
`Instance/Smgrp/Word.v`: every constant `Print Module` lists for each,
the twelve `Program` obligations of `Smgrp`, `Smgrp_Forget` and
`Mon_Smgrp` among them, and the four records `Semigroup`,
`SemigroupHom`, `NAry` and `WSystem` with their constructors and fields,
each reported "Closed under the global context" by its fully qualified
name.  None declares an `Axiom` or a `Parameter` (a grep of the
sources).  None requires a standard-library reals module, directly or
through another `Category` module (`Print Libraries` after a `Require`
of the three lists 39 `Category` modules, the three among them, and no
module under `Reals`, where a `Require` of Instance/Top/Circle.v as the
instrument lists six `Reals` lines), so the stdlib-axioms section below
is unchanged.  Among the 198:

- `Smgrp`, `Smgrp_Forget` and `Mon_Smgrp` — parametric in a monoidal
  category, with no further hypothesis
- `Sg_adj`, `WordMonad`, `WordMonad_direct`, `Sg_K`,
  `Smgrp_EM_equivalence`, `Smgrp_EM_iso`, `Sg_Forget_Monadic` and
  `WSys_EM_iso` — closed constants with no argument beyond their
  universes: the adjunction, the word monad and the comparison functor
  (what the issue asks `Print Assumptions` of), the isomorphism of
  Smgrp with Set^W in `Cat` (by `Instance/Cat.v` an equivalence of
  categories, here with identity components), the monadicity of
  semigroups over Set, and Proposition 2 as an isomorphism in `Cat`
- `sg_insert_UA` — unconditional over a setoid: the insertion of
  generators as `Theory/Universal/Arrow.v`'s `UniversalArrow` from X to
  the forgetful functor, Mac Lane's "universal from X to G"
- `NAry_alg`, `alg_NAry`, `alg_hom_NAry_hom`, `NAry_hom_alg_hom` and
  `NAry_corollary` — unconditional over a setoid: Proposition 2's
  correspondence of algebras with families of operations, both ways and
  on morphisms, and the Corollary (the algebra characterization the
  issue asks `Print Assumptions` of)
- the refusals — by conversion at `eq_refl` (juxtaposition at variable
  words, the counit bracketed to the right, the direct monad against W
  as monads, the round trips of algebras, systems and semigroups as
  whole objects with their rebuilt proofs, the uncurried multiplication
  at a pair, the composites against the identity functors, and one
  component of the isomorphism that Theory/Equivalence.v's
  `Equivalence_to_Cat_Iso` would build, through Theory/Functor.v's
  opaque `Functor_Setoid_obligation_1`) and the name-absence instrument
  — are pinned in `Test/ProbeWord470.v`, not constants, and so are not
  in the gate

The monoid monad development (Mac Lane §VI.4, Exercise 1, book p. 146:
the monad W₀ of the forgetful functor Mon → Set and its algebras as
strings ν₀, ν₁, … with ν₀ the unit and νₙ the n-fold product; with
Awodey's Example 10.7 and Exercise 10.6.6 and Riehl's Examples
5.1.4(ii), 5.1.5(ii), 5.2.6(iii) and 5.2.11(ii); #471) adds ONE block of
250 names: the six constants it adds to `Instance/Mon/Free.v`
(`free_mon_extend_pointwise`, `free_mon_hom_iso`,
`free_mon_sets_adjunction_hom` and three readbacks) and every constant
`Print Module` lists for its three new modules, `Instance/Mon/Word.v`
(103), `Instance/Mon/Word/System.v` (63) and `Instance/CMon/Free.v`
(78), the records `NAry0` and `W0System` and the inductive `perm_eq`
with their constructors, fields and schemes among them, each reported
"Closed under the global context" by its fully qualified name.  None
declares an `Axiom` or a `Parameter` (a grep of the sources).  None
requires a standard-library reals module, directly or through another
`Category` module (`Print Libraries` after a `Require` of the four
files lists 64 `Category` modules and no module under `Reals`, where a
`Require` of Instance/Top/Circle.v as the instrument lists six `Reals`
lines), so the stdlib-axioms section below is unchanged.  Among the
250:

- `free_mon_sets_adjunction_hom`, `W0`, `Mon_K`, `Mon_EM_iso`,
  `Mon_EM_equivalence`, `Mon_Forget_Monadic`, `W0Kl`, `W0Sys_EM_iso`,
  `Mon_W0Sys_iso`, `FreeCMon_adj`, `BagMonad`, `CMon_EM_iso` and
  `CMon_Forget_Monadic` — closed constants with no argument beyond their
  universes: the free monoid adjunction in hom-set form, the monoid
  monad W₀ and its comparison functor (what the issue asks `Print
  Assumptions` of), Mon ≅ Set^{W₀} in `Cat`, the monadicity of monoids
  over Set, the Kleisli category, the systems ⟨S, ν₀, ν₁, …⟩ as a
  category isomorphic in `Cat` to Set^{W₀} and to Mon, and the free
  commutative monoid's adjunction, monad, isomorphism and monadicity
- `alg_monoid`, `alg_fold`, `alg_monoid_unique`, `NAry0_alg`,
  `alg_NAry0`, `alg_hom_NAry0_hom`, `NAry0_hom_alg_hom` and
  `W0Kl_hom_iso` — unconditional over a setoid: an algebra as a monoid
  (Awodey's Exercise 10.6.6), Mac Lane's correspondence of algebras with
  strings of operations both ways and on morphisms, and the Kleisli
  hom-setoids as the maps A → ∐_{n≥0} Bⁿ
- the refusals — by conversion at `eq_refl` (the two free monoid
  adjunctions as records and their counits, word → tuple → word at a
  variable word, W₀ f at a variable and at a one-letter word, ν₁ of K M
  against the identity, the round trips of monoids, algebras, families,
  systems and commutative monoids as whole objects and their
  operations, the composites against the identity functors, the
  Kleisli composite, νₙ at a variable arity, and one component of the
  isomorphism that Theory/Equivalence.v's `Equivalence_to_Cat_Iso`
  would build, through Theory/Functor.v's opaque
  `Functor_Setoid_obligation_1`) and the name-absence instrument — are
  pinned in `Test/ProbeWord471.v`, not constants, and so are not in the
  gate

The free R-module monad development (Mac Lane §VI.4, Exercise 2, book
p. 146: the monad T_R of the forgetful functor R-Mod → Set, described by
finitely supported functions, its laws verified directly, and its
algebras the R-modules through the operations of linear combination;
with Riehl's Example 5.1.4(iii) and her §5.3 opening construction, the
case R = ℤ; #472) adds ONE block of 236 names: the six constants it adds
to `Instance/Mod/Free.v` (`fv_eval_pointwise`, `free_module_hom_iso`,
`free_module_adjunction_hom` and three readbacks), the six it adds to
`Instance/Ab/Free.v` (`fa_eval_pointwise`, `free_ab_hom_iso`,
`free_ab_adjunction_hom` and three readbacks), and every constant `Print
Module` lists for its three new modules, `Instance/Mod/FreeMonad.v`
(111), `Instance/Mod/FreeMonad/FinSupp.v` (47, the record `FinSupp` with
its constructor and fields among them) and `Instance/Ab/FreeMonad.v`
(66), each reported "Closed under the global context" by its fully
qualified name; none of the three has a `Program` obligation.  None
declares an `Axiom` or a `Parameter` (a grep of the sources).  None
requires a standard-library reals module, directly or through another
`Category` module (`Print Libraries` after a `Require` of the five
files lists 74 `Category` modules and no module under `Reals`, where a
`Require` of Instance/Top/Circle.v as the instrument lists six `Reals`
lines), so the stdlib-axioms section below is unchanged.  Among the
236:

- `free_module_adjunction_hom` and `free_ab_adjunction_hom` — the two
  free-forgetful adjunctions in hom-set form, the same left adjoints as
  the universal-arrow ones, whose counits are the folds of the identity
  by conversion
- `FreeModMonad`, `RMod_K`, `RMod_EM_iso`, `RMod_EM_equivalence`,
  `RMod_Forget_Monadic`, `FreeModMonad_direct`, `TR_FinSupp_iso`,
  `FreeAbMonad`, `Ab_K`, `Ab_EM_iso`, `Ab_EM_equivalence` and
  `Ab_Forget_Monadic` — T_R and its comparison functor (what the issue
  asks `Print Assumptions` of), R-Mod ≅ Set^{T_R} in `Cat`, the
  monadicity of R-modules over Set, the monad laws verified directly,
  T_R X ≅ the finitely supported functions (under a decider for X's ≈),
  and for the box ℤ[−], Ab ≅ Set^{ℤ[−]} in `Cat` and the monadicity of
  abelian groups over Set
- `fv_lc_unique`, `fv_coef_injective`, `fv_collect`, `tr_alg_rmod`,
  `tr_alg_fold`, `zm_alg_ab` and `zm_alg_fold` — the coefficient
  uniqueness `Instance/Mod/Free.v` disclaimed (`fv_lc_unique`: two
  combinations denoting the same element have the same collected
  coefficients, the respectfulness of the coefficient map), proved under
  a decider for ≈, and its converse, injectivity (`fv_coef_injective`,
  built from `fv_collect`), which `TR_FinSupp_iso` packages with it; an
  algebra as an R-module and its structure map as linear combination;
  and the same for ℤ[−] and abelian groups
- the refusals — by conversion at `eq_refl` (the two pairs of
  adjunctions as records and their counits, the universal-arrow route's
  multiplication and comparison functor, T_R u and ℤ[u], Mac Lane's
  formula for [(T_R t)f]_y, the finitely supported round trip, the
  direct functor's action against T_R's, the round trips of modules,
  groups and algebras as whole objects, their `PropEquiv` field and
  structure maps, the composites against the identity functors, and one
  component of the isomorphism that Theory/Equivalence.v's
  `Equivalence_to_Cat_Iso` would build) and the name-absence instrument
  — are pinned in `Test/ProbeFreeModule472.v`, not constants, and so are
  not in the gate

The tensor-algebra monad development (Mac Lane §VI.4, Exercise 4, book
p. 146: the monad T in Ab defined by the adjunction Ab ⇀ Rng, (a) its
direct description with Xⁿ replaced by the n-fold tensor power and ∐ by
the direct sum, (b) the corresponding description of T-algebras and
the comparison functor from rings an isomorphism; with Riehl's Example
5.5.7(ii); #474) adds ONE block of 296 names: the six constants it adds
to `Instance/Rng/Free.v` (`fr_eval_pointwise`, `free_rng_ab_hom_iso`,
`free_rng_ab_adjunction_hom` and three readbacks) and every constant
`Print Module` lists for its four new modules,
`Instance/Ab/TensorPower.v` (60), `Instance/Rng/FreeMonad.v` (74),
`Instance/Rng/FreeMonad/Words.v` (85) and
`Instance/Rng/FreeMonad/System.v` (71), the inductives `TWTerm` and
`tw_eq` and the records `TSystem` and `TSysObj` with their
constructors, fields and schemes among them, each reported "Closed
under the global context" by its fully qualified name.  None declares
an `Axiom` or a `Parameter` (a grep of the sources).  None requires a
standard-library reals module, directly or through another `Category`
module (`Print Libraries` after a `Require` of the five files lists 112
`Category` modules and no module under `Reals`, where a `Require` of
Instance/Top/Circle.v as the instrument lists six `Reals` lines), so
the stdlib-axioms section below is unchanged.  Among the 296:

- `free_rng_ab_adjunction_hom`, `TM`, `Rng_K`, `Rng_EM_iso`,
  `Rng_EM_equivalence`, `Rng_Forget_Ab_Monadic`, `TWF`,
  `T_TW_natural`, `TWMonad`, `T_TW_monad_hom`, `TW_T_monad_hom`,
  `T_TW_monad_iso`, `TSys`, `TSys_EM_iso` and `Rng_TSys_iso` — closed
  constants with no argument beyond their universes: the free ring
  adjunction in hom-set form, the tensor-algebra monad T and its
  comparison functor (what the issue asks `Print Assumptions` of),
  Rng ≅ Ab^T in `Cat`, the monadicity of rings over Ab (Riehl's
  5.5.7(ii)), the functor ⨁ₙ (−)^{⊗n} and its natural isomorphism with
  T, the monad ⨁ₙ (−)^{⊗n} built directly, the two morphisms of monads
  between it and T and their isomorphism in Monad/Morphism.v's
  `Monads Ab`, and the systems ⟨A, ν₀, ν₁, …⟩ as a category isomorphic
  in `Cat` to Ab^T and to Rng
- `TW_is_tensor_coproduct`, `T_TW_iso`, `T_TW_join`, `T_TW_map`,
  `ralg_ring`, `ralg_fold`, `alg_system`, `sys_ring` and `tsys_nu_hom`
  — unconditional over an abelian group or an algebra: the words as the
  coproduct in Ab of the tensor powers, T A ≅ ⨁ₙ A^{⊗n} with μ as
  juxtaposition and T f as f^{⊗n} read through it, an algebra as a
  ring, and the correspondence of algebras with systems, νₙ as a
  homomorphism out of the n-th tensor power
- the refusals — by conversion at `eq_refl` (the two free ring
  adjunctions as records, their inverse transposes and counits, η as a
  record, T f at a generator and at a variable, the monad and the
  comparison functor of the universal-arrow adjunction at a generator,
  a variable, a product and 1, the round trips of rings, algebras and
  systems as whole objects and their operations, the composites
  against the identity functors, the isomorphism T A ≅ ⨁ₙ A^{⊗n} at
  variables and at a rebracketed product, the copairing and the
  injections at a variable, one component of the isomorphism that
  Theory/Equivalence.v's `Equivalence_to_Cat_Iso` would build, through
  Theory/Functor.v's opaque `Functor_Setoid_obligation_1`, and a
  component of `Rng_TSys_iso` at a point, through
  Theory/Isomorphism.v's transparent `iso_compose_obligation_2` and
  three opaque constants of Theory/Functor.v) and the name-absence
  instrument — are pinned in `Test/ProbeFreeRing474.v`,
  not constants, and so are not in the gate

The image generalization (#1361) adds `FFImageFrom`, `FFImageIso` and
both object and strict round trips in `Adjunction/LeftInverse.v`, plus
`Kleisli_EM_Image_StrictIso` in `Monad/Kleisli/Comparison.v`. All are
closed and gated. The original #475 census below is historical: counting
fully qualified `Print Assumptions Category.Monad.Kleisli.Comparison.`
entries in `Makefile` now gives 130 including the examples, up from 129.
The two inverse laws for the comparison now use the inverse of `FFImageIso`
rather than `ff_surjective_left`; no `About` gate was edited.

The Kleisli comparison development (Mac Lane §VI.5, book pp. 147–148:
the construction opening the section, Theorem 2 and Exercises 1 to 3;
with Riehl's Lemma 5.2.14 and the biconditional after it; #475) adds ONE
block of 129 names: every constant `Print Module` lists for its two new
modules, `Monad/Kleisli/Comparison.v` (110, the 26 `Program`
obligations among them) and `Monad/Kleisli/Comparison/Examples.v` (19),
each reported "Closed under the global context" by its fully qualified
name.  None declares an `Axiom` or a `Parameter` (a grep of the
sources).  None requires a standard-library reals module, directly or
through another `Category` module (`Print Libraries` after a `Require`
of the two files lists 56 `Category` modules and no module under
`Reals`, where a `Require` of Instance/Top/Circle.v as the instrument
lists six `Reals` lines), so the stdlib-axioms section below is
unchanged.  Among the 129:

- `Restricted_Adjunction`, `Restricted_Monad_agrees` and
  `Restricted_Monad_iso` — over any adjunction and full subcategory
  containing every F x: the restricted adjunction and the same monad,
  isomorphic in `Monads X` with identity components
- `Kleisli_Comparison`, `Kleisli_Comparison_Forget`,
  `Kleisli_Comparison_Free`, their `_strict` forms,
  `Kleisli_Comparison_Map`, `Kleisli_Comparison_unique`,
  `Kleisli_Comparison_unique_strict`,
  `Kleisli_Comparison_unique_of_strict` and
  `Kleisli_Comparison_unique_via_map` — over any adjunction: L, its two
  triangles, the map of adjunctions and its uniqueness, the triangles
  also taken as strict functor equalities (what the issue asks
  `Print Assumptions` of)
- `Kleisli_Comparison_Image`, `Kleisli_Comparison_Image_surjective`,
  `Kleisli_Comparison_Image_Equivalence`,
  `Kleisli_Comparison_Restrict_Equivalence` and
  `Kleisli_Comparison_Image_StrictIso` — the image characterization and
  the equivalence X_T ≃ FX (also asked for), with the chooser of free
  preimages a hypothesis of the general form
- `Kleisli_EM`, `Kleisli_EM_Full`, `Kleisli_EM_Faithful`,
  `Kleisli_EM_Image_Equivalence` and `Kleisli_EM_equivalence_iff` —
  over any monad: Riehl's K, full and faithful onto the free algebras,
  and an equivalence exactly when every algebra is free
- `EM_Comparison_Kleisli_obj`, `EM_Comparison_Kleisli_map`,
  `EM_Comparison_Kleisli_alg` and `EM_Comparison_Kleisli_alg_join` —
  Riehl's own construction of K, `EM_Comparison` at the Kleisli
  adjunction: it forgets to `Kleisli_EM`'s functor, and its structure
  map is μ ∘ T id, μ at ≈
- `kleisli_point_equivalence`, `kleisli_point_L_not_injective`,
  `kleisli_point_not_iso`, `kleisli_point_FX_equivalence` and
  `kleisli_point_FX_not_iso` — at the one-point monad on Sets: X_T ≃ 1
  by L, Exercise 2's equivalence X_T → FX at Mac Lane's FX, and no
  isomorphism X_T ≅ 1, nor X_T ≅ FX, in `StrictCat`
- `kleisli_point_every_algebra_free` and `kleisli_point_K_equivalence` —
  at the same monad: every algebra free, so K an equivalence, the
  premise of `Kleisli_EM_equivalence_iff` witnessed
- the refusals — by conversion at `eq_refl` (G_B F_B against G F as
  functor records and the two monads as objects of `Monads X`, L f
  against ε ∘ F f, the arrow halves of G L = G_T and L F_T = F, and the
  two Kleisli categories at the Eilenberg–Moore resolution, with their
  identities and composites, and the structure map of `EM_Comparison`
  at the Kleisli adjunction against μ) and by typing (the two monad
  records, K against L at that resolution, `EM_Comparison` at the
  Kleisli adjunction against the codomain C^T, and L at the Kleisli
  resolution against the source C_T), with the name-absence
  instrument —
  are pinned in `Test/ProbeKleisliComparison475.v`, not constants, and
  so are not in the gate

The absolute (co)limit development (Mac Lane §VI.6, book p. 149: the
absolute coequalizer and the Lemma on split forks; with Riehl's
Exercise 3.4.vi(iii); #477) adds ONE block of 65 names, every constant
#477 adds: the entries `Print Module` lists for its three new modules,
`Construction/Lift.v` (7), `Structure/Limit/Absolute.v` (32) and
`Structure/Coequalizer/Absolute.v` (14), none with a `Program`
obligation, and by name the twelve it adds to four existing modules,
`Structure/Coequalizer.v` (6), `Structure/Limit/Preservation.v` (3),
`Structure/Limit/Comparison.v` (1) and `Structure/Limit/Constant.v`
(2), each reported "Closed under the global context" by its fully
qualified name.  None declares an `Axiom` or a `Parameter` (a grep of
the sources).  None requires a standard-library reals module, directly
or through another `Category` module (`Print Libraries` after a
`Require` of the two Absolute files lists 47 `Category` modules,
Construction/Lift.v among them, and no module under `Reals`, where a
`Require` of Instance/Top/Circle.v as the instrument lists six `Reals`
lines; Structure/Limit/Constant.v now requires
Structure/Limit/Absolute.v and stays reals-free, 109 `Category`
modules and no `Reals` line), so the stdlib-axioms section below is
unchanged.  #477 also writes out the universe binders of
`Structure/Coequalizer/Split.v`'s `functor_preserves_split` and
`split_coequalizer_preserved`, whose proofs are unchanged; both are
"Closed under the global context" by hand and are not in the gate.
CORRECTION (#480): `Print Module` of `Structure/Coequalizer/Absolute.v`
now lists 15, the fifteenth #480's `contractible_coequalizer_absolute`,
gated in #480's block, and a `Require` of the two Absolute files loads
48 `Category` modules, still with no `Reals` line, Absolute.v now
requiring `Structure/Coequalizer/Contractible.v`.
Among the 65:

- `AbsoluteCoequalizer`, `AbsoluteCoequalizer_IsCoequalizer` and
  `split_coequalizer_absolute` — Mac Lane's predicate, "automatically a
  coequalizer", and every split fork absolute (what the issue asks
  `Print Assumptions` of)
- Naming update (#1365): `AbsoluteLimit` and `AbsoluteColimit` now name
  the cone-level predicates. The `Apex` suffix marks the previous reading.
  The original #477 census predates this change. The gate checks both
  readings, both constant witnesses in each reading, and the conversion
  probes in `Test/ProbeConstant356.v`.
- `AbsoluteLimitCone` and `AbsoluteColimitCocone` — the general
  predicates at cone level (the appended box), with
  `AbsoluteLimitCone_IsLimitCone`, `AbsoluteLimitCone_preserves`,
  `AbsoluteLimitCone_of_preserves`, `AbsoluteLimitCone_transport`,
  `AbsoluteLimitCone_limitcone`, `AbsoluteLimitCone_image`, their
  colimit twins, the duality maps `AbsoluteColimitCocone_op` and
  `AbsoluteColimitCocone_of_op`, and the apex bridges
  `AbsoluteLimitCone_apex` and `AbsoluteColimitCocone_apex`, which live
  in `Structure/Limit/Constant.v`
- `LiftCat`, `Lift_in` and `Lift_after` — a category read at higher
  universe levels — with `AbsoluteCoequalizer_IsCoequalizer_up`,
  `AbsoluteCoequalizer_down`, `AbsoluteLimitCone_IsLimitCone_up`,
  `AbsoluteLimitCone_down` and their colimit twins: every instance of
  the predicates implies every lower one, and every instance at or
  above C's own levels yields the coequalizer or limit
- `cone_id_comp`, `FCocone_iso` and `cocone_assoc_inv` in
  `Structure/Limit/Preservation.v`, and `PreservesColimitCocone_of_cocone`
  in `Structure/Limit/Comparison.v` — the cocone twins and repackagings
  the closure theory uses, beside their limit twins
- `parallel_coequalizer_colimit`, `parallel_colimit_coequalizer` and
  `HasCoequalizers_HasColimitsOfShape` in `Structure/Coequalizer.v` —
  the coequalizer conversions at any diagram of parallel-pair shape, and
  a colimit of every such diagram from chosen coequalizers
- `image_coequalizer_colimit`, `image_colimit_coequalizer`,
  `AbsoluteCoequalizer_AbsoluteColimitCocone`,
  `AbsoluteColimitCocone_AbsoluteCoequalizer`,
  `split_cofork_AbsoluteColimitCocone` and
  `split_coequalizer_PreservesColimitCocone` — the agreement of the two
  predicates and split forks at cone level
- `two_terminal_not_absolute` and `two_initial_not_absolute` — a limit
  and a colimit of the walking arrow that are not absolute, proved
  without an axiom
- the refusals — by conversion at `eq_refl` (`Id ◯ K` against `K`, the
  colimit predicate against the opposite limit predicate, and the image
  cocone's injection over `ParX` against the split composite) and by
  universe inconsistency (`F ◯ K` with C's hom-sets strictly below D's,
  the T := Id readings from a target level other than C's,
  `IsLimitCone` and `Opposite_Functor` across a strictly larger hom
  level, `Lift_in X ◯ T` and the way back at a lift of the hom level,
  and the Yoneda embedding of a category whose objects lie above its
  hom-sets), with the name-absence instrument — are pinned in
  `Test/ProbeAbsolute477.v`, not constants, and so are not in the gate

The split fork in Cat (Mac Lane §VI.6, book p. 150: the example of a
fork in Cat, C² ⇉ C → 1, split by a terminal object of C, with the
Corollary of the same page that e is an absolute coequalizer; #478) adds
ONE block of 45 names: every constant `Print Module` lists for its new
module, `Instance/Cat/SplitFork.v`, which has no `Program` obligations,
each reported "Closed under the global context" by its fully qualified
name.  None declares an `Axiom` or a `Parameter` (a grep of the
source).  None requires a standard-library reals module, directly or
through another `Category` module (`Print Libraries` after a `Require`
of the file lists 86 `Category` modules and no module under `Reals`,
where a `Require` of Instance/Top/Circle.v as the instrument lists six
`Reals` lines), so the stdlib-axioms section below is unchanged.
CORRECTION (#480): 87 `Category` modules, still with no `Reals` line,
since `Structure/Coequalizer/Absolute.v` requires
`Structure/Coequalizer/Contractible.v`.  Among
the 45:

- `arrow_fork_law1` and `arrow_fork_law1_strict` — for every C, the
  fork law e ∂₀ = e ∂₁ in `Cat` and in `StrictCat`, ∂₀ and ∂₁ being
  Construction/Comma/Diagram.v's `Arrow_dom` and `Arrow_cod` and e
  Instance/One.v's `Erase C`
- `arrow_fork_t`, `arrow_fork_law2_strict`, `arrow_fork_law3_strict`,
  `arrow_fork_law4_strict` and `arrow_fork_split_strict` — given a
  terminal object of C: Mac Lane's t and the split fork in `StrictCat`,
  as Structure/Coequalizer/Split.v's `SplitCoequalizer`
- `arrow_fork_split` — the split fork in `Cat` (what the issue asks
  `Print Assumptions` of), pushed along `StrictCat_to_Cat` by Split.v's
  `functor_preserves_split`
- `arrow_fork_law2_direct`, `arrow_fork_law3_direct`,
  `arrow_fork_law4_direct` and `arrow_fork_split_direct` — a second split
  fork in `Cat`, its laws 2 to 4 proved there with identity isomorphisms
  for components and its law 1 `arrow_fork_law1`
- `arrow_fork_coequalizer`, `arrow_fork_coequalizer_strict`,
  `arrow_fork_preserved` and `arrow_fork_preserved_strict` — e a
  coequalizer of ∂₀ and ∂₁ in both categories, carried to a coequalizer
  by every functor out of either into a category whose hom and proof
  levels coincide, at or above the source's hom level
- `arrow_fork_absolute` and `arrow_fork_absolute_strict` — Mac Lane's
  Corollary at this fork: e an absolute coequalizer in both categories,
  as Structure/Coequalizer/Absolute.v's `AbsoluteCoequalizer`
- `arrow_fork_not_coequalizer` and `arrow_fork_not_coequalizer_0` — not
  the book's: for a category without objects, the empty category among
  them, e is not a coequalizer in `Cat`
- the other 25 names are `eq_refl` readbacks, of the data, of the laws
  on objects and arrows, of the components of laws 3 and 4 (the object
  components of the `StrictCat` ones, the isomorphisms of the direct
  `Cat` ones), of e, s and t in both split forks in `Cat`, and of the two
  preservation corollaries as the absolute statements applied
- the refusals — by conversion at `eq_refl` (law 2 at a variable object
  or arrow of 1, each of the four laws as a Leibniz equality of the two
  composite functor records, and law 3's component in `arrow_fork_split`
  as the identity) and by a universe inconsistency (law 1 at a category
  whose hom level exceeds its object level), with the name-absence
  instrument — are pinned in `Test/ProbeSplitFork478.v`, not constants,
  and so are not in the gate

The quotients-as-coequalizers development (Mac Lane §VI.6, book p. 150:
the group example and Exercise 1; with Awodey §3.4 Proposition 3.22 and
§3.5 Exercise 3; #479) adds ONE block of 199 names, every `def`, `prf`,
`rec`, `proj`, `ind` and `scheme` entry of the `.glob` files of its
three new modules, `Instance/Grp/Coequalizer.v` (93, the inductive
`z4` with its four schemes and the record `Transversal` with its two
projections among them), `Instance/Rng/Coequalizer.v` (84, the record
`RTransversal` with its two projections among them) and
`Instance/Mon/Presentation.v` (22), none with a `Program` obligation,
each reported "Closed under the global context" by its fully qualified
name.  None declares an `Axiom` or a `Parameter` (a grep of the
sources).  None requires a standard-library reals module, directly or
through another `Category` module (`Print Libraries` after a `Require`
of the three modules lists 128 `Category` modules and no module under
`Reals`, where a `Require` of Instance/Top/Circle.v as the instrument
lists six `Reals` lines); `Instance/Rng/Coequalizer.v` requires
`Coq.ZArith.ZArith` and `Coq.micromega.Lia`, as Instance/Rng/Quotient.v
does, so the stdlib-axioms section below is unchanged.  CORRECTION
(#480): 129 `Category` modules, still with no `Reals` line, since
`Structure/Coequalizer/Absolute.v` requires
`Structure/Coequalizer/Contractible.v`.  Among the 199:

- `quot_proj_IsCoequalizer`, `rquot_proj_IsCoequalizer` and
  `Mon_canonical_presentation` — the three coequalizers, unconditional
- `Grp_U_split_iff_transversal` and `Rng_U_split_iff_transversal` —
  the splitting after the forgetful functor, exactly at a transversal
- `Grp_U_IsCoequalizer_iff_untruncates` and
  `Rng_U_IsCoequalizer_iff_untruncates` — the forgetful functor's
  preservation of p, exactly when the coset relation untruncates
- `Grp_split_iff_hom_transversal` and `Rng_split_iff_hom_rtransversal`
  — the splitting in `Grp` and `Rng` themselves, exactly at a
  homomorphic section
- `Z4_two_not_split_in_Grp` and `EvenIdeal_not_split_in_Rng` — forks
  that do not split in `Grp` and in `Rng`, proved without an axiom
- `PropSets_quot_IsCoequalizer` and `PropSets_rquot_IsCoequalizer` —
  the unconditional alternative: the forgetful functor corestricted to
  `PropSets` carries p to a coequalizer, with no hypothesis
- `quot_rel_IsCoequalizer` and `rquot_mem_IsCoequalizer` — the
  coequalizer in `Sets` of the U-image pair, the untruncated quotient,
  with no hypothesis
- `U_split_taboo`, `untruncation_transversal_taboo`,
  `U_preserves_untruncates`, `Rng_U_split_taboo` and
  `runtruncation_transversal_taboo` — the constructive taboos, proved
  as implications: the splitting for every N, or untruncation implying
  a transversal, decides every proposition, and U's preservation of p at
  every N_S is the untruncation principle
- `Grp_Forget_crude_untruncates` — the forgetful functor's preservation
  of reflexive coequalizers, hypothesis 2 of crude monadicity, entails
  the untruncation principle
- `Mon_canonical_split` and `Mon_canonical_U_IsCoequalizer` — Awodey's
  Exercise 3, the U-image split by the units and a coequalizer
- the refusals — by conversion at `eq_refl` (law 4 of each splitting
  after U, and the free functor's action on a variable word of words)
  and by universe inconsistency (∂₀ at a membership level above the
  carrier, in `Grp` and in `Rng`, and the S₃/A₃ splitting above
  `Set`), with the name-absence instrument — are pinned in
  `Test/ProbeQuotient479.v`, not constants, and so are not in the gate

The contractible-pair development (Mac Lane §VI.6, book p. 150:
Exercise 2; #480) adds ONE block of 24 names: every `def`, `prf`, `rec`
and `proj` entry of the `.glob` file of its new module,
`Structure/Coequalizer/Contractible.v` (23), which has no `Program`
obligations, and the one constant it adds to
`Structure/Coequalizer/Absolute.v`, each reported "Closed under the
global context" by its fully qualified name.  None declares an `Axiom`
or a `Parameter` (a grep of the sources).  None requires a
standard-library reals module, directly or through another `Category`
module (`Print Libraries` after a `Require` of Contractible.v lists 25
`Category` modules, and after a `Require` of Absolute.v 48, Contractible.v
among them, and no module under `Reals`, where a `Require` of
Instance/Top/Circle.v as the instrument lists six `Reals` lines), so the
stdlib-axioms section below is unchanged.  Among the 24:

- `ContractiblePair`, `contr_t`, `contr_section` and `contr_cofork` —
  Beck's contractible pair, with Mac Lane's ∂₀t = 1 and ∂₁t∂₀ = ∂₁t∂₁
  (what the issue asks `Print Assumptions` of, with (a) and (b))
- `split_coequalizer_contractible` — part (a), the pair of every split
  fork contracted by the fork's t
- `contractible_coequalizer_split` — part (b), a split coequalizer on
  the object and arrow of every coequalizer of a contractible pair, and
  `contractible_coequalizer_split_s_unique`, the uniqueness of its s
- `every_coequalizer_split` — the book's "any (and hence every)
  coequalizer is split" — and `split_coequalizer_iff_contractible`, the
  characterization: a pair has a split coequalizer exactly when it is
  contractible and has a coequalizer
- `idempotent_contractible` and `coequalizer_splits_idempotent` — the
  pair (1, i) of an idempotent i contracted by 1, and every coequalizer
  of it splitting i
- `contractible_coequalizer_absolute` (in
  `Structure/Coequalizer/Absolute.v`) and
  `functor_preserves_contractible` — the coequalizer of a contractible
  pair absolute, through #477's `split_coequalizer_absolute`, and
  contractible pairs preserved by every functor
- the refusals — by conversion at `eq_refl` (the split fork's s after
  the round trip through Mac Lane's Lemma, and the proof of the second
  equation after the round trip through a coequalizer), with the
  name-absence instrument — are pinned in `Test/ProbeContractible480.v`,
  not constants, and so are not in the gate; the witnesses that a
  reflexive pair with a coequalizer need not be contractible (at Z/4
  over {0, 2}) and that a contractible pair need neither have a
  coequalizer nor be reflexive (at Awodey's idempotent s ∘ s = s) are
  constants of that probe, outside the gate, each "Closed under the
  global context" (checked by hand)

The reflection development (Mac Lane §VI.7, book pp. 154–155: the
Definition of reflecting colimits and Exercises 1 and 3; Riehl §3.4,
Definition 3.4.1 (ii), Lemma 3.4.5 and Exercise 3.4.iii; #481) adds ONE
block of 59 names: every head of the `.glob` file of its new module,
`Structure/Limit/Reflection.v` (55: 51 `def` entries, one `rec` and its
three `proj` entries), which has no `Program` obligations, with
`parallel_cocone_coequalizer_colimit`, added to
`Structure/Coequalizer.v`, and `ff_ReflectsLimitCone`,
`ff_reflects_colimit` and `ff_ReflectsColimitCocone`, added to
`Theory/Equivalence/Limit.v`, each reported "Closed under the global
context" by its fully qualified name.  None declares an `Axiom` or a
`Parameter` (a grep of the sources).  None requires a standard-library
reals module, directly or through another `Category` module (`Print
Libraries` after a `Require` of the two modules lists 45 `Category`
modules and no module under `Reals`, where a `Require` of
Instance/Top/Circle.v as the instrument lists six `Reals` lines), so the
stdlib-axioms section below is unchanged.  Among the 59:

- `ReflectsLimitConesOfShape`, `ReflectsLimitConesOver`,
  `ReflectsLimitConesOfClass`, `ReflectsAllLimits` and their colimit
  twins — reflection over a shape, a class of shapes, a class of
  diagrams and every diagram (what the issue asks `Print Assumptions`
  of, with the two exercises) — with `ReflectsLimitConesOver_OfClass`,
  `ReflectsLimitConesOfClass_Over` and their colimit twins, the maps
  between the forms over a class of shapes and over a class of diagrams
- `ReflectsCoequalizers` and `PreservesCoequalizers` — Mac Lane's "in
  particular" over the elementary `IsCoequalizer` and its preservation
  twin — and `CreatesCoequalizers`, a cocone-level predicate, creation at
  every parallel-pair diagram; with the four bridges between the
  elementary predicates and the cocone level through
  `parallel_cocone_coequalizer_colimit`, the two from the cocone level
  also per parallel pair
  (`ReflectsColimitCocones_ReflectsCoequalizers_of_pairs`,
  `PreservesColimitCocones_PreservesCoequalizers_of_pairs`)
- `creates_reflects_coequalizers_of_pairs`,
  `maclane_creates_reflects_coequalizers`, `creates_reflects_coequalizers`
  and `conservative_reflects_coequalizers` — Exercise 1 per parallel pair
  under the tree's creation and under Mac Lane's own, Exercise 1 at
  every parallel-pair diagram, and Exercise 3
- `MacLaneCreatesLimit` with its three projections,
  `maclane_creates_reflects`, `maclane_CreatesLimit`,
  `iso_unique_lift_reflects`, `id_maclane_creates` and
  `MacLaneCreatesColimit` — Mac Lane's creation (§V.1) read
  literally, reflection by his argument, its map into the tree's
  creation, the iso-invariant reading and the identity's creation
- `creates_reflects_colimits`, `conservative_reflects_limit`,
  `conservative_reflects_colimit`, their forms per diagram, shape, class
  of shapes and class of diagrams, and `ReflectsIsos_op` — creation and
  conservativity giving reflection
- `preserves_conservative_creates_limit`,
  `preserves_conservative_creates_limits_over`,
  `preserves_conservative_creates_limits_of_class`,
  `preserves_conservative_creates_colimit` and
  `preserves_conservative_creates_colimits_of_class` — Riehl's
  Exercise 3.4.iii, for a class of diagrams on both sides
- `ff_reflects_colimit`, `ff_ReflectsLimitCone` and
  `ff_ReflectsColimitCocone` — Riehl's Lemma 3.4.5, its colimit half and
  both halves at cone level
- the refusals — by conversion (the colimit predicate against the limit
  predicate of the opposites) and by universe (`ReflectsIsos` over a
  target whose hom-sets are larger, with its twin, a copy of the class
  with its binders written out, accepted there), with the name-absence
  instrument — and the witness that Exercise 3's conservativity is needed
  (the functor from `Sets` to the point, which preserves coequalizers and
  does not reflect them, by one fork) are pinned in
  `Test/ProbeReflection481.v`, not constants, and so are not in the gate

The comparison development (Mac Lane §VI.7, book pp. 153–154: the
definition of a comparison and the Lemma; Awodey §10.3's uniqueness of
the comparison functor; the morphisms of Riehl §5.2's `Adj_T`; #482)
adds ONE block of 117 names: the seventy-four `.glob` heads of
`Monad/Comparison/Resolution.v` (the record `Comparison`, its four
projections, 36 `def` and 33 `prf` entries) and the record's
constructor `Build_Comparison`, 75 in all, and the forty-two `.glob`
heads of `Instance/Fun/Action/Monad/Comparison.v` (26 `def` and 16
`prf` entries), the counterexamples to Awodey's clause without the
coherence, each reported "Closed under the global context" by its
fully qualified name.  Neither module uses `Program`, and neither `.vo` names
an obligation or subproof constant (a `strings` scan, which finds 33
such strings in Instance/Sets.vo as the instrument).  None declares an
`Axiom` or a `Parameter` (a grep of the sources).  None requires a
standard-library reals module, directly or through another `Category`
module (`Print Libraries` after a `Require` of the first module lists
47 `Category` modules, of the second 118, and no module under `Reals`,
where adding a `Require` of Instance/Top/Circle.v as the instrument
lists six `Reals` lines), so the stdlib-axioms section below is
unchanged.  Monad/Comparison.v's `EM_Comparison_Forget` and
`EM_Comparison_Free`, now ending `Defined`, are not gated themselves
(they were not before), and the `About` blocks of every name the gate
held before #482 are unchanged (compared by script, before and after).
Among the 117:

- `Comparison` and its fields — Mac Lane's definition, over an
  isomorphism θ of the two induced monads in `Monads X`, with the
  triangles at ≈ and the coherence `cmp_monad`
- `Comparison_map`, `Comparison_counit` and `Comparison_transpose` — a
  comparison is a map of adjunctions (Adjunction/Map.v's ≈ reading),
  Mε' = εM, and Riehl's adjoint-transposition square
- `Comparison_exists`, `Comparison_unique_to`, `Comparison_unique`,
  `Comparison_unique_cell`, `Comparison_unique_pair_left` and
  `Comparison_unique_pair_cell` — the Lemma, existence and uniqueness up
  to a unique compatible isomorphism, given `CreatesUSplitCoequalizers G`
- `EM_Monad_iso`, `EM_terminal`, `EM_terminal_unique`,
  `EM_Comparison_unique`, `EM_Comparison_unique_cell` and
  `EM_Comparison_via_Lemma_agrees` — the Eilenberg–Moore resolution: its
  monad is T, it is terminal in that weak sense, and `EM_Comparison` is,
  up to a unique compatible isomorphism, the only comparison into it
  over the identity identification of the two monads (Awodey's clause,
  in that coherent form)
- `bare_awodey_refuted`, `printed_awodey_not_unique`,
  `K_no_coherent_comparison` and `K_Comparison` — the clause without the
  coherence refuted in the issue's reading (≈ in both places) and in
  Awodey's printed one (U^T ∘ Φ ≅ U and Φ ∘ F = F^T), at the monad
  LZ × (−) on `Sets` for the three-element monoid LZ; the coherence is
  what rules the first witness out, and that witness is a comparison
  over another identification
- the refusals at `eq_refl` (the strict left triangle of
  `EM_Comparison`, the Lemma's comparison against `EM_Comparison`, the
  coherence at `EM_Comparison`) are pinned in
  `Test/ProbeResolution482.v`, not constants, and so are not in the gate

For the category of resolutions of a monad (#476), `make print-assumptions`
checks 111 names of `Monad/Resolution.v`, its definitions and lemmas with the
record `Resolution`, its projections and its constructor. All are closed. The
size boundaries of Mac Lane's Exercise 4 are refusals in
`Test/ProbeResolutions476.v`, not constants, and so are not in the gate.

The `print-assumptions` target checks these ten declarations from
`Structure/Abelian/Exact.v`: `ExactAt`, `exact_at_zero_tests`,
`exact_at_quotients`, `exact_at_char`, `exact_at_zero_left`,
`exact_at_zero_right`, `ShortExact`, `short_left_exact_iff_kernel`,
`short_right_exact_iff_cokernel`, and `short_exact_char`.

The finite-limit and Grothendieck topos checks cover `PreservesFiniteLimits`
and `pfl_cospan_apex` in `Structure/Limit/Finite.v`, and `GrothendieckTopos`
and its presheaf witness `Presheaves_GrothendieckTopos` in
`Structure/Topos/Grothendieck.v`.

The `Functor/Structure/Exact.v` checks cover `LeftExactFunctor`,
`RightExactFunctor`, `ExactFunctor`, `left_exact_iff_finite_limits`,
`right_exact_iff_finite_colimits`, `exact_iff_finite_limits_colimits`,
`left_exact_iff_direct_sums_kernels`, `right_exact_iff_direct_sums_cokernels`,
`exact_iff_additive_kernels_cokernels`, `exact_iff_preserves_sequences`, and
`exact_iff_preserves_SES`.

The economical abelian checks cover `abelian_can_comparison_iso` in
`Structure/Abelian/Economical/Comparison.v` and `economical_preadditive`,
`fold_kernel_first_iso`, `economical_negative_identity_law`,
`economical_additive`, and `abelian_from_economical_axioms` in
`Structure/Abelian/Economical.v`.

For Mac Lane VIII.3, Exercises 3–4, the audit checks `FinAb_Abelian` in
`Instance/Ab/Finite/Abelian.v` and `FreeAbGroups_not_Abelian` in
`Instance/Ab/Free/NonAbelian.v`. The finite-group construction does not require
an abelian structure on ambient `Ab`; the free-group counterexample does not
require decidable equality on the generators.

For Mac Lane VIII.3, Exercise 5, `fg_module_Abelian` takes both
`LeftNoetherian R` and `Untruncate`. The former makes kernels finitely
generated; the latter selects representatives for the normality maps.
It is a hypothesis, not a global axiom. Conversely, over a nonzero ring,
`fg_abelian_untruncate` recovers witness selection from any abelian
structure on this full subcategory. Both definitions report “Closed
under the global context”; neither supplies an unconditional inhabitant
of `Untruncate`.

For Exercise 6, `subquotient` only needs chosen cokernels in a category
with a zero object. `subquotient_iso` uses the abelian structure and a
zero composite, not exactness of the pair. `rmod_subquotient_iso`
compares the chosen cokernel with the usual module quotient without
selecting representatives.

For VIII.4, Proposition 2, the gate checks `abelian_pullback_epi`,
`abelian_pushout_monic`, `pullback_kernel_is`, `pushout_cokernel_is`,
`abelian_pullback_SES`, and `abelian_pushout_SES`. The abelian
stability proofs require no `Regular` instance.

For VIII.4, Theorem 3, the gate checks `member_equiv`, `Members`,
`member_monic_zero`, `member_monic_injective`, `member_epic_surjective`,
`member_zero_arrow`, `member_exact_at`, `member_subtraction` and their
conjunction `member_rules`. Lifting a member along an epi changes the
representative's domain; it does not choose a section of the epi.

For the category of short exact sequences (§VIII.4, Exercise 7), the gate
checks `Ses`, `SesMiddle_Faithful`, `short_exact_biproduct`, `Ses_Additive`,
`ses_switch_bimorphic`, `ses_switch_no_right_inverse`, `ses_not_abelian`
and `FinAb_Ses_not_Abelian`. The last specializes the obstruction to ℤ/2
in the abelian category of finite abelian groups, without a nontriviality
hypothesis or an ambient `Abelian FinAb` parameter.

For the five lemma (§VIII.4, Lemmas 1 and 4), the gate checks
`four_lemma_monic`, `four_lemma_epic`, `five_lemma`, `short_five_lemma`
and `short_five_lemma_iso`. The epic half uses the member subtraction
rule in the given category, not a chase in its opposite.

For the snake lemma (§VIII.4, Lemma 5 and Exercises 3–4), the gate checks
`snake_kernel_row`, `snake_coker_row`, `snake_connecting`, `snake_zigzag`,
`snake_lemma` and `snake_connecting_natural`. The boundary is an arrow in
the given abelian category, natural in a morphism of short exact sequences;
its construction does not select representatives of quotient objects.

For Exercises 5–6 the gate checks `nine_lemma`, the separate deductions
`nine_top_from_snake`, `nine_bottom_from_snake` and `nine_middle_from_snake`,
and `composite_ker_coker_sequence`. The zero composite required for the
middle nine lemma is a hypothesis on the given arrows, not an axiom.

For Awodey's Boolean algebras (§2.2), the gate checks `BooleanAlgebra`,
`ba_disjoint_iff`, `Bool`, `boolean_map_compl`, `Two_Boolean`,
`Powerset_Boolean` and `subset_complement_cover_em`. The powerset
construction takes `∀ P : Prop, P \/ ~ P` as an argument. Its closed
assumption report does not make excluded middle a theorem; the converse
extracts excluded middle from the complement-cover law at an inhabited
carrier.

For Awodey's Heyting algebras (§6.3, §9.4 and Chapter 9 Exercise 7),
`make print-assumptions` checks the algebra, its negation and
distributivity laws, `thin_closed_of_transposition`, the two directions
of the categorical correspondence, the propositional model and its
adjunctions, `left_adjoint_to_meet_iff_top` and `Boolean_subtraction`.
The converse bridge uses object antisymmetry; `hey_not_involutive`
takes double-negation elimination as an argument. Neither that principle
nor propositional extensionality is assumed for `Props_Heyting`.

For Awodey §6.3, Definition 6.8 and Proposition 6.9, and Seven Sketches
Proposition 2.96, `make print-assumptions` checks the same-preorder bound
constructions (`all_meets_of_joins`, `all_joins_of_meets`), their equivalence,
round trips and categorical reading in `Structure/Lattice/Complete.v`.
In `Structure/Frame.v` it checks the chosen joins, the infimum and colimit
constructions, `Frame`, both directions of the frame criterion, and the
constructed implication with its evaluation, transposition and comparison
to the original implication. The computations use the supplied universal
properties, not a choice principle.

For the powerset and open-set frames (#685), `make print-assumptions`
checks `Powerset_CompleteHeyting`, its comparison with `Powerset_Closed`,
`Opens_Frame`, `Opens_Heyting`, the infimum and implication formulas,
negation as interior of complement, and `opens_bounds`. The gate also
checks the real-line calculations of Seven Sketches Example 7.58, the
punctured-line failures of both Boolean laws, the absence of any lattice
complement for that open, and Awodey's relative interval example.
These results use the constructive Cauchy reals, not excluded middle.
The separate `Instance/Top/Opens/Classical.v` lemma
`punctured_is_complement` identifies `x < 0 ∨ 0 < x` with `¬ (x ≈ 0)`
on these reals. `Print Assumptions` on that lemma reports exactly
`ClassicalDedekindReals.sig_forall_dec`; it is **not** in the closed
gate and is not used by the counterexamples.

For Awodey §9.4, Example 9.11 (#727), the gate checks the inclusion
of opens, its right adjoint `interior`, their adjunction and coreflection,
and the induced comonad with its counit and idempotence. These use
the union of open subsets, without decidability of membership.

For abstract simplicial complexes (#2057), `make print-assumptions`
checks the category and faithful forgetful functor, finite-bound and exact
enumeration results, leastness of image and singleton closure, the fixed-vertex
inclusion orders and their indexed bounds, the pre-complex `SupLatObject`,
and the finite and order-complex examples. All are closed under the global
context. The exact enumeration comparison takes decidability hypotheses.

For the subset, representable and discrete Kan examples (#592),
`make print-assumptions` checks the image comparisons, both pointwise
extensions, the representable and Yoneda filler constructions, and both
missing-point and negated-surjectivity obstructions. All are closed under
the global context; decision hypotheses remain explicit parameters.

For pointwise Kan extensions along fully faithful functors (#591),
`make print-assumptions` checks `Structure/Limit/Kan/FullyFaithful.v`'s
Ulmer criterion, the comma endpoint and evaluation constructions, the
naturally invertible counit and unit, their global adjunction consequences,
and extension along a full inclusion. All are closed under the global context.

For Kan extensions (#590), `make print-assumptions` checks the public
constructions and proofs in `Theory/Kan/Assembly.v`,
`Structure/Limit/Kan/Existence.v` and `Instance/Sets/Kan.v`, including
both global adjunctions, their pointwiseness, `sets_adjoint_triple`
and `sets_lan_yoneda`. All are closed under the global context.

For weak universality (#588), `make print-assumptions` checks the
weak arrow and family constructions in `Theory/Universal/Weak.v`, and
weak (co)limits and their discrete instances in `Structure/Limit/Weak.v`.
All are closed under the global context.

For Bénabou’s collage (#587), `make print-assumptions` checks the
constructions and proofs in `Construction/Collage.v`, including `Collage`,
fullness and faithfulness of the inclusion, `collage_representable_iff`
and the object formulas in both directions. All are closed under the
global context.

For the formal representability criteria (#586), `make print-assumptions`
checks the factorization-based comma limit lift in
`Construction/Comma/Creation.v`, and the results in
`Adjunction/Representability/Formal.v`. These include the continuity of
`HomAfter` given a universal arrow, both forms of the universal-arrow
and representability criteria, and the single-limit adjoint criterion.
All are closed under the global context.

For the formal adjoint criteria (#585), `make print-assumptions` checks
`initial_of_restricted_identity_cone` and its supporting results and
specializations in `Structure/Limit/Initial.v`, and the constructions in
`Adjunction/Formal.v`, including `formal_left_iff`, `formal_right_iff`
and both transpose laws. All are closed under the global context.

For Fubini and interchange of (co)ends (#584), `make print-assumptions`
checks the public declarations of `Structure/End/Fubini.v` and
`Theory/Coend/Fubini/Recovery.v`. These include the arbitrary-target
comparison and its completeness specialization, interchange (including
existence in both directions) for ends and coends, and agreement with
the earlier `Sets` isomorphism. All
are closed under the global context.

For non-pointwise limits (#583), `make print-assumptions` checks every
named definition and lemma of `Instance/Fun/NonPointwiseLimit.v`, among
them `dubuc_non_pointwise_limit` and `riehl_non_pointwise_colimit`. All
are closed under the global context.

For the parameter theorem (#582), `make print-assumptions` checks the
named declarations in `Structure/End/Parameter.v`, `Structure/End/Pointwise.v`
and `Structure/End/Creation.v`. All are closed under the global context.
The decidable-object form of creation takes `ObjDecEq` as an explicit
input; it does not import classical logic.

For end and coend functoriality (#581), `make print-assumptions` checks
all named declarations in `Structure/End/Functorial.v`, the refactored
cowedge, map, leg and tensor declarations from `Construction/Day.v`, and
`paired_transform` alongside the existing `CoendPairing` checks. All are
closed under the global context.

For modules as coends (#580), `make print-assumptions` checks the
named definitions, lemmas and theorem in `Instance/Module/Coend.v` and
its satellites `BalancedCoend.v`, `FiniteRank.v` and `FreeCoend.v`.
They are closed under the global context, including `balanced_coend`,
`module_tensor_coend`, `finite_rank_fibre` and `free_module_coend`.

For the tensor product of functors (#579), `make print-assumptions`
checks the definitions and lemmas in `Structure/Limit/Power/SetoidCopower.v`
and `Construction/FunctorTensor.v`, including `functor_tensor`,
`SetoidCopower`, `CoendPairing` and `CopowerTensor`. They are closed under
the global context.

For preservation and creation of ends (#578), `make print-assumptions`
checks the records, definitions and lemmas in `Structure/End/Preservation.v`,
including `hom_PreservesEnd`, `hom_preserves_end` and `hom_coend_to_end`.
They are closed under the global context.

For natural transformations as an end (#577), `make print-assumptions`
checks the definitions and lemmas in `Structure/End/Nat.v`, including
`Nat_is_end`, `Nat_equalizer`, `Nat_YoE` and `Nat_yoneda`. These are
closed under the global context.

For existence of small ends (#576), `make print-assumptions` checks the
lemmas and definitions in `Structure/End/Existence.v`, including
`complete_has_ends`, `end_equalizes_iff` and `products_equalizers_has_ends`.
They are closed under the global context.

For ends and limits (#575), `make print-assumptions` checks the subdivision
and twisted-arrow constructions, the cone/wedge round trips and transport
of universal properties in `Structure/End/Presentation.v`, the three
presentations and `end_is_limit`, `end_is_twisted_limit`, `limit_is_end`
in `Structure/End/Limit.v`, `square_is_pullback` and `square_pullback`
in `Construction/Arrow/Squares.v`, and `transformation_end`,
`transformation_limit`, `transformation_limit_iso` and
`transformation_limit_component` in `Instance/Fun/TransformLimit.v`.
These are closed under the global context.

For Euclidean self-duality (#574), `make print-assumptions` checks the
field-parametric pairing, its laws, the form-preserving subcategory,
the forgetful and dual functors, and `orthogonal_riesz_iso` and
`orthogonal_riesz_dinatural` in `Instance/Euclid/Coordinates.v`. The
real specialization is accounted for under the standard-library reals
below, not in the closed gate.

For dinatural composition (#573), the gate checks the whiskering maps
and their `Proper` instances, the separation lemmas and their dual,
the alternating slots and path conditions, `odd_slide`, `odd_composite`,
the three-slot comparison, `diagonal_composite_natural` and its `Proper`
instance, the outside squares and many-variable composites, and the
walking-arrow counterexample
`endomorphism_colour` and `no_dinatural_composite`.

For dummy variables and extranatural transformations (#572), the gate
checks the strict factorization predicates and their comparisons, the
`Extranatural` class and `MultiNatural` alias, the component setoid and
natural slices, `extra_natural_product`, and the specializations to
ordinary and dinatural transformations with their respectfulness and
round trips. The dinatural case uses `dinatural_hom` and needs no
function extensionality.

For the canonical wedges (#570), the gate checks `eval_integrand`,
`eval_cowedge`, `eval_leg`, `eval_post`, `eval_post_respects`,
`eval_natural`, `identity_wedge` and both dinatural transformations
(`eval_dinatural` and `identity_dinatural`). The evaluation law uses
`coy_cowedge` at the identity functor on `Sets`.

For the diagonal of a natural transformation (#2243), the gate checks
`Transform_Dinatural`, its `Proper` instance, `dinat_id`, the identity
and composition component laws, and the hom and left-unitor witnesses
including the action on coend injections. The hexagon uses naturality
and bifunctoriality, without function extensionality.

For the topological modalities of Awodey §10.4 (#745), the gate checks
`interior_closure_iso` and both complement functors on the structured
categories of `pinterior_comonad` and `pclosure_monad`. Excluded middle
is a propositional **argument**, not a global axiom: it identifies each
predicate with its double complement and gives the open complement of
an algebra carrier. The binary union law `pclosure_join` uses the same
hypothesis. The interior laws, `pclosure_bot`, `pclosure_twice` and the
three-point obstruction `particular_no_covariant_iso` need none.

For Mac Lane §IV.6 Exercise 1, `make print-assumptions` checks
`Boolean_Closed`, `Powerset_Closed`, `Two_Closed`, `Two_predicates_Closed`,
the Boolean evaluation and transposes, and the quantifier derivation and
truth-set comparisons. `powerset_boolean_impl` takes propositional
excluded middle as an explicit argument to compare implication with
complement followed by union; neither the powerset exponential nor the
two-valued predicate example requires that argument.

For the powerset adjunctions of Mac Lane §IV.5, the same gate checks
`powerset_join_adjunction`, `powerset_meet_adjunction`,
`powerset_relative_adjunction` and `powerset_one_connectives` without any
membership decision. `subset_impl_complement_union`, `powerset_material_iso`
and `powerset_implication_adjunction` take only `∀ x, Q x ∨ ¬Q x` for the
fixed subset `Q`; `powerset_implication_decides` derives this disjunction
from the stated material adjunction. No global excluded middle is used.

Expected output: "Closed under the global context" for each, except
`ZX_Cat`, which lists the 3 `Phase` parameters above.  This is the
assumption set of these specific headline definitions only — it is not
a claim about every definition in the library.  Read it together with
the [Caveats](#caveats-what-closed-under-the-global-context-does-and-does-not-establish)
above: several of these definitions are class types or conditional
constructions that are axiom-free without yet being inhabited.

Issue #961 adds 70 explicit gate entries for the `Cat` pushout obstruction,
the restricted `StrictCat` mediator, augmented cone shapes and their
category isomorphisms. The exact names are the `Print Assumptions` lines
for `Category.Instance.Cat.Pushout`, `Category.Instance.StrictCat.Pushout`,
`Category.Construction.Cone.Shape`, and
`Category.Construction.Cone.Shape.Equivalence` in `Makefile`. All 70 report
“Closed under the global context”; this is an enumerated audit, not a claim
about every constant in those files.

Issue #862 adds 32 explicit assumption-gate entries from
`Structure/Pushout/Coproduct.v`: all source-declared definitions and lemmas,
including its local selected-coproduct field repackaging. The exact names
are the fully qualified `Print Assumptions` lines in `Makefile`; all 32 report
“Closed under the global context”.

For #766, `make print-assumptions` checks all 28 definitions and proofs in `Instance/Lambda/Closure.v` and all 8 in `Test/ProbeLambdaClosure766.v` (count `def` and `prf` entries in their `.glob` files). All report “Closed under the global context”. This does not extend to the entire Lambda development: on Rocq 9.3.0 `Print Assumptions` for `strong_normalization`, `Step_deterministic` and `normal_forms_unique` reports `proof_irrelevance`; the new witness and uniqueness proof are independent of those results.

For material collections and catalysis (#777), `make print-assumptions` checks the named public declarations and constructors of `Structure/Monoidal/Preorder/Catalysis.v` and `Instance/Materials.v` and the examples in `Test/ProbeMaterials777.v`. The free extension is unique at `≈`; the reaction order uses inhabited paths in `Prop` without choosing representatives. The non-closedness result concerns the specified `chemistry` generators. The exact qualified list is in `Makefile`.

For database schemas (#805), `make print-assumptions` checks the `Category.Construction.Schema.` block: the presentation and its projection, the column isomorphism, descent, the strict typing comma and instance category, construction and forgetful functor, object and morphism laws, automatic satisfaction, both employee schemas and their equation, counting and typing witnesses. All are closed under the global context.

In `Instance/Lambda/Step.v`, `make print-assumptions` checks `value_is_nf`
and `AppL_LAM`. Both are closed under the global context. Their earlier
induction proofs used `proof_irrelevance` and `eq_rect_eq`, respectively.
The direct proofs use `Value_irreducible` and `ST_AppL`. This does not
extend to `Step_deterministic`, which still uses `proof_irrelevance`.

For the equivalence between decidable preorders and Bool-categories (#786),
all 35 `Print Assumptions` queries in `Makefile` for `Construction/Enriched/Cat.v`,
`Instance/Preord.v`, `Construction/Enriched/Two/Equivalence.v` and
`Test/ProbeBoolEquivalence786.v` report “Closed under the global context”.
The general enriched functor setoid does not assume uniqueness of identity
proofs. The probe uses `UIP_dec` only at the finite object type `ParObj`.

For the coproduct tensor and the product examples (#490), the 46 `Print Assumptions`
queries in `Makefile` for `Structure/Monoidal/Cocartesian.v`,
`Instance/CartesianExamples.v`, `Instance/Top/Monoidal.v` and
`Test/ProbeCocartesian490.v` report “Closed under the global context”.
The `Top` product example is conditional on binary products; the `PTopCat`
example supplies them from `PTop_Cartesian` without a hypothesis.

For monoidal monotones and the oplax dual (#782), the 47 `Print Assumptions`
queries in `Makefile` for `Functor/Structure/Monoidal/Oplax.v`,
`Functor/Structure/Monoidal/Preorder.v` and `Test/ProbeMonoidalMonotone782.v`
report “Closed under the global context”.

For the arithmetic monoidal preorders (#775), the 17 `Print Assumptions`
queries in `Makefile` for `Instance/Nat/Monoidal.v`,
`Instance/Nat/Divisibility.v` and `Instance/Int/Monoidal.v` report “Closed
under the global context”. The integer file imports `ZArith` and
`Instance/Poset/Numeric.v` but uses only that file's closed `Z_PreOrder`.

## Stdlib axioms

The audited core definitions listed under [How to audit](#how-to-audit)
— the ones the `print-assumptions` make target checks — are "Closed
under the global context" and invoke none of the following stdlib
axioms:

- `proof_irrelevance`
- `functional_extensionality` (in any form)
- `propositional_extensionality`
- `JMeq_eq`
- `classic` (excluded middle)
- `dependent_choice`
- `unique_choice`

This freedom is scoped to those audited definitions; it is NOT a
library-wide guarantee.  Several concrete instance layers DO invoke
some of these stdlib axioms, and a `Print Assumptions` on a definition
that depends on them will report the axiom rather than "Closed under
the global context".  Known live uses:

- **`functional_extensionality_dep`** — the cartesian-closed /
  exponential structure on `Instance/Coq` depends on it (verify:
  `Print Assumptions Coq_Closed` lists
  `FunctionalExtensionality.functional_extensionality_dep`).  The
  `Instance/Lambda.*` development depends on it as well (verify:
  `Print Assumptions Category.Instance.Lambda.Lambda`).
  `Instance/Comp.v` also applies `functional_extensionality` /
  `functional_extensionality_dep` directly, and
  `Theory/Coq/Functor/Proofs.v` uses the `extensionality` tactic.
  **That dependence propagates into the variety development
  (`Instance/Variety.v` and its two satellites), and is the reason five
  named constants there plus one whole file are deliberately absent from
  `make print-assumptions`** — gating them would make the axiom audit
  report a stdlib axiom.  The five are `GroupVariety` and
  `GroupVariety_Bool` (`Instance/Variety.v`), which mention
  `Instance/Comp.v`'s `GroupEq`, itself `Defined` using the axiom in
  two of its naturality obligations; and `leibniz_action`,
  `action_extends_to_clone_leibniz` and `clone_act_subst_leibniz`
  (`Instance/Variety/Clone.v`), which are the
  Leibniz shadows of statements that ARE closed in their setoid form.
  The whole file is `Instance/Variety/GroupComparison.v`, all
  TWENTY-TWO of whose constants carry it — twelve `.glob` heads plus ten
  `Program` obligations, which a head census does not see.  Verify:
  `Print Assumptions Category.Instance.Variety.GroupVariety.` and
  `Print Assumptions Category.Instance.Variety.GroupComparison.GroupVariety_to_Grp.`
  The mechanism is `EqSignature`'s `lhs_natural`/`rhs_natural`
  (`Instance/Comp.v`), which demand a Leibniz equation
  between two `arity o → B` argument bundles that are only pointwise
  equal.  An earlier revision of this paragraph added that this is "a
  fact about equation DEPTH"; that is FALSE and is refuted by
  construction — `Instance/Variety.v`'s `InvInvEq`, the law
  `inv (inv x) = x` at depth 2 over the same `GroupOp`, is closed under
  the global context.  The criterion is the SHAPE of each argument
  bundle: reindexings `args ∘ φ` and constant bundles convert, bundles
  mixing a compound subterm with an `args` leaf do not, and every group
  axiom's `mul` node is of the mixed kind.  So the honest claim is that
  no `EqSignature GroupOp` CAPTURING THE GROUP LAWS is axiom-free by this
  route — a statement about that criterion and the routes tried, not a
  proof of impossibility.  Both sides are exhibited: `CommEq` /
  `CommMagmaVariety` (reindexing bundles) and `InvInvEq` /
  `InvInvVariety` (constant bundles, depth 2) are all closed and gated.
  Everything else in the development — `Variety` itself, its twelve
  satellites including the four `Variety_Forget` obligations, and the
  whole clone in setoid form including `action_extends_to_clone` — is
  closed and gated (46 constants).

  **`Instance/Variety/Free.v` (the free-algebra adjunction, #441) shows
  where the boundary actually falls, and it is not where one might
  guess.** The GENERAL theory there is axiom-free: `SVariety`,
  `tree_equiv`, `Free_Variety`, the universal property and the packaged
  `Free_Variety_adjunction` are all closed under the global context, 89
  constants gated in all (67 `.glob` heads plus 22 `Program`
  obligations) — 91 since #450, which added the field `soa_prop` to
  `SetoidOpAlgebra` and gates its projection and
  `Build_SetoidOpAlgebra`, both closed (measured by
  `grep -o 'Print Assumptions Category\.Instance\.Variety\.Free\.[A-Za-z0-9_]*' Makefile | sort -u | wc -l`,
  89 at the parent commit). The reason is that the equations enter that file ONLY
  through `EqSignature`'s `lhs_natural`/`rhs_natural`, and every
  construction there CONSUMES those fields rather than proving one — the
  `functional_extensionality_dep` above is the cost of BUILDING an
  `EqSignature`, not of using one. Exactly four constants there carry
  the axiom, all by instantiating at `GroupEq` or by construction:
  `SGroupVariety`, `FreeGroupOn`, `FreeGroup_adjunction` and
  `leibniz_soa` (whose whole point is the passage from a Leibniz algebra
  to a setoid one, where `soa_op_respects` at `eq_Setoid` IS what
  extensionality supplies). Those four are not gated. Verify:
  `Print Assumptions Category.Instance.Variety.Free.Free_Variety_adjunction.`
  (closed) against
  `Print Assumptions Category.Instance.Variety.Free.FreeGroup_adjunction.`
  (the axiom).  The four are unchanged by #450, whose two new variety
  files, `Instance/Variety/Limit.v` and `Instance/Variety/Colimit.v`,
  add 105 constants (32 and 73, enumerated by `Print Module` with the two
  record constructors), all closed and gated; instantiating any of them
  at `UA.GroupEq` would inherit the axiom from the building of that
  `EqSignature`, and none is named, the closed non-vacuity instances
  being at `CommEq`.
- **UIP / `Eqdep` (`inj_pair2`, `eq_rect_eq`)** — `Instance/Lambda.v`
  and its tactic support `Instance/Lambda/Ltac.v` rely on UIP for
  index types (injectivity of `existT` via `Coq.Logic.Eqdep`).
  `Instance/Shapes.v` likewise depends on `eq_rect_eq` (verify:
  `Print Assumptions Category.Instance.Shapes.Tries_Cartesian`).
  In `Instance/Sets/Operad.v`, `Print Assumptions` reports only
  `Eqdep.Eq_rect_eq.eq_rect_eq` for `SetsOperad`, `SetsOperad_types`,
  `SetsOperad_operations`, `SetsOperad_identity`, `SetsOperad_substitution`,
  `EndOperad_inclusion`, `EndOperad_is_SetsOperad_at` and
  `EndOperad_inclusion_map`. These specializations use `Eqdep.EqdepTheory.UIP`
  for lists of colours. The parametric construction `SetsOperad_with_UIP`,
  comparison `EndOperad_inclusion_with_UIP`, aritywise isomorphism
  `EndOperad_at_with_UIP` and obstruction `Sets_cast_forces_UIP` are closed.
  `CircAlgebra` and `CircAlgebra_decorated` in `Instance/Circuit/Algebra.v`, and `closed_circuit_example` and `ex6100_agrees_with_ex688` in `Instance/Circuit/Example6100.v`, inherit only `Eqdep.Eq_rect_eq.eq_rect_eq` through the concrete target `SetsOperad`. `CircAction` (including the substitution law itself), `CircAlgebra_with_UIP` with its explicit premise, `closed_circuit_assembly` and `exercise_6_88` report “Closed under the global context”.
- **The standard-library reals (`ClassicalDedekindReals.sig_forall_dec`,
  `ClassicalDedekindReals.sig_not_dec`,
  `FunctionalExtensionality.functional_extensionality_dep`)** —
  `Instance/Top/Interval.v` builds the unit interval `[0,1]` and the
  unit square out of `Coq.Reals`,
  `Instance/Top/FundamentalGroupoid.v` builds the fundamental groupoid
  on them, `Instance/Top/Presheaf.v` builds the real line `R_Top`
  and the presheaf of continuous real-valued functions on it, and
  `Instance/Top/ContinuousRing.v` builds the pointwise ring C(X) of
  continuous real-valued functions with its contravariant functor, and
  `Instance/Top/Homotopy.v` builds the homotopy relation over the
  interval, the homotopy categories `Toph`/`Toph_pointed` as
  hom-congruence quotients, and the pointed category `Top_pointed`,
  and `Instance/Top/LoopSpace.v` builds the two operations on loops at
  the unit of a topological group and derives the abelian fundamental
  group.  Three more arrived with the metric-space development:
  `Instance/Met.v` (metric spaces, isometries, the category `Met`, the
  complete full subcategory `CMet`), `Instance/Met/Extended.v`
  (extended metric spaces valued in `[0, ∞]`), and
  `Instance/Met/Completion.v` (the completion by Cauchy sequences and
  its universal arrow); and a fourth with #370,
  `Instance/Met/Uniform.v` (the uniformly continuous category `MetU`
  and the completion's two reflections).
  These are the only ten DEVELOPMENT files in the tree that import the
  reals (verify: `rg -l 'Coq.Reals' --glob '*.v' --glob '!Test/**' .`;
  the unrestricted form returns twelve, the other two being
  `Test/ProbeMet.v` and `Test/ProbeReflective370.v`, which import them
  to state their probes), and none declares an axiom of its own;
  CORRECTION (#370): this sentence said nine, and the unrestricted form
  ten, until `Instance/Met/Uniform.v` and its probe arrived.
  CORRECTION (#410): that `rg` now returns thirteen, and the
  unrestricted form sixteen, `Test/ProbeSolenoid410.v` being the third
  probe.  #410's `Instance/Top/Circle.v`, `Instance/Top/Solenoid.v` and
  `Instance/Top/Solenoid/Presentations.v`
  import the reals too, but only the standard library's CONSTRUCTIVE
  Cauchy reals (Reals/Cauchy), never its classical `R`, and inherit
  nothing: every one of their constants is closed and gated, and every
  constant of the three constructive modules they import is closed
  (the #410 paragraph of [How to audit](#how-to-audit) above).
  CORRECTION (#462): that `rg` now returns fourteen, and the
  unrestricted form eighteen, `Test/ProbeComponents462.v` being the
  fourth probe. CORRECTION (#685): the old pattern misses the `Stdlib`
  spelling. Counting registered files with a `Require` naming either
  `Coq.Reals.` or `Stdlib.Reals.` gives seventeen development files
  and five probes. `Instance/Top/Opens/RealLine.v` and `Counterexamples.v`
  bring the constructive-only total to six; `Instance/Top/Opens/Classical.v`
  also requires `ClassicalDedekindReals`, but not `Rdefinitions`.
  The fifth probe is `Test/ProbeOpens685.v`.
  CORRECTION (#574): the same count is now eighteen development files
  and six probes. `Instance/Euclid.v` and `Test/ProbeEuclid574.v` import
  `Stdlib.Reals.Rdefinitions` directly; `Instance/Euclid/Dinatural.v`
  uses the former. `Print Assumptions` on the named definitions, instances,
  lemmas, theorems and examples of these three files, including `real_field`,
  `euclidean_positive` and `euclid_riesz_dinatural`, reports exactly
  `ClassicalDedekindReals.sig_forall_dec` and
  `FunctionalExtensionality.functional_extensionality_dep` for each.
  The statements about ten classical imports below refer to the `Coq.Reals`
  spelling; counting both spellings gives eleven development files directly
  importing `Rdefinitions`.
  CORRECTION (#2058): the same `Require` count is now twenty-one
  development files (fourteen importing `Rdefinitions`) and six probes.
  CORRECTION (#799): the same count is now twenty-two development files
  and seven probes, with direct `Stdlib.Reals.Reals` imports in
  `Instance/Quantale/Cost.v` and `Test/ProbeQuantaleCost799.v`; the
  `Rdefinitions` count stays fourteen.
  CORRECTION (#759): the same count is now twenty-three development files
  and eight probes, with `Instance/Poset/Numeric.v` and
  `Test/ProbeNumeric759.v` importing `Stdlib.Reals.Rdefinitions`; the
  development `Rdefinitions` count is fifteen.
  CORRECTION (#774): the same count is now twenty-four development files
  and nine probes, with `Instance/Reals/Monoidal.v` and
  `Test/ProbeOrderedMonoid774.v` importing `Stdlib.Reals.Rdefinitions`;
  the development `Rdefinitions` count is sixteen.
  CORRECTION (#783): the same count is now twenty-five development files
  and ten probes, with `Instance/Poset/Numeric/Monoidal.v` and
  `Test/ProbeFloor783.v` importing `Stdlib.Reals.Rdefinitions`; the
  development `Rdefinitions` count is seventeen.
  CORRECTION (#781): the same count is now twenty-six development files
  and eleven probes, with `Instance/Cost.v` and `Test/ProbeCost781.v`
  importing `Stdlib.Reals.Reals`; the development `Rdefinitions` count
  stays seventeen.
  CORRECTION (#784): the same count is now twenty-seven development
  files, with `Instance/Cost/Bool.v` importing `Stdlib.Reals.Reals`; the
  probe count stays eleven and the development `Rdefinitions` count
  seventeen.
  CORRECTION (#787): the same count is now twenty-eight development files
  and twelve probes, with `Instance/Cost/Metric.v` and
  `Test/ProbeLawvere787.v` importing `Stdlib.Reals.Reals`; the
  development `Rdefinitions` count stays seventeen.
  CORRECTION (#794): the same count is now twenty-nine development files,
  with `Instance/Cost/Regions.v` importing `Stdlib.Reals.Reals`; the probe
  count stays twelve and the development `Rdefinitions` count seventeen.
  CORRECTION (#793): the same count is now thirty development files, with
  `Instance/Cost/BaseChange.v` importing `Stdlib.Reals.Reals`; the probe
  count stays twelve and the development `Rdefinitions` count seventeen.
  The direct imports are `Functor.v`, `Product.v` and `Homotopy.v` under
  `Instance/Top/FundamentalGroupoid/`; the satellite `Product/Large.v`
  inherits the same reals through them. `Print Assumptions` on each
  `def`, `prf` and `inst` entry of all four `.glob` files and that of
  `Test/ProbePi12058.v` gives 124 reports: 11 closed, 112 with the
  two-axiom ceiling, and one with three, including local helpers:

  - Closed: `ipoint_ext`, `ipoint`, `ipoint_proj`, `ipoint_respects`,
    `Pi1_pair_equiv`, `two_spaces`, `two_legs`, `binary_indexed`,
    `binary_comparison`, `indexed_binary`, `pi1_large_point_product`.
  - `Test/ProbePi12058.v`'s `Pi1_bool_not_equivalence` uses
    `sig_not_dec` as well as `sig_forall_dec` and
    `functional_extensionality_dep`, through `no_path_true_false`.
  - Every other entry, including `Pi1`, `Pi1_homotopy_iso`, `Pi1_Toph`,
    `Pi1_homotopy_equivalence`, the product comparisons and `Pi1_point`,
    uses exactly `sig_forall_dec` and `functional_extensionality_dep`.

  CORRECTION (#2059): `Instance/Top/FundamentalGroupoid/Group.v` imports
  the interval directly, and the classical standard-library reals transitively,
  without another direct real-number import. `Print Assumptions` on each of its 34 top-level `Definition`,
  `Lemma`, `Example`, and exported `Instance` declarations reports exactly
  `ClassicalDedekindReals.sig_forall_dec` and
  `FunctionalExtensionality.functional_extensionality_dep`, including
  `pi1_map`, `pi1_pmap`, `pi1_map_equivalence`, `pi1_Grp`, `Pi1_pointed`,
  `Pi1_hpointed`, the comparison, path isomorphism and inclusion naturality.
  The eight #2059 declarations appended to `Construction/Deloop/Functors.v`
  (`fmap_MonHom`, its four identity/composition/naturality lemmas,
  `fmap_MonHom_inverse`, `fmap_MonIso` and `fmap_conjugation`) are all closed under the global context. The Group.v
  declaration count is reproducible with `rg -c '^(Definition|Lemma|Example|#\[export\] Instance)' Instance/Top/FundamentalGroupoid/Group.v`.

  CORRECTION (#2060): `Instance/Top/SimplyConnected.v` imports the interval
  directly and the classical standard-library reals transitively. A `Print
  Assumptions` sweep of each `def`, `prf`, `inst`, `rec` and `proj` entry
  in its `.glob` gives 28 declarations: `SubsetRespects` is closed; 26 use
  exactly `ClassicalDedekindReals.sig_forall_dec` and
  `FunctionalExtensionality.functional_extensionality_dep`; and
  `Bool_Discrete_not_simply_connected` also uses
  `ClassicalDedekindReals.sig_not_dec`, inherited from the discrete-space
  no-path result. Thus the issue's statement that every constant carries
  exactly the first two axioms was too broad. The same sweep of
  `Structure/Groupoid/SimplyConnected.v` gives 16 declarations, all closed;
  its three `point_functor_obligation_*` constants, not listed by `.glob`,
  are also closed. Its imports contain no topology. The 13 swept declarations of
  `Test/ProbeSimplyConnected2060.v` split into four closed, eight with the
  two axioms, and `bool_loops_do_not_imply_connected` with all three.

  #462's `Instance/Top/Components/Paths.v` is the fourth file over the
  constructive Cauchy reals only, adding ConstructiveRcomplete, whose
  constants are closed as well (the #462 paragraph of
  [How to audit](#how-to-audit) above).  The ten
  above import the classical `R` under the `Coq.Reals` spelling
  (verify:
  `rg -l 'Coq.Reals.Rdefinitions' --glob '*.v' --glob '!Test/**' .`
  returns those ten, and the same command with `Coq.Reals.Cauchy` the
  three; CORRECTION (#462): four), and "the reals" in the rest of
  this section means the
  classical `R`.  What the ten inherit is the axiom set of the
  standard library's own construction of `R`.  The cost splits in two,
  and both
  halves are measured rather than estimated:

  - `π(X)` itself, its groupoid structure and the base-point
    corollary carry **two** axioms — `sig_forall_dec` and
    `functional_extensionality_dep` (verify:
    `Print Assumptions Category.Instance.Top.FundamentalGroupoid.FundamentalGroupoid`,
    and likewise for `fundamental_groupoid_is_groupoid` and
    `fundamental_group_basepoint_independent`).
  - The results that go through the least-upper-bound property
    (`Raxioms.completeness`) carry a **third**, `sig_not_dec`.
    `Print Assumptions` was run over every constant of both files,
    and this third axiom is carried by exactly **eight** of them, all
    in `Instance/Top/FundamentalGroupoid.v` and none in
    `Instance/Top/Interval.v`:

    | constant | role |
    |---|---|
    | `gval_endpoints` | the least-upper-bound argument itself |
    | `f_endpoints` | its endpoint corollary |
    | `interval_to_discrete_constant_dec` | the theorem they establish: every continuous map from `[0,1]` into a discrete space with decidable equality is constant |
    | `interval_to_discrete_constant` | that theorem at the two-point discrete space |
    | `no_path_true_false` | non-vacuity: the discrete witness |
    | `Bool_Discrete_not_pathconnected` | " |
    | `Bool_Discrete_pi_not_connected` | " |
    | `Bool_Discrete_loops_trivial` | " |

    Verify any of them with, e.g.,
    `Print Assumptions Category.Instance.Top.FundamentalGroupoid.interval_to_discrete_constant`.

  **The per-file split, measured per constant.**  Each constant of all
  three files of that development was measured individually — no class
  was inferred from a headline, and nothing was sampled.

  `Instance/Top/FundamentalGroupoid.v` has **113** constants: the 108
  recorded in its `.glob` file, together with the five Program
  obligations `FundamentalGroupoid_obligation_1` .. `_5` that the
  `Program Definition` of π(X) generates and that no `.glob` sweep
  sees.  They split

  | count | assumption set | which |
  |---|---|---|
  | 1 | closed under the global context | `bool_carriers_agree` |
  | 1 | `sig_forall_dec` only | `const_arrow_eval` |
  | 103 | the two | 98 glob-recorded constants and all five obligations |
  | 8 | the three | the table above |

  `Instance/Top/Interval.v` has **160** constants and no Program
  obligations.  They split

  | count | assumption set | which |
  |---|---|---|
  | 1 | closed under the global context | `rf_id` |
  | 34 | `sig_forall_dec` only | the 34 named below |
  | 125 | the two | all the rest |
  | 0 | the three | — |

  The 34 that carry `sig_forall_dec` alone, in full, are
  `BallSpace`, `ball_carrier`, `bdist`, `bdist_zero`, `bdist_sym`,
  `bdist_tri`, `ball_open`, `ball_respects`, `ball_proper`,
  `ball_union`, `bs_fst`, `bs_snd`, `BSprod_Object`, `BSprod_Setoid`,
  `BSprod_equiv`, `BSprod_equiv_Equivalence`, `BSprod_pt`, `hfun`,
  `Ipt`, `Ipt_Object`, `Ipt_Setoid`, `Ipt_equiv`,
  `Ipt_equiv_Equivalence`, `ipt_lo`, `ipt_hi`, `ival`, `ival_I_zero`,
  `ival_I_one`, `I_point`, `I_rev_eval`, `rf_zero`, `rf_rev`,
  `sq_pt_s` and `sq_pt_t`.

  `Instance/Top/Presheaf.v` has **54** constants: the 36 recorded in
  its `.glob` file together with the 18 Program obligations of its six
  `Program` definitions.  They split

  | count | assumption set | which |
  |---|---|---|
  | 33 | closed under the global context | the open-subspace machinery — `SubCar` through `sub_map`, the subspace-topology correspondence (`sub_ext_contained`, `sub_ext_recovers`, `sub_open_of_open`, `sub_ext_of_open`), `whole_open` and `OpenSub_whole_iso`, obligations included — and the setoid packaging of `R` (`R_equiv`, `R_equiv_Equivalence`, `R_Setoid`, `R_Object`), which names the type but computes nothing with it |
  | 21 | the two | everything that computes with `R`: `BS_R_zero`, `BS_R_sym`, `BS_R_tri`, `BS_R`, `R_Top`, `SectionsOb`, `ContinuousPresheaf`, `const_section`, `const_restrict`, `Maps_to_R`, `global_sections_iso`, obligations included |
  | 0 | `sig_forall_dec` alone, or the three | — |

  In particular nothing in the file goes through the least-upper-bound
  property, so `sig_not_dec` is not incurred, and the open-subspace
  topology (design note 1 of the file's header) is axiom-free — it is
  the 21 real-computing constants, not the subspace machinery, that
  price Mac Lane's example.

  `Instance/Top/ContinuousRing.v` has **38** constants: the 8 recorded
  in its `.glob` file (`ball_around`, `cr_plus`, `cr_mult`, `cr_neg`,
  `cr_const`, `CRingOb`, `CRing_precomp`, `ContinuousRingFunctor`)
  together with the 30 Program obligations of its seven `Program`
  definitions.  They split

  | count | assumption set | which |
  |---|---|---|
  | 0 | closed under the global context | — |
  | 36 | the two | everything whose proof computes with an `R`-valued map |
  | 2 | `sig_forall_dec` alone | `CRing_precomp_obligation_2`/`_4` — the zero- and one-preservation laws, pointwise reflexivity with no funext |
  | 0 | the three | — |

  Nothing goes through the least-upper-bound property; the continuity
  arguments are ball arithmetic with radius carried as data.

  `Instance/Top/Homotopy.v` has **77** constants: the 69 its `.glob`
  records as def/prf/proj/inst entries, the 4 record types it records
  as `rec` entries, and the 4 Program obligations of `Top_pointed`,
  which appear in no `.glob` entry of any kind (each measured
  directly under its fully qualified name).  They split

  | count | assumption set | which |
  |---|---|---|
  | 17 | closed under the global context | the entire `Top_pointed` spine — `PointedTop`, `PointedMap`, their four projections, `PointedMap_Setoid` with its `Equivalence`, `ptop_id`, `ptop_compose`, `ptop_compose_respects`, `Top_pointed` and its four obligations — plus `top_const`; pointed spaces mention no interval |
  | 60 | the two | everything the homotopy relation touches: the `Homotopy` record and its four congruence constructions, `homotopic`, `homotopy_congruence`, `Toph`, `TophProj`, the based family, `based_homotopic`, `based_homotopy_congruence`, `Toph_pointed`, the interval witnesses, and the homotopy-equivalence bridge through `interval_iso_point_in_Toph` |
  | 0 | `sig_forall_dec` alone, or the three | — |

  Nothing goes through the least-upper-bound property (the interval
  enters only as a parameter domain), so `sig_not_dec` is not
  incurred anywhere in the file.  Verify e.g. with
  `Print Assumptions Category.Instance.Top.Homotopy.Toph` (the two)
  and `Print Assumptions Category.Instance.Top.Homotopy.Top_pointed`
  (closed).

  `Instance/Top/LoopSpace.v` has **52** constants — the 16 `def`, 21
  `prf`, 13 `proj` and 2 `rec` entries of its `.glob` — and no Program
  obligations, the file using no `Program` at all.  They split

  | count | assumption set | which |
  |---|---|---|
  | 23 | closed under the global context | the entire abstract spine: the records `HTopMonoid` and `TopGroup` with all thirteen of their projections, `open_of_nbhds`, the pointwise-product machinery (`mult_fun`, `mult_fun_proper`, `mult_setoid_map`, `mult_open`, `mult_arrow`, `mult_arrow_eval`) and `tg_inv_nbhd` |
  | 27 | the two | everything that touches a loop or the real line: `loop_mult` with its endpoint lemmas and `loop_mult_eval`, `loop_mult_respects`, the two strict unit laws, `loop_interchange`, `loops_eckmann_hilton` and the three conclusions read off it (`loop_mult_concat_agree`, `loop_mult_comm`, `loop_mult_assoc`), `loop_concat_comm` (a separate `eh_g_comm` instantiation), `pi1_topgroup_abelian`, `pi1_TopGroup_abelian`, the two `eq_refl` unfoldings `pi1_mon_op_is_concat`/`pi1_mon_unit_is_const`, and the reals witness `R_ball_open`, `R_plus_cont`, `R_opp_cont`, `R_TopMonoid`, `R_TopGroup`, its three `eq_refl` acceptance tests, `R_loop_mult_eval` and `pi1_R_abelian` |
  | 2 | `sig_forall_dec` alone | `R_plus_proper` and `R_opp_proper` — respectfulness at `R`'s setoid, which names the type without computing with it |
  | 0 | the three | — |

  The 23 closed constants are worth reading off rather than passing
  over: a topological monoid, its continuity certificate and the
  pointwise product of two arrows into it mention no interval, so the
  whole abstract layer of the development is axiom-free and only the
  loop layer pays.  That is the same split `Instance/Top/Homotopy.v`
  shows, where `Top_pointed` is closed and `Toph` is not.

  Nothing goes through the least-upper-bound property — the interval
  enters only as a parameter domain and the reals witness is ball
  arithmetic with the radius carried as data — so `sig_not_dec` is not
  incurred anywhere in the file.  Verify the headline with
  `Print Assumptions Category.Instance.Top.LoopSpace.pi1_topgroup_abelian`
  (the two) and the abstract layer with
  `Print Assumptions Category.Instance.Top.LoopSpace.mult_arrow`
  (closed).

  `Instance/Roster.v` (the roster index) re-exports six constants that
  carry axioms, all ALIASES of constants already priced above: its four
  `roster_Toph*` entries inherit `Instance/Top/Homotopy.v`'s two reals
  axioms, and its two `roster_Group_variety*` entries inherit
  `Instance/Comp.v`'s `functional_extensionality_dep` (spent in
  `GroupEq`'s naturality alone — `Algs` and `GroupOp` themselves are
  closed).  Every other constant of Roster.v and every constant of
  `Instance/Field.v` is closed under the global context; the six
  exceptions are segregated at the ends of their sections in the file.

  An earlier edition of this section said the remaining constants of
  each file carried "exactly the two"; for the 34 above and for
  `const_arrow_eval` that is false.  The direction of the error was to
  over-report the cost, so nothing that rested on it was unsound, but
  it was a figure inferred rather than measured and it is corrected
  here.

  The purely categorical part of that development, the base-point
  independence theorem for connected groupoids in
  `Structure/Groupoid/Basepoint.v`, imports no reals: all **27** of its
  constants report "Closed under the global context" (verify:
  `Print Assumptions Category.Structure.Groupoid.Basepoint.connected_vertex_moniso`),
  and because they do, that file *is* wired into the
  `print-assumptions` make target, alongside its `Structure/Groupoid`
  siblings.  The ten files that import the reals are not (nine until
  #370, CORRECTION (#370) as above; CORRECTION (#410): the ten that
  import the classical `R`, the three #410 files that import only the
  constructive Cauchy reals being in the gate; CORRECTION (#462): and
  #462's `Instance/Top/Components/Paths.v`, the fourth): that target
  permits only the three ZX `Phase` parameters, and the instance-layer
  stdlib axioms listed in this section are documented here instead,
  exactly as the `Instance/Coq` and `Instance/Lambda` entries above
  are.

### The metric-space development, measured per constant

`Instance/Met.v`, `Instance/Met/Extended.v` and
`Instance/Met/Completion.v` were audited constant by constant rather
than sampled, and the split is worth recording because it locates the
cost precisely, in four tiers rather than three: mentioning the *type*
`R` is free; using any real constant, operation or ordering costs
`sig_forall_dec`; *proving* with the standard library's real lemmas
adds `functional_extensionality_dep`; and only the least-upper-bound
property (`R_complete`) adds `sig_not_dec`.  (Measured directly:
`Definition t : Type := R` is Closed, while `Definition t : R := 0`,
`x <= y` and `x + y` each carry `sig_forall_dec` alone — so it is the
*proofs*, not the arithmetic, that buy the second axiom.)

- **`Instance/Met.v`** — 63 constants: 2 report "Closed under the
  global context" (`R_Setoid`, `Nat_Setoid`), 32 carry
  `sig_forall_dec` alone, 27 carry `sig_forall_dec` with
  `functional_extensionality_dep`, and **exactly two carry
  `sig_not_dec`** — `R_Metric_MComplete` and `R_CMet`, which are the
  two that call `R_complete`.  (Verified independently over all 54
  `.glob`-visible constants: exactly two `sig_not_dec`, exactly two
  Closed.  The remaining nine of the 63 are the RECORD PROJECTIONS —
  `met_carrier`, `dist`, `dist_proper`, `dist_refl`, `dist_separates`,
  `dist_sym`, `dist_triangle`, `isometry_map`, `isometry_dist` — and NOT
  `Program` obligations, which are excluded from these counts
  altogether: there are nine of those across the three files, eight in
  `Instance/Met.v` and one in `Instance/Met/Completion.v`, and all of
  them fall in the one- or two-axiom buckets with no `sig_not_dec`.  So
  "184 constants" is the count under that convention rather than
  literally every constant.)
- **`Instance/Met/Extended.v`** — 55 constants: 5 Closed (`RFin_inj`,
  `RFin_neq_RInf`, `Rinf_finite_dec`, `Rinf_plus_RInf_l`,
  `bool_setoid_object`), 43 `sig_forall_dec` alone, 7 with
  `functional_extensionality_dep`.  **No constant carries
  `sig_not_dec`** — the extended-metric layer never touches
  completeness.
- **`Instance/Met/Completion.v`** — 66 constants: 9 `sig_forall_dec`
  alone, 16 with `functional_extensionality_dep`, and 41 with all
  three.  The headline artifacts — `Completion`,
  `Completion_MComplete`, `eta`, `ext`, both universal-arrow
  encodings, `completion_unique` and `cdist` — all carry the full
  three-axiom set, which is expected: the completion's distance *is*
  `R_complete` applied to a Cauchy sequence of reals.
- **`Instance/Met/Uniform.v`** (#370, audited the same way) — 55
  constants, every one `Print Module` lists with the record constructor
  `Build_UMap` and the `Program` obligations, none closed: 28 carry
  `sig_forall_dec` alone (the vocabulary `UCont` and `UMap`, the
  category `MetU` and its obligations, the complete spaces
  `CompleteSpacesU`/`CMetU`, `iso_umap`, `Met_to_MetU` with its
  obligations, `Met_to_MetU_obj` and `Met_to_MetU_Faithful`, and
  `umap_MConverges`); 3 add `functional_extensionality_dep`
  (`const_umap`, `Met_to_MetU_not_Full` and `ureal_below_all_zero`,
  through `lra`, a one-line `lra` proof of `0 < 1` carrying that pair,
  and through `Harmonic`); and 24 carry all three, everything from
  `uext_seq` on, the completion's distance being `R_complete`'s limit:
  `uext` and its lemmas, `CMet_Reflective_in_MetU`,
  `CMet_Reflective_in_Met`, their adjunctions and readbacks, and the
  non-vacuity lemma `completionU_unit_Harmonic_not_iso`.  Measured by
  `Print Assumptions` on each fully qualified name; no fourth axiom
  appears.  Even `UCont` pays `sig_forall_dec`: measured alone, the
  order `Rlt` and the literal `0%R` each carry it while `R` is closed,
  the second of the four tiers this section opens with.

None of the four is wired into the `print-assumptions` gate (CORRECTION
(#370): "the three" until `Instance/Met/Uniform.v` arrived), and that
is deliberate rather than an oversight: that target fails on **any**
reported axiom other than the three documented ZX `Phase` parameters
(see the `unexpected=` filter in the `Makefile`), so a reals-based
development cannot be audited by it (CORRECTION (#410): a development
over the classical `R`; #410's three files over the constructive
Cauchy reals carry no axiom and are audited by it; CORRECTION (#462):
so does #462's `Instance/Top/Components/Paths.v`, the fourth).  None of the six
pre-existing reals files is in the gate either, for the same reason.  The
measurement above is what stands in its place.

Corrections to earlier readings of two entries:

- An earlier audit said `proof_irrelevance` was invoked nowhere in the
  compiled library. Since #799, `Instance/Quantale/Cost.v` invokes it in
  `cost_ext` to identify nonnegativity proofs; the per-declaration audit
  above records its propagation. The `Instance/Rel.v` occurrences remain
  inside a comment block, and `Print Assumptions Category.Instance.Rel.Rel`
  still reports "Closed under the global context".
- `Instance/Sets/Par.v` previously used `extensionality` only in two
  aborted currying proofs. Those sketches have been removed; the counterexamples
  `to_from_impossible` and `from_to_impossible` need no extensionality.

So if you `Require Import` and build on these instance layers — or on
files from `Coq.Logic.*` more generally — those axioms become part of
your development's assumption set.  The point is that the audited core
definitions above stay free of them; the library as a whole does not.

## Adding new axioms

The design intent is to keep the audited core definitions free of
`Axiom`/`Parameter` declarations apart from the ZX `Phase`
parameters (the bare phase type, zero, and addition above).  If you
add a new `Axiom` or `Parameter` in a contribution:

1. Document it in this file under a clearly-marked new heading.
2. Justify why it's acceptable (e.g. "interface to user-supplied
   semantic primitive") or why it can't be eliminated.
3. Add a corresponding `Print Assumptions` invocation to the
   `print-assumptions` make target so the addition shows up in audit
   output.

## Note: the former version-conditional obligation

`Structure/UniversalProperty/Universal/Arrow.v` (in
`UniversalArrowIsUniversalProperty`) once carried a single obligation
discharged only by a version-conditional tactic, with a trailing
`admit` reached on Coq versions below 8.16.  That obligation is now
proven directly, so the file contains no proof hole on any supported
version; `Print Assumptions UniversalArrowIsUniversalProperty` reports
"Closed under the global context".  The module remains an orphan — no
other file in the library depends on it — so it stands outside the
audited core in any case.
