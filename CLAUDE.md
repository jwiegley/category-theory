# CLAUDE.md

This codebase is a comprehensive formalization of category theory in Coq/Rocq. It contains 1629 proof files (the `_CoqProject` build set — 1633 `.v` files exist on disk, the difference being three unbuilt probes under `doc/plan/books/probes/` plus the unregistered `Structure/Limit/Preservation/Shapes.v`; the previous figures of 563/566 were long stale, and the stated reason was incomplete as well as the numbers) with over 170,000 lines implementing core categorical concepts with zero axioms in the core theory — spanning the classical canon from categories, functors, and adjunctions through monadicity, the adjoint functor theorems, enriched and higher structures (bicategories, pseudo double categories), Lawvere theories, multicategories and operads, and elementary topos theory.

"Zero axioms in the core theory" is narrower than it sounds, and doc/AXIOMS.md is the authority for exactly how narrow. Two separate facts hold. First, the only `Axiom`/`Parameter` declarations anywhere in the library are the three `Phase` parameters of the ZX-calculus instance, all in `Instance/ZX.v`. Second, `Print Assumptions` reports "Closed under the global context" for an ENUMERATED list of headline definitions, audited by `make print-assumptions`. That second fact is *not* a claim about every definition in the library — doc/AXIOMS.md says so in terms — and no directory-wide certification of `Theory/`, `Structure/`, or `Construction/` has been run. The concrete instance layers (`Instance/`, `Theory/Coq/`) do use stdlib axioms, enumerated there. Separately, many of the advanced flagship theorems are proven *parametrically* — as axiom-free conditionals over an abstract structure — and only some are instantiated by a concrete in-tree model; doc/INHABITATION.md records which.

## Commands

### Building the Library

```bash
# Build the working tree with the locked Rocq 9.3.0 toolchain
nix develop --no-update-lock-file --command make

# Build and check the default package (category-theory_9_3)
nix build

# Clean build artifacts
make clean
make fullclean  # removes Makefile.coq as well

# Install library
make install

# List potential proof issues (informational), then enforce the proof budget
make todo
make admitted-check

# Guard the preamble's file counts against _CoqProject and the tree
make claude-md-counts-check

# Guard doc/INDEX.md's five section headings (an Edit has eaten one twice)
make index-check
```

### Single File Development

```bash
# Compile a single file
coqc -R . Category Theory/Category.v

# Interactive development (in coqide/vscoq)
# Ensure _CoqProject is loaded with: -R . Category
```

### Proof Development Patterns

The library uses custom tactics in `Lib/Tactics.v`:
- `cat` - standard simplification for category proofs
- `cat_simpl` - more aggressive simplification with program obligations
- `proper` - for proving morphism respectfulness
- `equivalence` - for proving equivalence relations

## Architecture

### Core Abstraction Hierarchy

The library implements category theory through **setoid-based morphisms** where morphisms form equivalence classes rather than using strict equality. This fundamental design choice cascades through the entire architecture:

```
Category (homsets are setoids with ≈ equivalence)
    ↓
Functor (preserves equivalence, not just equality)
    ↓
Natural Transformation (naturality respects ≈)
    ↓
Adjunction/Monad/Kan Extension
```

### Universe Polymorphism Strategy

The library uses three universe parameters `{o h p}` throughout:
- `o` - objects universe level
- `h` - hom-sets universe level
- `p` - proof/proposition universe level
- Constraint: `h <= p` ensures morphism proofs can reference morphisms

This allows categories of categories at any level without universe inconsistencies.

The concrete algebraic categories are the exception that has to be written out by hand. Their object records carry `PropEquiv` (`Lib/Setoid/Propositional.v`), the property that the carrier's `≈` is logically a `Prop`-valued relation, because a `Prop`-valued relation on a carrier is carrier-sized where a `Type`-valued one is one universe up — the arithmetic the adjoint functor theorems turn on. The sort of `Prop` then contributes `Set+1` to each record, which would give the category built on it a third, redundant universe, so `CMon`, `Ab`, `Rig`, `Ring`, `Rg` and `Grp` are pinned BY HAND to `Category@{u p p}`, and the records' three universes read `(auxiliary, carrier, proof)` rather than `(carrier, proof, auxiliary)`. Annotations that give the three slots distinct levels must be permuted to match; all-equal ones such as `@{Set Set Set}` are unaffected. The setoid variety is the counter-case: since #450 `Instance/Variety/Free.v`'s `SetoidOpAlgebra` carries `PropEquiv` too (the field `soa_prop`), and it needs NO hand pin — measured by `About`, `SetoidAlgs` keeps its seven universes and its `Category@{u1 u2 u2}` shape and gains only the bound `Set < u1`. The authoritative statement of why any of this is needed is the size note in the header of `Structure/Complete.v`, which is where a disagreement between documents is to be resolved.

### Duality Architecture

**Key insight**: Duality is built into definitions so `C^op^op = C` by reflexivity.

This requires symmetric laws in core definitions:
- `comp_assoc` AND `comp_assoc_sym` in Category
- `naturality` AND `naturality_sym` in Natural transformations

Benefits:
- Comonads are one line: `Definition Comonad := @Monad (C^op) (M^op)`
- Dual proofs are often automatic
- No code duplication for dual concepts

### Proof Obligation Management

The library uses Coq's Program mechanism extensively:
1. Definitions use `Program Instance` to defer proof obligations
2. `Obligation Tactic := cat_simpl` automates most proofs
3. Remaining obligations proven with specific tactics
4. This separates mathematical content from proof details

### Instance Resolution Strategy

Categories are discovered through:
1. Type classes for concepts (Category, Functor, etc.)
2. `Existing Instance` for conditional instances
3. Notation-driven inference with category hints
4. Explicit category parameters when inference fails

Example: `f ∘[C] g` specifies category C when needed.

## Key Files and Concepts

The per-development index of the library's headline developments lives in
**doc/INDEX.md**: one bullet per landed development (`make index-check` prints the count),
each stating what was delivered, at what strength (`eq_refl`, `≈`, `Cat`
against `StrictCat`), what was measured and by what criterion, and what was
NOT delivered. It was this file's "Key Files and Concepts" section until
2026-09-09 and every bullet is unchanged. Any `.v` header, commit message,
plan document or issue checkbox written before that date that refers to the
CLAUDE.md Key Files index, to a bullet or figure in it ("the CLAUDE.md
bullet", what "CLAUDE.md records" or "carries"), or to a count of
occurrences in CLAUDE.md, means the entry or the count in doc/INDEX.md.

On 2026-10-22 (#1376) the six documents of the former `docs/` directory
(AUTOMATION.md, AXIOMS.md, INDEX.md, INHABITATION.md, NOTATION.md and
SIZE.md) were moved into `doc/`, the repository's one documentation
directory. A reference to `docs/X` in anything written before this move (a
record, a commit message, an issue body or checkbox) means `doc/X`, and the
tree's live references now say `doc/X` even where they describe the past.

Rules of use:
- Before editing a file, grep its basename in doc/INDEX.md (some bullets
  spell paths relative to their section) and read its bullet if it has one:
  it records the strength of every claim and the traps already met (universe
  pins, `Qed`-opaque donors, notation shadowing, false-passing probes).
  About a third of the `.v` files head a bullet of their own (just over 300
  of 926 on 2026-09-09, counting distinct bold heads), so absence is not a
  signal.
- New work appends ONE bullet to doc/INDEX.md under the heading its sibling
  developments already sit under. The index's sections are thematic, not
  per-directory (`Structure/Topos.v` sits under Theory Core), and `Solver/`,
  `Tools/`, `Lib/` and `Test/` have no section there. An `Edit` that inserts
  a bullet has twice eaten the heading after it, so check BOTH
  `grep -c '^- \*\*' doc/INDEX.md` and `grep -c '^## ' doc/INDEX.md`
  before and after; `make index-check` (run by lefthook and CI) fails if the
  five headings are not all present in order. The map below changes only
  when a new directory or family of files appears.
- Every figure in a bullet is a measurement with its criterion stated
  (which files, which pattern, which command); a number that cannot be
  re-measured from the sentence does not go in. Corrections are recorded in
  place as corrections ("an earlier revision said X; measured Y"), never
  silently.
- Cite files and constructs, never line numbers (`File.v:N`, `:N`, "line
  N"): they drift; the tree was swept of them on 2026-09-17. Name the
  definition, instance, field, flag, notation or header essay you mean, and
  the reader can grep for it however the file has since moved.

The map — where the headline developments live; the bullets carry the
detail. A directory followed by an asterisk stands for all the files under
it, and a root file followed by a parenthesised "+" glob names the file
together with its satellites. The headings below group the map by directory;
they are not the index's sections. Every file in `_CoqProject` is reachable
from an exact path or a glob below.

### Theory Core (`Theory/`, `Natural/`, `Functor/`, `Adjunction/`, `Monad/`, `Comonad/`)
- `Theory/Category.v`, `Theory/Functor.v`, `Theory/Natural/Transformation.v` (+ `Theory/Natural/Transformation/Arrows.v`), `Natural/Transformation/*` (monoidal, strong and applicative-functor transformations, the opposite of a transformation), `Theory/Isomorphism.v`, `Theory/Morphisms.v` (+ `Theory/Morphisms/*`): setoid-based categories and functors (Full/Faithful closure and reflection), natural transformations in the componentwise and arrows-only presentations, the monic/epic calculus and the discipline of deriving duals through `C^op`.
- `Theory/Shapes.v`, `Theory/Diagram.v` (+ `Theory/Diagram/Examples.v`), `Construction/PreorderReflection.v` (+ `Construction/PreorderReflection/*`): functors out of the walking shapes, diagrams as quiver homomorphisms with path-general commutativity, the universal thin quotient, its adjunction and quiver reachability.
- `Theory/Adjunction.v` and `Adjunction/*`: hom-set and unit/counit adjunctions; conjugates, mates and adjoint squares (`Adjunction/Conjugate.v`, `Adjunction/Square.v`, `Adjunction/Map.v`, `Adjunction/Choice.v`), adjunctions with a parameter (`Adjunction/Parameter.v`), composition (`Adjunction/Compose.v`), RAPL/LAPC (`Adjunction/Continuity.v`), additivity (`Adjunction/Additive.v`), Paré's splitting criterion (`Adjunction/Pare.v`), adjoints on the right (`Adjunction/Right.v`), determination by counits (`Adjunction/Determination.v`), representability (`Adjunction/Representability.v`), fullness and faithfulness by unit and counit (`Adjunction/Fullness.v`, `Adjunction/FullFaithful.v`), invertibility of the unit or counit from any isomorphism of the composite with the identity (`Adjunction/IsoIdentity.v`), left-adjoint-left-inverses (`Adjunction/LeftInverse.v`; the same notion with the left adjoint as the parameter is `Structure/SlicedInverse.v`'s `RightAdjointRightInverse`), the adjoints of the diagonal (`Adjunction/Diagonal/*`), the formal adjoint criteria via comma projection limits and colimits (`Adjunction/Formal.v`), formal criteria for universal arrows and representability (`Adjunction/Representability/Formal.v`), GAFT and SAFT (`Adjunction/GAFT.v`, `Adjunction/SAFT.v`, `Adjunction/GAFT/*`, `Adjunction/SAFT/*`; the solution-set resizing vocabulary is `Adjunction/GAFT/Resize.v`, and `Adjunction/SAFT/*` holds the bridge from well-poweredness to SAFT's subobject index, the refutation of SAFT's covering datum at the identity of `Sets`, and Mac Lane's special initial-object theorem (`Adjunction/SAFT/InitialObject.v`, the initial object as the intersection of all subobjects of the cogenerator product, with its unconditional witnesses at two thin categories in `Adjunction/SAFT/InitialObject/Examples.v`); `Adjunction/SAFT/Characterization.v` is the special adjoint functor theorem as a characterization over the book's hypotheses with no covering datum (the monos lemma for comma categories, Mac Lane's Corollary `SAFT_wellpowered_iff` over completeness, a cogenerating family and well-poweredness, and his Theorem 2 `SAFT_iff` over wide pullbacks of subobjects), with the satellites `Adjunction/SAFT/Characterization/Cover.v` (the covering datum over the product of the arrows out of `d`, proved, and the theorem through `GAFT`), `Adjunction/SAFT/Characterization/Corollaries.v` (representability of continuous `Sets`-valued functors, and cocompleteness) and `Adjunction/SAFT/Characterization/Examples.v` (the witnesses at `Sets` under `Untruncate`, at `Subsets` and at `Indiscrete`)), unitalization (`Adjunction/Unitalization.v`), enveloping algebras (`Adjunction/Enveloping.v`), the cokernel-pair/equalizer adjunction (`Adjunction/CokernelPair.v`).
- `Instance/Adj.v` (+ `Instance/Adj/*`), `Instance/Adjoints.v`: the category of adjunctions with conjugate pairs as arrows, its two forgetful functors, and the bicategory of categories, adjunctions and conjugate pairs.
- `Theory/Monad.v`, `Monad/*`, `Comonad/*`: monads, strength, Kleisli and Eilenberg–Moore resolutions and their limits, monadicity (Beck's precise and crude forms), comparisons of two resolutions of a monad with Mac Lane's §VI.7 Lemma (`Monad/Comparison/Resolution.v`), the category of resolutions with the Kleisli one initial and the Eilenberg–Moore one terminal (`Monad/Resolution.v`), Dubuc lifting, graded and commutative monads, transformers, morphisms of monads and the category of monads on a category, with the functor θ* each morphism induces between Eilenberg–Moore categories and the category's equivalence with the monoids of the endofunctor category (`Monad/Morphism.v` and `Monad/Morphism/*`); comonads by duality with the co-Kleisli and coalgebra API.
- `Theory/Kan/Extension.v`, `Theory/Kan/Assembly.v`, `Structure/Limit/Kan/Pointwise.v`, `Structure/Limit/Kan/Existence.v`, `Structure/Limit/Kan/FullyFaithful.v`, `Instance/Sets/Kan.v` (+ `Instance/Sets/Kan/*`: images of subsets, covariant representables and the missing-point obstruction for discrete categories): Kan extensions, local-to-global assembly, pointwise existence from (co)completeness, invertible pointwise Kan units and counits along fully faithful functors (with Ulmer’s weaker counit criterion), the adjoint triple over `Sets` and Yoneda compatibility.
- `Functor/Hom.v`, `Functor/Hom/Yoneda.v` (+ `Functor/Hom/Yoneda/*`), `Functor/Representable.v` (+ `Functor/Representable/Functorial.v`, `Functor/Representable/Additive.v`), `Functor/Hom/Induced.v`, `Functor/Hom/Limit.v`, `Functor/Hom/Continuous.v`, `Functor/Hom/Transfer.v`, `Functor/Construction/Postcompose.v`, `Functor/Bifunctor/Partial.v`, `Functor/Product/Fixed.v`: Yoneda as an isomorphism of bifunctors, representably isomorphic objects, functoriality of representations, the Ab-valued hom functors `HomAb`/`CoHomAb` with the additive upgrade of a representation (`watt_ab_iso`), hom-functors preserving limits, the transfer lemma, bifunctors from partial functors, the fixed-factor product.
- `Theory/Universal/Element.v` (+ `Theory/Universal/Element/*`), `Theory/Universal/Arrow.v` (+ `Theory/Universal/Arrow/*`), `Theory/Density.v`, `Construction/Elements/Kan.v`: universal elements and arrows in both variances with their worked examples and weak universal arrows (`Theory/Universal/Weak.v`), every set-valued functor as a colimit of representables, Kan's coyoneda form.
- `Theory/Category/Raw.v`, `Theory/Category/Semi.v`, `Theory/Naturality.v`, `Theory/Concrete/Morphisms.v`, `Theory/Concrete/Classes.v`: the law-free `RawCategory` data, semigroupoids, the `Naturality` type class that computes a family's naturality statement from its type, underlying injections and surjections in a concrete category and the morphism classes they form. Only `Theory/Concrete/Classes.v` heads a bullet of its own in the index.
- `Theory/Equivalence.v` (+ `Theory/Equivalence/*`), `Theory/Skeleton.v` (+ `Theory/Skeleton/Separation.v`), `Construction/Subcategory/Dense.v`: equivalences (FF+ESO, adjoint, strict), their composition, symmetric monoidal equivalences with the chosen quasi-inverse made symmetric monoidal (`Functor/Structure/Monoidal/Equivalence.v`), and transport of limits, colimits, pullbacks, terminal objects, adjunctions and monoidal structure; skeletons; iso-dense full subcategories are reflective.
- `Theory/Bicategory.v` (+ `Theory/Bicategory/*`), `Theory/TwoCategory.v`, `Instance/Cat/TwoCategory.v`, `Theory/DoubleCategory.v` (+ `Theory/DoubleCategory/Companion.v`), `Construction/Sq.v`, `Construction/Cospan/Double.v`, `Instance/Cat/Bicategory.v` (+ `Instance/Cat/Bicategory/*`): bicategories, pseudofunctors, lax transformations, modifications, adjunctions and mates; strict 2-categories in the globular and arrows-only presentations; pseudo double categories with companions and conjoints.
- `Theory/Algebra/Rig.v` (+ `Theory/Algebra/Rig/Connections.v`, `Theory/Algebra/Rig/Quantale.v`, `Theory/Algebra/Rig/Matrix.v`, `Theory/Algebra/Rig/Zmod.v`, `Theory/Algebra/Rig/MonoidObject.v`, `Theory/Algebra/Rig/Polynomial.v` for sparse polynomial and Laurent rigs), `Theory/Algebra/Monoid.v` (+ `Theory/Algebra/Monoid/*`), `Theory/Algebra/Semigroup.v`, `Theory/Algebra/Group/Hom.v`, `Theory/Category/Monoid.v`, `Theory/OGraph.v`, `Theory/EckmannHilton.v`, `Theory/Centre.v`: rigs and rings, internal monoids and groups with their categories and finite products, internal semigroups with their category, categories as monoids in O-graphs, Eckmann–Hilton over a bare setoid, the centre of a category.
- `Theory/Algebra/Bimonoid.v`: bicommutative bimonoids, their homomorphisms and opposite duality.
- `Theory/Algebra/Comonoid.v` (+ `Theory/Algebra/Comonoid/*`), `Theory/Algebra/CommutativeMonoid.v`, `Theory/Algebra/CommutativeComonoid.v`, `Theory/Algebra/Frobenius.v`, `Theory/Algebra/CommutativeFrobenius.v`, `Theory/Algebra/SpecialCommutativeFrobenius.v`, `Theory/Algebra.v`: internal comonoids with their homomorphisms and tensor comonoids, commutative monoids and comonoids, Frobenius algebras through the special commutative ones, and categorified high-school algebra in a bicartesian closed category. None heads a bullet of its own in the index.
- `Theory/Metacategory.v`, `Theory/Metacategory/*`: arrows-only metacategories, the elementary theory ETAC with the duality principle.
- `Theory/Lawvere.v` (+ `Theory/Lawvere/*`), `Theory/Multicategory.v` (+ `Theory/Multicategory/*`, including `Theory/Multicategory/Algebra/Coloured.v` for algebras with varying carriers): Lawvere theories, models and the PROP bridge; symmetric multicategories, operads and their algebras, and the free coloured operad (`Theory/Multicategory/Free.v`) with its context-free grammar presentation (`Instance/Grammar.v`).
- `Theory/Concrete.v`, `Theory/Connected/Components.v`, `Theory/Size.v`, `Theory/Sieve.v`, `Theory/WeaklyInitial.v` (+ `Theory/WeaklyInitial/*`): concrete categories, π₀ and connected components, size vocabulary, sieves, Freyd's initial-object construction.
- `Functor/Structure/Monoidal.v` (+ `Functor/Structure/Monoidal/*`, including the oplax dual in `Oplax.v` and the monoidal monotones of preorders in `Preorder.v`), `Functor/Structure/Cartesian.v` (+ `Functor/Structure/Cartesian/Closed.v`), `Functor/Structure/Terminal.v`, `Functor/Structure/Constant.v`, `Functor/Applicative.v`, `Functor/Traversable.v` (+ `Functor/Traversable/Product.v`), `Functor/Strong.v` (+ `Functor/Strong/Product.v`), `Functor/Bifunctor.v`, `Functor/Diagonal.v`, `Functor/Opposite.v`, `Functor/Product.v` (+ `Functor/Product/Internal.v`), `Functor/Coproduct.v`, `Functor/Construction/Product.v` (+ `Functor/Construction/Product/*`), `Functor/Hom/Internal.v`, `Functor/Twist.v`: the functor-structure layer the `Theory/Coq/*` results are built on — lax, strict and braided monoidal functors (`MonoidalFunctor`/`LaxMonoidalFunctor` are `Functor/Structure/Monoidal.v`), cartesian, terminal and constant functors, applicative, traversable and strong functors, the diagonal, opposite, product, coproduct and internal-hom functors, twisting a functor by a family of isomorphisms. Of this family, `Functor/Structure/Additive.v`, `Functor/Structure/Exact.v` and, under `Functor/Structure/Monoidal/`, `Oplax.v`, `Preorder.v`, `Equivalence.v` and `MonoidTransport.v` head or co-head bullets in the index.
- `Functor/Structure/Additive.v`: additivity of a functor between Ab-categories characterized by preservation of binary biproducts, products, or coproducts.
- `Functor/Structure/Exact.v` (+ `Functor/Structure/Exact/*`): preservation of finite limits and colimits, with the direct-sum, kernel, cokernel and sequence criteria for functors between abelian categories.

### Structures (`Structure/`)
- `Structure/Terminal.v`, `Structure/Initial.v`, `Structure/ZeroObject.v`, `Structure/Cartesian.v` (+ `Structure/Cartesian/*`, among them the product of categories as a cartesian category), `Structure/Cocartesian.v`, `Structure/Cartesian/Closed.v` (+ `Structure/Cartesian/Closed/*`), `Structure/BiCCC.v` (+ `Structure/BiCCC/Strict.v`), `Structure/UniversalProperty.v` (+ `Structure/UniversalProperty/*`): terminal and initial objects with uniqueness in three strengths, products, exponentials with the currying adjunction, naturality of the exponential laws, internal composition and self-enrichment, strict initiality, universal properties.
- `Structure/Bicartesian.v`, `Structure/Distributive.v`, `Structure/Discrete.v`, `Structure/Constant.v`, `Structure/Span.v`: bicartesian and distributive categories, the discreteness property (its reconstruction theorem is `Instance/Discrete/Reconstruct.v`), constants as global elements, spans as `Roof`-shaped diagrams. None heads a bullet of its own in the index.
- `Structure/Limit.v` (+ `Structure/Limit/*`), `Structure/Cone.v` (+ `Structure/Cone/*`: constant cones, cones as natural transformations out of the diagonal), `Structure/Complete.v` (+ `Structure/Complete/Freyd.v`, Freyd's collapse: a small complete category with decidable hom-setoids is thin): limits and colimits — weak (co)limits and (co)products (`Structure/Limit/Weak.v`), cone-level preservation, reflection and creation (`Structure/Limit/Preservation.v`, `Structure/Limit/Creation.v`; reflection over shapes and classes of shapes, by conservative functors and of coequalizers, `Structure/Limit/Reflection.v`), essential uniqueness with legs (`Structure/Limit/Unique.v`), limits from products and equalizers (`Structure/Limit/FromProducts.v`), finite index categories and finite limits (`Structure/Limit/Finite.v`), finite colimit generators, self-dual discrete shapes and the colimit of a zigzag by three pushouts (`Structure/Colimit/Finite.v`, `Structure/Colimit/Shapes.v`, `Structure/Colimit/Zigzag.v`), limits by evaluation at an initial index and initiality from a restricted identity cone (`Structure/Limit/Initial.v`), indexed products and coproducts, finite products, powers and copowers (`Structure/Limit/Product.v`, `Structure/Limit/Coproduct.v`, `Structure/Limit/Product/Finite.v`, `Structure/Limit/Power.v`, `Structure/Limit/Power/*`, `Structure/Limit/Indexed/Hom.v`), constant diagrams over connected shapes (`Structure/Limit/Constant.v`), limits over coproducts of shapes (`Structure/Limit/Components.v`), weighted limits (`Structure/Limit/Weighted.v`).
- `Structure/Pushout/Coproduct.v`: pushouts over an initial object and binary coproducts are equivalent at a single pair, with the terminal/pullback dual and leg-preserving comparison isomorphisms.
- `Structure/Pullback.v` (+ `Structure/Pullback/*`, among them wide pullbacks from completeness, `Structure/Pullback/Wide/Complete.v`), `Structure/Pushout.v` (+ `Structure/Pushout/Split.v`, `Structure/Pushout/Iso.v`, `Structure/Pushout/Pasting.v`), `Structure/Equalizer.v` (+ `Structure/Equalizer/*`), `Structure/Coequalizer.v` (+ `Structure/Coequalizer/*`), `Structure/SlicedInverse.v` (+ `Structure/SlicedInverse/Strict.v`): the finite-limit generators and their interdefinability, wide variants (the first inhabitant of `HasWideCoequalizers` being `Instance/Top/Quotient.v`'s, at `Top`), split and reflexive coequalizers, and Mac Lane's Proposition V.9.1 with its dual — equalizers and coequalizers lifted along a faithful functor from sliced right-adjoint-right-inverses (the record `RightAdjointRightInverse`) and sliced left-adjoint-right-inverses, with faithfulness shown necessary.
- `Structure/Monoidal.v` (+ `Structure/Monoidal/*`, including the symmetric coproduct tensor in `Structure/Monoidal/Cocartesian.v`), `Structure/Premonoidal.v` (+ `Structure/Premonoidal/*`), `Structure/Binoidal.v` (+ `Structure/Binoidal/Central.v`): monoidal, braided, symmetric, strict and weak symmetric monoidal preorders with skeletal comparison and the closed case with its tensor-hom adjunction, join preservation and residual composition (`Structure/Monoidal/Preorder.v`, `Structure/Monoidal/Preorder/*`, including the catalysis derivation in `Catalysis.v` and the ordered-commutative-monoid recipe in `OrderedMonoid.v`, instantiated at the additive reals in `Instance/Reals/Monoidal.v`; the general symmetric-monoidal composition is `Structure/Monoidal/Closed/Composition.v`), closed monoidal (`Structure/Monoidal/Closed.v`) and star-autonomous categories, the dual-object self-adjunction, compact closure with internal hom, uniqueness of duals and natural double dual (`Structure/Monoidal/CompactClosed/Properties.v`), the Drinfeld centre, copy/discard and Markov categories with Fox's theorem, premonoidal and Freyd categories. `Structure/Closed.v` is an Eilenberg–Kelly stub: its `Class Closed` is commented out and only `Curry` and `Flip` are live.
- `Structure/Quantale.v` (+ `Structure/Quantale/*`), `Instance/Quantale/*`: the first unital commutative quantale class, the base for Seven Sketches §2.5.3 matrix calculus (`Structure/Quantale/Matrix.v`, `Mat` with the Boolean comparison to `Rel` in `Instance/Quantale/BoolMatrix.v`), with arbitrary chosen joins and pointwise products; the Hausdorff distance between subsets of a V-category (`Structure/Quantale/Hausdorff.v`, its Boolean reading `Instance/Quantale/BoolHausdorff.v` and the regions of `Instance/Cost/Regions.v`); the skeletal Boolean and extended-real Cost examples. `Structure/Quantale/Cartesian.v` characterizes meet quantales on cartesian closed preorders; `Instance/Quantale/Props.v` distinguishes the unconditional order laws from strict equality under propositional extensionality. Boolean completeness needs informative weak excluded middle; the concrete Cost model inherits standard real axioms and proof irrelevance, as recorded in `doc/AXIOMS.md`.
- `Structure/Ring.v`, `Structure/Lattice.v` (+ `Structure/Lattice/*`: the order, universe lift and thin category of a bounded setoid lattice, and the construction of all meets from all joins or conversely in the same preorder), `Structure/Frame.v` (the complete Heyting algebra criterion and its implication), `Structure/BooleanAlgebra.v` (+ `Structure/BooleanAlgebra/Closed.v`: Boolean algebras, their complements and their exponentials), `Structure/HeytingAlgebra.v` (+ `Structure/HeytingAlgebra/*`: implication, the correspondence with thin bicartesian closed categories, and co-Heyting subtraction), `Structure/Monoid.v`, `Structure/Group.v` (+ `Structure/Group/*`): internal semirings, rings and lattices, monoid and group objects and their functor-of-points characterisation.
- `Structure/AbCategory.v`, `Structure/Preadditive.v` (+ `Structure/Preadditive/ZeroObject.v`), `Structure/Semiadditive.v`, `Structure/Additive.v` (+ `Structure/Additive/FromSemiadditive.v`), `Structure/Biproduct.v` (+ `Structure/Biproduct/*`), `Structure/Kernel.v` (+ `Structure/Kernel/*`), `Structure/Abelian.v` (+ `Structure/Abelian/*`, including direct sums of short exact sequences in `Structure/Abelian/Exact/Biproduct.v`, base change of short exact sequences in `Structure/Abelian/Pullback.v` and its stability proof in `Structure/Abelian/Pullback/Stability.v`, Mac Lane’s member calculus in `Structure/Abelian/Member.v`, the short five lemma and five lemma in `Structure/Abelian/FiveLemma.v` with their four-column chases in `Structure/Abelian/FiveLemma/Four.v`, the snake lemma in `Structure/Abelian/Snake.v` with its connecting natural transformation on the arrow category of short exact sequences, and the nine lemma and the exact sequence of a composite in `Structure/Abelian/NineLemma.v` and `Structure/Abelian/Composite.v`), `Structure/Bicartesian/Matrix.v`: the additive spine from Ab-enrichment through biproducts and kernels to abelian categories, with the matrix calculus from coproducts to products.
- `Structure/Factorization.v` (+ `Structure/Factorization/StrongEpi.v`), `Structure/Regular.v` (+ `Structure/Regular/Factorization.v`), `Theory/Orthogonality.v`: orthogonal factorization systems, strong epis, regular categories with the image factorization. `Structure/Topos/Factorization.v` proves regularity and epi-mono factorization for elementary toposes; `Instance/Sets/Factorization.v` and `Instance/FinSet/Factorization.v` give the concrete comparisons.
- `Structure/Topos.v` (+ `Structure/Topos/*`), `Structure/SubobjectClassifier.v` (+ `Structure/SubobjectClassifier/Natural.v`), `Theory/Subobject.v` (+ `Theory/Subobject/*`: the subobject presheaf, and the subobject lattice — meets by pullback, joins by image, wide intersections — and the disjointness of coproduct injections in a category with a zero object), `Structure/Projective.v` (projective and injective objects), `Structure/Generator.v` (+ `Structure/Generator/*`), `Structure/WellPowered.v` (+ `Structure/WellPowered/*`: well-powered and co-well-powered categories, the intersection of every class of subobjects in a well-powered complete category, and a category that is not well-powered; the witnesses at `Sets` (at the pin only under `Untruncate`, otherwise one universe up), `Grp` (one universe up only, not at the pin), `RMod R` (well-powered and co-well-powered one universe up, at the pin only under `Untruncate`), `FinSet` and the powerset lattices are the `WellPowered.v` satellites of those `Instance/` directories), `Theory/Sheaf.v` (+ `Theory/Sheaf/Category.v`): subobjects and well-poweredness, classifiers, elementary toposes with power objects and their finite colimits, Grothendieck toposes as left-exact localizations of presheaves (`Structure/Topos/Grothendieck.v`), and sheaves.
- `Structure/Dagger.v` (+ `Structure/Dagger/Unitary.v`), `Structure/Groupoid.v` (+ `Structure/Groupoid/*`), `Construction/Groupoid.v` (+ `Construction/Groupoid/Core.v`), `Construction/Fractions.v` (+ `Construction/Fractions/*`), `Structure/Thin.v` (+ `Structure/Thin/Monad.v`, `Structure/Thin/Closed.v`: constructing exponentials by two-way transposition): dagger categories, groupoids as a property with the connected-groupoid structure theorem, the core construction `Groupoid C` (the maximal subgroupoid), thin categories, their opposing-arrow isomorphism correspondence and monoidal-preorder readings, with the monads and comonads on them, every one idempotent.
- `Structure/Coend.v`, `Structure/End.v` (+ `Structure/End/*`: functoriality of ends and coends in the integrand, the parameter theorem and its coend dual, and creation by restriction to a discrete parameter category under the premises in doc/INDEX.md, ends as limits and conversely, using `Construction/Subdivision.v` and `Construction/TwistedArrow.v`; natural transformations as a limit in `Instance/Fun/TransformLimit.v`, squares as a pullback in `Construction/Arrow/Squares.v`), `Structure/Wedge.v` (+ `Structure/Wedge/Examples.v`: evaluation and the identity family), `Theory/Coend/*`, `Theory/Dinatural.v` (+ `Theory/Dinatural/*`: diagonals of natural transformations, their hom and profunctor examples, dummy variables and extranatural transformations, `Theory/Dinatural/Composition.v` and `Theory/Dinatural/Composition/*` for whiskering, separation of arguments, alternating paths and the counterexample to composition), `Theory/Profunctor.v` (+ `Theory/Profunctor/Adjunction.v`, `Construction/Profunctor/*`), `Construction/Day.v`, `Construction/FunctorTensor.v`: the (co)end calculus, ninja Yoneda, abstract Fubini and interchange (`Structure/End/Fubini.v`) with recovery of the concrete `Sets` comparison (`Theory/Coend/Fubini/Recovery.v`), profunctors, Day convolution and the tensor product of functors.

### Constructions (`Construction/`)
- `Construction/Opposite.v` (+ `Construction/Opposite/Monoidal.v`), `Construction/Product.v` (+ `Construction/Product/*`), `Construction/Coproduct.v` (+ `Construction/Coproduct/Indexed.v`), `Instance/Cat/Opposite.v`, `Instance/Cat/Coproduct.v`, `Instance/Cat/Pullback.v`: duality as a functor, products and set-indexed products and coproducts of categories with their limits, fibre products.
- `Construction/Cone/Shape.v` (+ `Construction/Cone/Shape/Equivalence.v`): freely adjoined initial and terminal vertices, cone/cocone extension and extraction, and the category-level comparison with the comma presentation; `Instance/Cat/Pushout.v` refutes general pushouts for this tree’s natural-isomorphism `Cat`, and `Instance/StrictCat/Pushout.v` gives the restricted strict endpoint-span witness.
- `Construction/Collage.v` (Bénabou’s collage of a set-valued functor and the representability criterion), `Construction/Comma.v` (+ `Construction/Comma/*`), `Construction/Slice.v` (+ `Construction/Slice/*`), `Construction/Arrow.v` (+ `Construction/Arrow/*`), `Construction/Ses.v` (+ `Construction/Ses/Ladder.v`), `Construction/Cylinder.v` (+ `Construction/Cylinder/Arrow.v`): comma categories (functoriality, Huq's correspondence, the commuting diagram, discrete-hom special cases), slices with the projection adjunctions and base change, the arrow category and its limits, the additive category of short exact sequences, the cylinder.
- `Construction/Graph/Labelled.v`, `Instance/Circuit.v` (+ `Instance/Circuit/*`, the decoration functor, marked circuits, the cospan operad algebra and Example 6.100): edge-labelled quivers and component-labelled circuits, including the bridge circuit.
- `Construction/Free.v`, `Construction/Free/Quiver.v` (+ `Construction/Free/Quiver/*`), `Construction/Schema.v` (finite database presentations, typed instances and automatic satisfaction), `Construction/Free/Groupoid.v`, `Construction/Free/TwoFunctors.v`, `Construction/FreeAb.v`, `Construction/FreeMonoidal.v` (+ `Construction/FreeMonoidal/*`), `Construction/PROP.v` (+ `Construction/PROP/*`, including the empty-signature free PROP as finite bijections (`Construction/PROP/Instance/Empty.v`, `Instance/FinSet/Bij.v`), acyclic port graphs in `Construction/PROP/PortGraph.v` and PROP functors and `PROPCat` in `Construction/PROP/Functor.v`), `Construction/ColouredPROP.v` (+ `Construction/ColouredPROP/*`), `Construction/Funny.v` (+ `Construction/Funny/*`): free categories on quivers with the worked identifications, presented categories, free groupoids, the free Ab-category on a category, the free monoidal category with coherence, free and coloured PROPs, including the presented special commutative Frobenius PROP's symmetric monoidal equivalence with finite cospans (`Construction/PROP/Frobenius/*`), and the funny tensor.
- `Construction/Additive/Completion.v` (+ `Construction/Additive/Completion/*`): finite tuples and typed matrices, the additive extension of a functor by finite biproducts, and the comparison with the matrix category of a ring.
- `Construction/Deloop.v` (+ `Construction/Deloop/*`), `Construction/Elements.v` (+ `Construction/Elements/*`), `Construction/Karoubi.v` (+ `Construction/Karoubi/Universal.v`), `Construction/Quotient.v`, `Construction/Cayley.v`, `Construction/Lift.v`: delooping and the monoid dictionary, categories of elements with discrete lifting and restriction pullbacks (`Construction/Elements/DiscreteFibration.v`, `Endpoint.v`, `Pullback.v`), Karoubi envelopes, hom-congruence quotients, the Cayley representation of a category (no bullet of its own in the index), and a category re-read at higher universe levels, the lift #477's absolute (co)limit predicates use for their downward closure (it heads part of #477's bullet in the index).
- `Construction/Subcategory.v` (+ `Construction/Subcategory/*`), `Construction/Reflective.v` (+ `Construction/Reflective/*`), `Construction/Localization.v` (+ `Construction/Localization/Universal.v`): subcategories, reflective subcategories and idempotent monads, limit creation by reflective inclusions, fixed points of adjunctions, orthogonal localization.
- `Construction/Grothendieck.v` (+ `Construction/Grothendieck/*`), `Theory/Displayed.v`, `Theory/Fibration.v`, `Construction/Displayed/*`, `Construction/Indexed.v`: displayed categories, fibrations, the Grothendieck construction and its round trip with indexed categories.
- `Construction/FAlg.v`, `Construction/FCoalg.v`, `Construction/Chain.v`, `Theory/Lambek.v`, `Theory/Recursion.v`, `Theory/Adamek.v` (+ `Theory/Adamek/Corollaries.v`): F-(co)algebras, Lambek's lemma, cata/anamorphisms, Adámek's theorem.
- `Construction/Enriched.v` (+ `Construction/Enriched/*`): enriched categories, functors, transformations and adjunctions (`Construction/Enriched/Adjunction.v`, including the Sets and Galois comparisons); change of base along a lax monoidal functor (`Construction/Enriched/BaseChange.v`, applied from Cost to Bool in `Instance/Cost/BaseChange.v`); enrichment over Sets, the walking arrow (decidable preorders via an isomorphism in `Sets`, `Construction/Enriched/Two.v`, and an equivalence of categories with `VCat` at the walking arrow, `Construction/Enriched/Cat.v` and `Construction/Enriched/Two/Equivalence.v`) and Ab; closed symmetric monoidal preorders enriched in themselves, with cartesian and Sets comparisons (`Construction/Enriched/Self.v`).
- `Construction/Span/Category.v`, `Construction/Cospan/*`, `Construction/DecoratedCospan.v` (+ `Construction/DecoratedCospan/*`): the span and cospan categories, braided and symmetric monoidal structure on cospans, corelations (`Construction/Cospan/Corelation.v`), special commutative Frobenius algebras (`Construction/Cospan/SCFA.v`), the hypergraph instance `Cospan_Hypergraph` (`Construction/Cospan/HypergraphInstance.v`), Fong's decorated cospans with their monoidal, braided, symmetric and hypergraph structure, and the black-boxing functor (`Construction/Cospan/BlackBox.v`). The decorated coherence laws follow from symmetric lax monoidality for the canonical data (`Construction/DecoratedCospan/Decoration.v` and `Construction/DecoratedCospan/Hypergraph.v`); `Test/ProbeDecoratedCospan872.v` supplies two finite examples.

### Concrete Instances (`Instance/`)
- Sets and types: `Instance/Sets.v` (+ `Instance/Sets/*`: colimits by generators (`Instance/Sets/Colimit/Formula.v`), the symmetric lax monoidal power-set functor (`Instance/Sets/Powerset/Monoidal.v`), the operad of sets (`Instance/Sets/Operad.v`, with the concrete list UIP assumption documented in `doc/AXIOMS.md`), products, complete and cocomplete, the cone-set limit, inverse limits, quotients, coequalizers, pullbacks, epimorphisms as coequalizers of their kernel pairs (`Instance/Sets/Effective.v`), pushouts, cokernel pairs, powersets, classifiers, topos, Karoubi, streams, pointed sets, cogenerators (`Instance/Sets/Cogenerator.v`: small ones under `Untruncate` or `IEM`, a large one unconditionally) and the special initial-object theorem at `Sets^op` unconditionally and at `Sets` under those hypotheses (`Instance/Sets/SpecialInitial.v`), and propositional setoids — `Instance/Sets/Propositional.v` transports `PropEquiv` through products, indexed products and limits and declares `LocallyPropositional`, and `Instance/Sets/Propositional/Full.v` cuts out their full subcategory `PropSets`, reflective in `Sets` by the truncation of ≈), `Instance/Coq.v` (+ `Instance/Coq/*`), `Instance/Ens.v`, `Instance/EnsV.v`, `Instance/FinSet.v` (+ `Instance/FinSet/*`), `Instance/Powerset.v` (+ `Instance/Powerset/*`, including the exponentials from the quantifier adjunctions in `Instance/Powerset/Closed.v`, the diagonal and implication adjunctions in `Instance/Powerset/Boolean.v`, and the complete Heyting algebra in `Instance/Powerset/Heyting.v`), `Instance/Discrete.v` (+ `Instance/Discrete/Reconstruct.v`, `Instance/Discrete/Pushout.v`, `Instance/Discrete/Monoidal.v`), `Instance/Indiscrete.v`.
- Algebra: `Instance/Grp.v` (+ `Instance/Grp/*`), `Instance/Ab.v` (+ `Instance/Ab/*`, including `Instance/Ab/Finite/*` on finite abelian groups and `Instance/Ab/Free/*` on the full subcategory of free abelian groups), `Instance/CMon.v` (+ `Instance/CMon/*`, including the symmetric tensor with natural-number unit in `Instance/CMon/Tensor.v` and `Instance/CMon/Monoidal.v`), `Instance/Mon/*`, `Instance/Monoid/Translation.v`, `Instance/Smgrp.v` (+ `Instance/Smgrp/*`: Mac Lane §VI.4, the free semigroup on words, the word monad W and the monadicity of semigroups over Set), `Instance/Mod.v` (+ `Instance/Mod/*`, among them Watt's theorem in Mac Lane's contravariant text form with no hypothesis beyond the book's (`Instance/Mod/Watts/Unconditional.v`, through the general adjoint functor theorem), and Mac Lane's special-adjoint-functor-theorem route, the text form under `Untruncate` and the covariant Exercise 3 under `Untruncate` and a cogenerator hypothesis (`Instance/Mod/Watts.v`)), `Instance/Module/Coend.v` (+ `Instance/Module/Coend/*`: the balanced tensor product and the free module as coends), `Instance/Rng.v` (+ `Instance/Rng/*`), `Instance/Rg.v`, `Instance/Field.v` (+ `Instance/Field/Frac.v`), `Instance/FdVect.v` (+ `Instance/FdVect/*`), `Instance/Euclid.v` (+ `Instance/Euclid/*`: Euclidean spaces, isometries and the Riesz dinatural), `Instance/Vect/*`, `Instance/Materials.v` (finite multisets and their reaction preorder), `Instance/Matr.v` (+ `Instance/Matr/*`, including the row-vector matrix PROP in `Instance/Matr/PROP.v` and `Instance/Matr/PROP/Examples.v`), `Instance/Mat/Bimonoid.v` (the bimonoid on one wire), `Instance/Mat/Underlying.v` (row vectors and monoid transport), `Instance/Lie.v`, `Instance/InnerProduct/Galois.v`, `Instance/Rep.v`: groups, abelian groups, monoids, semigroups, modules, rings, fields, vector spaces, matrices, Lie algebras and representations, each with the constructions the bullets record (quotients and isomorphism theorems, free objects and their adjunctions, tensors and tensor-hom, limits and colimits, Galois connections).
- Order: `Instance/Bool.v` (Boolean algebras and their homomorphisms, with the full powerset example in `Instance/Powerset/BooleanAlgebra.v`), `Instance/Proset.v` (+ `Instance/Proset/*`), `Instance/Pos.v` (+ `Instance/Pos/*`: the discrete-poset adjunction and the forgetful functor not monadic, Awodey §10.3, and the complete-preorder adjoint criteria with explicit join/meet formulas and binary preservation (`Instance/Pos/AFT.v`, `Instance/Pos/AFT/*`)), `Instance/Ord.v` (+ `Instance/Ord/Poset.v`), `Instance/Preord.v` (decidable preorders, with a fully faithful functor to `Ord`), `Instance/Poset.v` (+ `Instance/Poset/*`: finite chains and non-crossing adjunctions on total orders in `Instance/Poset/Chain.v`, the free preorder on a relation in `Instance/Poset/RelClosure.v`, meet and join calculus, binary preservation and generative effects, `Instance/Poset/Divisibility.v`: divisibility on the naturals, with gcd and lcm as meet and join, and `Instance/Poset/Numeric.v`: the integers and the classical reals as ordered carriers, with inclusion and floor as monoidal monotones in `Instance/Poset/Numeric/Monoidal.v`), `Instance/Nat/*` (addition and multiplication as two monoidal structures on (ℕ, ≤), and multiplication but not addition on divisibility), `Instance/Int/Monoidal.v` (multiplication is not monoidal for (ℤ, ≤)), `Instance/Three.v` (+ `Instance/Three/Monoidal.v`: the chain no < maybe < yes under min), `Instance/Two.v` (+ `Instance/Two/*`, including cartesian closure of the walking arrow and of discrete families of truth values, and the walking arrow’s finite coproducts and Boolean operations), `Instance/Ordinal.v`, `Instance/Omega.v`, `Instance/Simplex.v`, `Instance/SimplicialComplex.v` (+ `Instance/SimplicialComplex/*`: abstract simplicial complexes and simplicial maps, finite bounds over setoids, image and closure, fixed-vertex lattice operations, and finite and order-complex examples), `Instance/SupLat.v` (+ `Instance/SupLat/*`: complete join-semilattices and sup-preserving maps as the Eilenberg–Moore category of the covariant power-set monad, which is `Instance/Sets/Powerset/Monad.v`, with the free/forgetful adjunction, the monadicity of the forgetful functor, the free ones and `Prop`, and the theorem that a complete semilattice with a decidable ≈ and two distinct comparable points yields informative weak excluded middle, with its converse at the chain false < true on `bool` (`bool_SupLat`, a complete semilattice given that hypothesis; `Prop`, classically also a two-element chain, is one with no hypothesis)).
- Topology and metric spaces: `Instance/Top.v` (+ `Instance/Top/*`, among them the finite case of Stone–Čech with the refutations of its adjoint-functor-theorem routes, `Instance/Top/StoneCech.v` and `Instance/Top/StoneCech/Refutations.v`, and the Prop-valued spaces `PTopCat` of `Instance/Top/Prop.v` with the subspace and quotient topologies over them as sliced adjoint inverses, `Instance/Top/Subspace.v`, their formable readings over the Type-valued `Top` being `Instance/Top/Subspace/TypeValued.v`, and `PTopCat` complete and cocomplete at every shape universe at or below its points and refuted above them under informative excluded middle, `Instance/Top/Complete.v` and `Instance/Top/Cocomplete.v` with their satellites, and the collapse X/A as a wide coequalizer with the category of pairs and its quotient functor left adjoint into pointed spaces, `Instance/Top/Quotient.v` and `Instance/Top/Quotient/Pairs.v`, and the separation axioms T0, T1 and T2 over `PTopCat` with their largest separated quotients, and Hausdorff spaces complete, cocomplete and reflective with the reflector also by the general adjoint functor theorem, the regular-Hausdorff rung of Mac Lane's §V.9 Exercise 4 and an inclusion with no right adjoint, `Instance/Top/Separation.v` and `Instance/Top/Hausdorff.v`, their formable reading over the Type-valued `Top` being `Instance/Top/Hausdorff/TypeValued.v`, and the circle R/Z over the standard library's constructive Cauchy reals with the p-adic solenoid as the limit of the tower of circles under the p-fold map, in the Type-valued `Top` and in `PTopCat`, its topology characterised by its universal property, with the circle group's tower, the p-adic integers as the fibre over the base point and the p-fold map a covering in both categories of spaces, `Instance/Top/Circle.v`, `Instance/Top/Solenoid.v` and `Instance/Top/Solenoid/Presentations.v`, and the functorial fundamental groupoid with its homotopy invariance and arbitrary-index product preservation (`Instance/Top/FundamentalGroupoid/*`), and the connected components of locally connected spaces left adjoint to the discrete space and without a left adjoint of their own, with the path components as the colimit functor after the endpoint evaluations, `Instance/Top/Components.v` and `Instance/Top/Components/Paths.v`, and the frame of opens, including the real-line and interval counterexamples to Boolean logic, `Instance/Top/Opens.v` and `Instance/Top/Opens/*`), `Instance/Met.v` (+ `Instance/Met/*`). Outside `Test/`, thirty `_CoqProject` files directly require stdlib reals (count `Require` lines naming `Coq.Reals.` or `Stdlib.Reals.` by distinct file). Seventeen import `Rdefinitions` for the classical `R`, the fifteenth being `Instance/Poset/Numeric.v` (#759), the sixteenth `Instance/Reals/Monoidal.v` (#774) and the seventeenth `Instance/Poset/Numeric/Monoidal.v` (#783); the other fourteen are nine named in the `Instance/Top/FundamentalGroupoid.v` bullet of doc/INDEX.md, the tenth, `Instance/Met/Uniform.v`, in its correction, the eleventh, `Instance/Euclid.v`, in the Euclidean self-duality entry, and the three `Instance/Top/FundamentalGroupoid/*` files in the functor entry (#2058). Six import only `Reals.Cauchy` among reals modules: `Instance/Top/Circle.v`, `Instance/Top/Solenoid.v`, `Instance/Top/Solenoid/Presentations.v`, `Instance/Top/Components/Paths.v`, `Instance/Top/Opens/RealLine.v` and `Instance/Top/Opens/Counterexamples.v`. Of the remaining seven, `Instance/Top/Opens/Classical.v` uses the same Cauchy reals but also imports `ClassicalDedekindReals` for `sig_forall_dec`, and `Instance/Quantale/Cost.v`, `Instance/Cost.v`, `Instance/Cost/Bool.v`, `Instance/Cost/Metric.v`, `Instance/Cost/Regions.v` and `Instance/Cost/BaseChange.v` import `Stdlib.Reals.Reals` for the extended-real Cost quantale, for Cost as a monoidal preorder with its opposite (#781), for the monoidal monotones between Bool and Cost (#784), for Lawvere metric spaces as categories enriched in Cost (#787), for the distance between regions (#794) and for the preorders of a Lawvere metric space (#793). Earlier totals were ten before the constructive examples, thirteen before #462, fourteen before #685, seventeen before #574, eighteen before #2058, twenty-one before #799, twenty-two before #759, twenty-three before #774, twenty-four before #783, twenty-five before #781, twenty-six before #784, twenty-seven before #787, twenty-eight before #794, and twenty-nine before #793. `Instance/Top.v` itself is not among them; `Instance/Roster.v`, `Instance/Top/Wedge.v` and `Instance/Top/Quotient/Pairs.v` reach the classical ones through `Instance/Top/Homotopy.v`; since #2058, `Instance/Top/FundamentalGroupoid/Product.v` and `Instance/Top/FundamentalGroupoid/Homotopy.v` also require it directly (a grep of the `_CoqProject` files outside `Test/`; an earlier revision of this sentence named `Instance/Roster.v` alone, omitting `Instance/Top/Wedge.v`), and doc/AXIOMS.md carries the per-constant axiom footprint.
- Categories of categories and functor categories: `Instance/Cat.v` (+ `Instance/Cat/*`), `Instance/StrictCat.v` (+ `Instance/StrictCat/*`), `Instance/Fun.v` (+ `Instance/Fun/*`: the evaluation functors and the two-variable evaluation (`Instance/Fun/Eval.v`, `Instance/Fun/Eval/Cat.v`), terminal object and indexed products, cartesian structure pointwise (`Instance/Fun/Cartesian.v`), exponentials for presheaf categories only (`Instance/Fun/Exponential.v`), a limit and a colimit in an arrow category that are not pointwise (`Instance/Fun/NonPointwiseLimit.v`) with `Instance/Fun/Closed.v` proving that cartesian closure is NOT inherited in general, pullbacks, monos and epis, classifier, topos, group objects, discrete shapes, actions), `Instance/Cones.v` (+ `Instance/Cones/*`: the cone category's limit, and cones as the comma category `Δ ↓ F`).
- Presented and finite shapes: `Instance/Square.v` (+ `Instance/Square/*`), `Instance/Presented/*`, `Instance/WalkingIso.v`, `Instance/Parallel.v` (+ `Instance/Parallel/Wide.v`), `Instance/Roof.v`, `Instance/Zero.v`, `Instance/One.v` (+ `Instance/One/Diagonal.v`).
- `Instance/SignalFlow.v` (+ `Instance/SignalFlow/*`): the literal free PROP of simplified signal-flow graphs, its full matrix semantics and the presentation of the matrix PROP over rigs whose carrier equivalence implies Leibniz equality. `Instance/SignalFlow/Behavior.v` interprets the free extension by mirrored generators in relations. `Instance/SignalFlow/Solutions.v` computes mixed behaviors and proves their linearity. `Instance/SignalFlow/Examples/*` models formal differential operators and cruise-control feedback.
- Others: `Instance/CartesianExamples.v` (product tensors on `Sets` and `Cat`; the example for spaces is `Instance/Top/Monoidal.v`), `Instance/FinRel.v` (the skeletal strict PROP of relations on finite ordinals, with disjoint union and its fully faithful inclusion in `Rel`), `Instance/Rel.v` (+ `Instance/Rel/Dagger.v`, `Instance/Rel/Finite.v` (finite sets and partial injections as dagger subcategories), `Instance/Rel/Unitary.v` (isomorphisms are the unitary relations), `Instance/Rel/Rig.v`, `Instance/Rel/Rig/Graph.v` and `Instance/Rel/Rig/Converse.v`, the rig-indexed PROP, matrix embedding and converse; `Instance/Rel/Linear.v` (+ `Instance/Rel/Linear/Hypergraph.v`, the two hypergraph structures), the wide sub-PROP of linear relations through which mixed behavior factors; `Instance/Rel/CompactClosed.v`, the hypergraph structure, self-duality and graphical snakes), `Instance/Props.v` (+ `Instance/Props/Modal.v`, `Instance/Props/Heyting.v`: propositions under implication, Seven Sketches' modal operator B ⇒ − on them as a closure operator, and their Heyting algebra under logical equivalence), `Instance/Theory/Lindenbaum.v`, `Instance/Lambda.v` (+ `Instance/Lambda/*`), `Instance/AST.v` (the free bicartesian closed category as a term model), `Instance/Fact.v` (the factorization category of a morphism), `Instance/Shapes.v` (shape-indexed tries; its `Shape` is unrelated to `Theory/Shapes.v`), `Instance/Roster.v` (the roster of standard large categories with their forgetful functors), `Instance/Concrete.v`, `Instance/Comp.v`, `Instance/Variety.v` (+ `Instance/Variety/*`: the derived-operator clone, the comparison with `Grp`, the free-algebra adjunction, and the limits and colimits of the setoid variety), `Instance/ZX.v` (the only file with `Axiom`/`Parameter` declarations). Of these, `Instance/Theory/Lindenbaum.v`, `Instance/Roster.v` and `Instance/Variety.v` head a bullet of their own in the index (`Instance/Lambda/*` heads one as a directory); since #463 so does `Instance/Props/Modal.v`, one of the seven files heading that issue's bullet (a revision of this sentence, which named the first three only). `Instance/Rel/Rig.v` and `Instance/Rel/Rig/Graph.v` share the #854 bullet. `Instance/Variety.v` and its satellites are a development whose principal constants are deliberately SPLIT across the `make print-assumptions` gate (an earlier revision called it the only one; #799 also splits the axiom-free quantale core from the axiom-carrying Cost model) — the variety, the clone in setoid form and a depth-1 example are gated and closed, while five named constants and all of `Instance/Variety/GroupComparison.v` carry `functional_extensionality_dep` inherited from `Instance/Comp.v` and are recorded in doc/AXIOMS.md instead. `Instance/Variety/Free.v` extends that split and sharpens what it means: its GENERAL free-algebra adjunction is closed and gated, and only four of its constants carry the axiom: three `GroupEq` instantiations (`SGroupVariety`, `FreeGroupOn`, `FreeGroup_adjunction`) and `leibniz_soa`, which applies `functional_extensionality_dep` itself in its `soa_op_respects` at `eq_Setoid`. An earlier revision of this sentence said "its four `GroupEq` instantiations"; `Print Assumptions` on the four, and `Print leibniz_soa`, measured the difference. Extensionality is the cost of BUILDING an `EqSignature` (or, for `leibniz_soa`, of reading a Leibniz algebra as a setoid one), not of using one, and #450's `Instance/Variety/Limit.v` and `Instance/Variety/Colimit.v` add no constant that carries it.

### Applied Programming and Tooling (`Theory/Coq/`, `Solver/`, `Tools/`, `Lib/`, `Test/`)
- `Theory/Coq/*` (+ the aggregator `Theory/Coq.v`): bridges pure theory with practical Coq programming — applicative functors via monoidal functors, traversable functors with laws, and monad transformers with coherence conditions (`MonadTransformer` and `MonadTransformerLaws` are in `Monad/Transformer.v`, not under `Theory/Coq/`) (CORRECTION (#468): `MonadTransformerLaws` is not a constant: it sits inside a comment block of that file, as it has since e0761772 (2017-05-29), and a `Definition` naming it is refused as not found while `Check @MonadTransformer` is accepted; this line has said otherwise since PR #1284 (merged 2026-09-09), carrying the claim of ee1ce4fd (2026-08-12; PR #1085), and the reading of `MonadTransformer`'s laws as a morphism of monads is `Monad/Morphism/Transformer.v`).
- `Solver/*` (+ the umbrella `Solver.v`): the reflective solver for categorical equations — abstract syntax (`Solver/Expr.v`), reification of a goal (`Solver/Reify.v`), normalization (`Solver/Normal.v`), denotation back into the category (`Solver/Denote.v`) and the sound decision procedure the tactics consume (`Solver/Decide.v`) — with no bullets in the index.
- `Tools/Abstraction.v`, `Tools/Represented.v`: compiling Coq functions to cartesian-closed combinators, and representing Coq data types in the free bicartesian closed category — with no bullets in the index.
- `Lib.v` and `Lib/*`: the foundation. `Lib.v` re-exports the bootstrap chain `Lib/Datatypes.v`, `Lib/Tactics.v`, `Lib/Setoid.v`, `Lib/Foundation.v`, each requiring the next. Every other file in `_CoqProject` requires `Lib` directly except the umbrellas `Theory.v` and `Solver.v` (which re-export modules that do), the standalone `Lib/FMapExt.v` and `Lib/IList.v`, and `Instance/Lambda/Ltac.v` (pure Ltac, requiring nothing from `Category.*`). `Lib.v` exports the eight project-wide flags to every file that imports it (primitive projections, universe polymorphism, uniform inductive parameters, `Default Proof Using "Type"`, the `!` goal selector, opaque `Program` obligations, no intuition negation unfolding, no universe minimization to `Set`); the index cites two of those flags, `Set Primitive Projections` and `Set Uniform Inductive Parameters`, as the causes of two recorded traps. `Lib/*` holds the setoid layer and `≈` (`Lib/Setoid.v`, `Lib/Datatypes.v`, `Lib/Foundation.v`), the property of a setoid whose equality is a proposition (`Lib/Setoid/Propositional.v`, `PropEquiv`; its transports through `Sets` are `Instance/Sets/Propositional.v`), the tactics of the Proof Development Patterns section above (`Lib/Tactics.v`, `Lib/Tactics2.v`), the typed lists (`Lib/TList.v`, `Lib/NETList.v`, `Lib/IList.v`) and the finite-map helpers (`Lib/FMapExt.v`, `Lib/MapDecide.v`). Of these, `Lib/Setoid.v` and `Lib/Setoid/Propositional.v` head bullets in the index.
- `Test/*`: the `Fail`-probe files that pin each development's measured boundaries — `Test/Probe<Topic>.v`, most carrying the number of the issue they guard and most named in that development's bullet — plus the regression and smoke-test files `Test/Issue*.v`, `Test/FullIssue118.v`, `Test/HypergraphPROPResolution.v`, `Test/Poset.v` and `Test/Size.v`. All are in `_CoqProject` and built by `make`; none heads a bullet of its own, and `make todo` counts their `Fail` commands. Inside a `Fail`, a positional universe instance on a constant with elaboration-added universes needs a same-file, same-constant, same-arity eager positive twin outside every `Fail`; prefer an equivalent type ascription or declaration binder when possible, without dropping load-bearing universe identifications. `make probe-arity-check` rebuilds a source-only snapshot and checks all constant instances using fresh direct-reference metadata and whole-file canonical `About` queries; only explicit-`@` bare `Check` twins count, not plain checks or arbitrary tactic/notation occurrences. Conservative epochs and compiler identities cover scope changes and generated names. Ambiguous short references require qualification; the enumerated references not reached after earlier failures require protected syntax and fresh compiler extraction, not a missing-evidence waiver. The normal twin exceptions must be justified; see `doc/PROBE_ARITY.md` for the rule, build cost, evidence boundaries and compiler-backed self-tests.

## Critical Design Patterns

### Equivalence Over Equality
Never use `=` for morphisms. Always use `≈`:
```coq
(* WRONG *)
Lemma foo : f ∘ id = f.

(* RIGHT *)
Lemma foo : f ∘ id ≈ f.
```

### Proper Morphisms
All operations must respect equivalence:
```coq
Program Instance Foo_Proper {C : Category} :
  Proper (equiv ==> equiv ==> equiv) (@foo C).
```

### Notation Precedence
- `~>` morphisms (level 90)
- `∘` composition (level 40, left associative)
- `⟶` functors between categories
- `⟹` natural transformations

### Proof Automation
Standard proof pattern:
```coq
Proof.
  intros.
  cat.          (* tries simplification + rewriting *)
  proper.       (* if proving Proper *)
  equivalence.  (* if proving Equivalence *)
Qed.
```

## Common Development Tasks

### Adding a New Category Instance
1. Define objects and morphisms
2. Define equivalence relation on morphisms (setoid)
3. Prove it forms a category (id, compose, laws)
4. Place in Instance/ directory
5. Add to _CoqProject

### Proving Functoriality
1. Define object mapping F_obj
2. Define morphism mapping F_map
3. Prove F_map respects equivalence
4. Prove F preserves id and composition
5. Use `Program Instance` to manage obligations

### Establishing Adjunctions
1. Define functors F : C ⟶ D and G : D ⟶ C
2. Define unit η : Id ⟹ G ○ F
3. Define counit ε : F ○ G ⟹ Id
4. Prove triangle identities
5. Or use hom-set adjunction definition

## References and Learning

When working with specific concepts, reference:
- **nLab**: https://ncatlab.org/nlab/show/[concept_name]
- **README.md**: Contains detailed notation guide (the "Notations" section)
- **doc/AXIOMS.md**: the axiom audit — what each `Axiom`/`Parameter` is, which definitions are certified "Closed under the global context", and which stdlib axioms the concrete instance layers do use.
- **doc/UPSTREAM.md**: building against an unreleased Rocq: the planned compatibility branches, the file that names the compiler a branch is built against, and the script and workflow that build it.
- **doc/INHABITATION.md**: which headline results carry a concrete in-tree witness of their distinctive premise, and which are proven parametrically as axiom-free conditionals awaiting a model. Consult it before citing a flagship theorem (GAFT, SAFT, the Sheaf theory, `image_mediator_epic`, the spider results, …) as demonstrated over a concrete object — several are conditional-only.
- **doc/INDEX.md**: the per-development index of the library's headline developments (the former "Key Files and Concepts" section of this file) — one bullet per landed development, with strengths, measurements and what was not delivered
- **In-file background essays**: beyond the definitional header most files carry, the flagship concept files across Theory/, Structure/, Construction/, Instance/, Adjunction/, and the Comonad development open with a background essay — the concept's history, purpose, cross-disciplinary use, and in-tree connections, each substantive claim cited to a primary source (nLab, the named papers, textbooks, or package documentation). Read that block first when approaching an unfamiliar file.

## Versioning

Unreleased Rocq is to be tracked on separate branches (`rocq-master`,
`rocq-22721`), built by a workflow that does not run on pushes to `master`;
doc/UPSTREAM.md gives the plan, what each branch is built against, and how
to build against an unreleased Rocq locally.

The release target is Rocq 9.3.0 with Stdlib 9.2.0 and Equations
1.3.2+9.3. The development shell and default package use the same locked
package set. Earlier compiler versions are outside this release target.
The target was 9.2.0 (Stdlib 9.1.0, Equations 1.3.2+9.2) until 2026-11-23;
a readback, count or diagnostic recorded before that date and not marked
otherwise was measured on 9.2.0 or earlier. On 9.3.0 `About` separates
binders from constraints with `|` where 9.2.0 printed `|=`. The 9.3.0
migration audit found no `eq.u0` in the contexts of the 14,506 declarations
then queried by `make print-assumptions`. Their bounds on equality named
`eq_sym.u0` and `eq_rew_r_dep.u0`/`.u1` instead.

## Testing Individual Theorems

To test a specific construction:
```bash
# Extract just the files needed
coqdep -R . Category Theory/MyConstruction.v | grep -v "^#"

# Compile dependencies first
make Makefile.coq
make -f Makefile.coq -j2 Theory/Category.vo Theory/Functor.vo

# Then compile your file
coqc -R . Category Theory/MyConstruction.v
```