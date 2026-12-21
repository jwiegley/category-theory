Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Morphisms.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Construction.Opposite.
Require Import Category.Construction.Product.

Require Import Coq.Classes.RelationClasses.
Require Import Coq.Relations.Relation_Definitions.

Generalizable All Variables.

(** * Thin categories, and the hom-preorder of a category *)

(* nLab:      https://ncatlab.org/nlab/show/thin+category
   nLab:      https://ncatlab.org/nlab/show/preorder
   Wikipedia: https://en.wikipedia.org/wiki/Preorder
   Book:      Mac Lane, "Categories for the Working Mathematician",
              Springer GTM 5, 2nd ed. 1998, §I.2 (construction 7, def. 4)
   Book:      Riehl, "Category Theory in Context", Dover 2016, §1.2
   Book:      Fong and Spivak, "Seven Sketches in Compositionality",
              CUP 2019, §§1.2.2, 1.3.1

   A category is THIN when any two parallel morphisms agree: the hom-setoid
   `x ~> y` has at most one element up to `≈`.  nLab equivalently calls such a
   category a (0,1)-category.  Mac Lane arrives at the same notion from the
   other side: CWM §I.2 builds a category from a preordered set, one arrow
   `x → y` per instance of `x ≤ y`, and defines a linear (total) order in the
   same section.  (The internal numbering — construction 7, definition 4 — is
   as cited by the issue this file answers; the section is the one to read.)

   The predicate below is stated exactly as Structure/Discrete.v states its
   own: a property ASSERTED of a given category, rather than a construction
   BUILDING one.  That is why this file sits in Structure/ next to
   [Discrete] rather than in Instance/ next to [Proset] — Instance/Discrete.v
   records the same split in its header, calling [DiscreteCat] the
   object-level construction and Structure/Discrete.v's [Discrete] the
   predicate, and its [DiscreteCat_Discrete] the bridge.  Here
   Instance/Proset.v's [Proset] is the construction, [Thin] is the
   predicate, and [proset_thin] (Instance/Proset/Order.v) is the bridge.

   Thinness is what makes the order-theoretic dictionary of
   Instance/Poset.v work: with all parallel arrows identified, every
   diagram commutes and every coherence law holds for free.  The library
   already exploits this pointwise — Instance/Two/Monoidal.v's [two_thin]
   discharges the whole [Two_Cartesian] obligation and the
   [Two_Terminal] one by a single appeal each (the monoidal structure is then derived from those through [Cartesian_Monoidal]), and
   Construction/Enriched/Two.v closes the three enrichment laws the
   same way — but the property itself had no name.  This file gives it one,
   and Instance/Proset/Order.v puts it to work.

   The second half of the file goes back the other way.  Every category C
   carries a preorder on its objects, "x ≤ y when there is an arrow x ~> y".
   Since Coq's [relation] is Prop-valued while a hom lives in [Type], the
   passage squashes: [thin_preorder] uses [inhabited].  That squash is the
   whole content of the round trip measured in Instance/Proset/Order.v — it
   is invertible on a [Proset], whose homs are already Props, and in general
   it is not, which is why [HomChoice] is introduced here as an explicit
   hypothesis rather than assumed.

   NOTE on instance resolution: [thin_PreOrder] is deliberately left a plain
   [Definition] rather than being registered as a typeclass instance, and is
   passed explicitly at each use.  That matches how the tree already handles
   [PreOrder] arguments — Instance/Poset.v hands [PeanoNat.Nat.le_preorder]
   to [Poset] by hand — and it keeps a rule whose conclusion is
   [PreOrder (thin_preorder ?C)] out of the search space for [PreOrder] goals
   whose relation is still a metavariable. *)

(* A category is thin when parallel morphisms are identified by the hom-setoid
   equivalence.  Note that this is `≈`, not `=`: on the library's setoid
   hom-sets that is the right notion, and it is what Instance/Proset.v
   supplies for a proset by declaring the equivalence to be [True]. *)
Definition Thin (C : Category) : Type :=
  ∀ (x y : C) (f g : x ~{C}~> y), f ≈ g.

(* Thinness is self-dual: reversing arrows neither creates nor merges parallel
   pairs.  Both directions hold on the nose because Construction/Opposite.v
   defines hom[C^op] x y as hom[C] y x and reuses the same hom-setoid. *)

Lemma Thin_Opposite {C : Category} : Thin C → Thin (C^op).
Proof. intros T x y f g; exact (T y x f g). Qed.

Lemma Opposite_Thin {C : Category} : Thin (C^op) → Thin C.
Proof. intros T x y f g; exact (T y x f g). Qed.

(* In a thin category every morphism is both monic and epic (the classes at
   Theory/Morphisms.v), because both cancellation laws conclude
   an equation between parallel morphisms.  The converse does not hold: being
   a bimorphism everywhere is far weaker than thinness. *)

Lemma thin_Monic {C : Category} (T : Thin C) {x y : C} (f : x ~> y) : Monic f.
Proof. constructor; intros z g1 g2 _; apply T. Qed.

Lemma thin_Epic {C : Category} (T : Thin C) {x y : C} (f : x ~> y) : Epic f.
Proof. constructor; intros z g1 g2 _; apply T. Qed.

(* A pair of opposing morphisms in a thin category is automatically an
   isomorphism: the two composites are endomorphisms, hence equal to the
   identity.  This is the categorical reading of "x ≤ y and y ≤ x", and it is
   exactly what antisymmetry rules out in Instance/Poset.v — a poset is a
   SKELETAL thin category (Instance/Poset.v), the isomorphic objects being
   forced equal.

   Both inverse laws are supplied directly rather than through [Program], so
   that the two appeals to thinness are visible in the term instead of being
   found by the [cat_simpl] obligation tactic (Lib/Tactics.v), whose [auto]
   would pick [T] out of the context. *)
Definition thin_iso {C : Category} (T : Thin C) {x y : C}
  (f : x ~> y) (g : y ~> x) : x ≅ y :=
  {| to          := f
   ; from        := g
   ; iso_to_from := T y y (f ∘ g) id
   ; iso_from_to := T x x (g ∘ f) id |}.

(** On a thin category an isomorphism is exactly a pair of opposing
    arrows.  [↔] and [∧] are the Type-valued product and implication pair. *)
Definition thin_iso_iff_homs {C : Category} (T : Thin C) (x y : C) :
  (x ≅ y) ↔ ((x ~> y) ∧ (y ~> x)) :=
  (fun i => (to i, from i), fun p => thin_iso T (fst p) (snd p)).

(** ** The hom-preorder of a category *)

(* The ∃-a-morphism preorder on objects, squashed to Prop.

   The library ALREADY carries a preorder of this shape at the Type level:
   Theory/Category.v's exported instance [hom_preorder : PreOrder hom[C]]
   over CRelationClasses, whose "proofs" are the morphisms themselves.  That
   instance is deliberately NOT reused here, and the reason is the honest
   version of this file's choice story: fed to a Type-valued preorder, the
   reconstruction below would need no [HomChoice] at all -- the witness IS the
   morphism.  What forces the squash is Instance/Proset.v's [Proset], which
   is hard-wired to [Relation_Definitions.relation], i.e. Prop-valued; a
   Prop-squashed relation is the only thing it accepts, and recovering a
   morphism from the squash is then a genuine choice.  (Instance/Omega.v
   documents the same Prop-vs-Type obstruction and routes around it with a
   bespoke Type-valued order; here the point is precisely to meet [Proset]
   where it is.)  The new name [thin_preorder] avoids shadowing the exported
   instance. *)
Definition thin_preorder (C : Category) : relation (obj[C]) :=
  fun x y => inhabited (x ~{C}~> y).

(** The Prop-valued order formulation squashes the isomorphism as well;
    neither direction needs to choose an arrow from [inhabited] into Type. *)
Lemma inhabited_iso_iff_thin_preorder {C : Category} (T : Thin C) (x y : C) :
  inhabited (x ≅ y) <-> thin_preorder C x y /\ thin_preorder C y x.
Proof.
  split.
  - intros [i]; exact (conj (inhabits (to i)) (inhabits (from i))).
  - intros [[f] [g]]; exact (inhabits (thin_iso T f g)).
Qed.

(* It is a preorder: reflexivity is the identity arrow, transitivity is
   composition.  The [inhabited] witnesses may be eliminated here because the
   goal is itself a Prop. *)
Definition thin_PreOrder (C : Category) : PreOrder (thin_preorder C).
Proof.
  constructor.
  - intro x; exact (inhabits (@id C x)).
  - intros x y z Hxy Hyz.
    destruct Hxy as [f], Hyz as [g].
    exact (inhabits (g ∘ f)).
Defined.

(* Opposition on categories is order reversal on hom-preorders, and the two
   relations are not merely pointwise equivalent but CONVERTIBLE: both sides
   reduce to [inhabited (y ~{C}~> x)].  [Basics.flip] is the stdlib operation
   [flip R x y = R y x]. *)
Lemma hom_preorder_op (C : Category) (x y : obj[C]) :
  thin_preorder (C^op) x y = Basics.flip (thin_preorder C) x y.
Proof. reflexivity. Qed.

(* Choosing an arrow from the bare knowledge that one exists.  This is
   elimination of the Prop [inhabited (x ~> y)] into [Type], which Coq's
   elimination rules do not grant: [inhabited] has a [Type]-valued argument in
   its constructor, so its eliminator is restricted to Prop targets, and no
   [match] on the witness can produce a morphism.  The hypothesis is therefore
   taken explicitly wherever it is needed, never assumed.  It is free of charge
   whenever the homs of C are themselves Props — in particular on every
   [Proset], where [proset_HomChoice] discharges it (Instance/Proset/Order.v).

   What is claimed here is only that the obvious definition does not
   typecheck; no impossibility theorem is being asserted. *)
Definition HomChoice (C : Category) : Type :=
  ∀ (x y : obj[C]), thin_preorder C x y → x ~{C}~> y.

(** ** Closure of thinness (Mac Lane §II.3 Ex. 2 / §II.4 Ex. 4, structural halves) *)

#[local] Obligation Tactic := idtac.

(* Products of thin categories are thin: parallel pairs are componentwise
   parallel.  Instance/Proset/Closure.v instantiates this at preorders. *)
Lemma Thin_Product {C D : Category} :
  Thin C → Thin D → Thin (C ∏ D).
Proof.
  intros TC TD [a b] [c d] [f g] [f' g']; split.
  - exact (TC a c f f').
  - exact (TD b d g g').
Qed.

(* Into a thin target, any component family is natural — both naturality
   squares are equations between parallel morphisms.  Functors into thin
   categories are therefore compared by their object actions alone. *)
Program Definition thin_natural {C D : Category} (TD : Thin D)
  (F G : C ⟶ D) (η : ∀ x : C, F x ~> G x) : F ⟹ G := {|
  transform := η
|}.
Next Obligation.
  intros C D TD F G η x y f.
  exact (TD _ _ _ _).
Qed.
Next Obligation.
  intros C D TD F G η x y f.
  exact (TD _ _ _ _).
Qed.

(* Parallel natural transformations into a thin target agree pointwise:
   their components are parallel.  (The functor-category packaging of
   this — a functor category into a thin target is thin — lives in
   Instance/Proset/Closure.v, where [Fun] is available.) *)
Lemma Thin_Transform {C D : Category} (TD : Thin D)
  (F G : C ⟶ D) (σ τ : F ⟹ G) :
  ∀ x : C, transform σ x ≈ transform τ x.
Proof.
  intro x.
  exact (TD _ _ _ _).
Qed.
