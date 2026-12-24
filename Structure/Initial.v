Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Structure.Terminal.
Require Import Category.Construction.Opposite.

Generalizable All Variables.

(* nLab: https://ncatlab.org/nlab/show/initial+object
   Wikipedia: https://en.wikipedia.org/wiki/Initial_and_terminal_objects

   An initial object `0` is an object equipped, for every object `x`, with a
   morphism `zero : 0 ~> x` (written `¡` in the literature), subject to the
   universal mapping property that this morphism is unique: any two morphisms
   `0 ~> x` are equal (zero_unique). This is exactly the dual of a terminal
   object: an initial object in C is a terminal object in C^op, with all arrows
   reversed. The dual of `one : x ~> 1` is `zero : 0 ~> x`. An object that is
   both initial and terminal is a zero object. *)

(* Where initial objects come from, and what they are for

   Wikipedia: https://en.wikipedia.org/wiki/Universal_property
   nLab:      https://ncatlab.org/nlab/show/initial+algebra+of+an+endofunctor
   nLab:      https://ncatlab.org/nlab/show/empty+type

   The initial object is the purest species of universal property: an
   object characterized not by any internal structure but solely by its
   relationship to everything else.  Universal mapping properties of
   this kind were presented by Pierre Samuel in 1948 for topological
   constructions and subsequently used extensively by Bourbaki, a
   decade before Kan independently introduced the closely related
   notion of adjoint functors in 1958 (Wikipedia, "Universal
   property").  The initial object is the empty case of the whole
   theory of colimits — the colimit of the empty diagram, equivalently
   the nullary coproduct — which is why the unit laws [coprod_zero_l]
   and [coprod_zero_r] of Structure/Cocartesian.v exhibit 0 as the unit
   of the coproduct.  Any two initial objects are isomorphic by a
   unique isomorphism, and this uniqueness up to unique isomorphism,
   shared by every universal construction, is what licenses speaking of
   THE initial object (Milewski, "Products and Coproducts", 2015).
   When the initial object moreover coincides with the terminal one,
   Structure/ZeroObject.v records the coincidence as [zero_coincide],
   and the additive spine of the library builds on it.

   A substantial portion of category theory reduces to exhibiting an
   initial object somewhere.  A universal arrow from c to a functor F IS
   an initial object of a comma category (Wikipedia, "Universal
   property"), and Theory/Universal/Arrow.v defines it exactly so, as
   the field [arrow_initial]; a colimit is an initial cocone; and a left
   adjoint to U exists precisely when each comma category d ↓ U has an
   initial object, the pivot on which Freyd's adjoint functor theorem
   turns.  That pivot is load-bearing in-tree: Theory/WeaklyInitial.v
   promotes a weakly initial family to a genuine initial object by
   Freyd's product-plus-equalizer construction
   ([initial_from_weakly_initial]), and Adjunction/GAFT.v concludes the
   theorem through [GAFT_from_initials].  Even the empty category [_0]
   of Instance/Zero.v is an instance, initial in Cat via the vacuous
   functor [From_0].

   The initial object also seeds the categorical account of induction.
   Adámek constructs the initial F-algebra as the colimit of the ω-chain
   0 ~> F 0 ~> F² 0 ~> ... based at the initial object (Adámek, "Free
   algebras and automata realizations in the language of categories",
   Comment. Math. Univ. Carolinae 1974); in this library the chain of
   Construction/Chain.v starts at [initial_obj], and Theory/Adamek.v
   derives the initial algebra as [adamek].  Lambek had already observed
   that the structure map of any initial algebra is an isomorphism
   (Lambek, "A Fixpoint Theorem for Complete Categories", Mathematische
   Zeitschrift 1968), formalized as [lambek] in Theory/Lambek.v; and the
   unique algebra morphism out of the initial algebra is the fold —
   [cata] of Theory/Recursion.v — so structural recursion is initiality
   put to work.  The ADJ group made this the basis of programming
   language semantics: abstract syntax is an initial algebra, and a
   semantics is the unique homomorphism into any target algebra, with
   compositionality following at once (Goguen, Thatcher, Wagner, Wright,
   "Initial Algebra Semantics and Continuous Algebras", JACM 1977).

   The computational reading of this file is the empty type.  In
   Instance/Coq.v, [Coq_Initial] witnesses False as the initial object
   of the category of Coq types, the unique arrow out being [False_rect]
   — the empty function, Haskell's Void with its absurd (Milewski,
   "Products and Coproducts", 2015).  Under propositions-as-types the
   empty type is falsehood, its eliminator is exactly ex falso
   quodlibet, and the eta-rule supplies the uniqueness half of
   initiality (nLab, "empty type").  Read this way, [zero_unique] costs
   nothing: a function out of the empty type is defined by zero clauses,
   and any two such functions agree because there is no argument on
   which they could differ. *)

(* To be initial is just to be terminal in the opposite category; but to avoid
   confusion, we'd like a set of notations specific to categories with initial
   objects. As a consequence the initial-object UMP is not restated here as a
   primitive Class: `Initial C` literally unfolds to `Terminal (C^op)`, and the
   projections below recover the C-side names (initial_obj, zero, zero_unique)
   from the Terminal fields. *)

Notation "'Initial' C" := (@Terminal (C^op))
  (at level 9) : category_theory_scope.
Notation "@Initial C" := (@Terminal (C^op))
  (at level 9) : category_theory_scope.

Section Initial_.

Context `{I : @Initial C}.

(* The initial object `0` itself (terminal in C^op).         *)
Definition initial_obj : C := @terminal_obj _ I.

(* The unique morphism `¡ : 0 ~> x` (the `one` of C^op).      *)
Definition zero {x} : initial_obj ~{C}~> x := @one _ I _.

(* Uniqueness: any two morphisms out of `0` are equivalent.   *)
Definition zero_unique {x} (f g : initial_obj ~{C}~> x) : f ≈ g :=
  @one_unique _ I _ _ _.

End Initial_.

Notation "0" := initial_obj : object_scope.

Notation "zero[ C ]" := (@zero _ _ C)
  (at level 9, format "zero[ C ]") : morphism_scope.

(* Postcomposing the unique morphism `0 ~> x` is again unique (dual of
   one_comp): any `f ∘ zero` is forced to equal `zero` by zero_unique. *)
Corollary zero_comp `{T : @Initial C} {x y : C} {f : x ~> y} :
  f ∘ zero ≈ zero.
Proof. apply (@one_comp _ T). Qed.

(* Uniqueness of the initial object (Mac Lane, CWM 2nd ed., §I.5, p. 20),
   the exact dual of [terminal_unique].

   Note this is NOT obtained by transporting [terminal_unique] along the
   [Initial C = Terminal (C^op)] definition: that would produce an
   isomorphism in `C^op`, and reading it back into `C` costs more than the
   two-line direct argument. Each structure supplies the unique arrow out of
   its own object, and both round trips are arrows out of an initial object,
   so [zero_unique] identifies them with the identity. *)
Program Definition initial_unique {C : Category} (I1 I2 : @Initial C) :
  @initial_obj C I1 ≅ @initial_obj C I2 := {|
  to   := @zero C I1 (@initial_obj C I2);
  from := @zero C I2 (@initial_obj C I1)
|}.
Next Obligation. apply (@zero_unique C I2). Qed.
Next Obligation. apply (@zero_unique C I1). Qed.

(* And it is the only arrow between them, so the isomorphism is canonical --
   the "unique isomorphism" half of Mac Lane's statement, dual to
   [terminal_arrow_unique]. *)
Corollary initial_arrow_unique {C : Category} (I1 I2 : @Initial C)
      (f g : @initial_obj C I1 ~> @initial_obj C I2) : f ≈ g.
Proof. apply (@zero_unique C I1). Qed.

(* The initial dual of Block A, taken by duality in the file's own idiom:
   each definition is its terminal counterpart read in C^op, exactly as
   [initial_obj]/[zero]/[zero_unique] above are [terminal_obj]/[one]/
   [one_unique] read in C^op.  Note that -- unlike [initial_unique],
   where the file records that transporting would cost more than the
   direct argument -- there is no cost here: no isomorphism has to be
   read back into C, because the statements are about C-objects
   throughout and only the hom-direction is reversed. *)
Definition IsInitialObj {C : Category} (c : C) : Type :=
  @IsTerminalObj (C^op) c.

Definition is_initial_zero {C : Category} {c : C} (H : IsInitialObj c)
  {x : C} : c ~> x := @is_terminal_one (C^op) c H x.

Definition is_initial_unique {C : Category} {c : C} (H : IsInitialObj c)
  {x : C} (f g : c ~> x) : f ≈ g := @is_terminal_unique (C^op) c H x f g.

Definition Initial_from_IsInitialObj {C : Category} {c : C}
  (H : IsInitialObj c) : @Initial C :=
  @Terminal_from_IsTerminalObj (C^op) c H.

Definition IsInitialObj_from_Initial {C : Category} (I : @Initial C) :
  IsInitialObj (@initial_obj C I) :=
  @IsTerminalObj_from_Terminal (C^op) I.

(* Riehl, CTiC, Exercise 1.6.ii(i), initial half.  [Isomorphism_Opposite]
   (Construction/Opposite.v) re-reads the C-isomorphism in C^op, and
   [Terminal_iso] at C^op is the whole proof. *)
Definition Initial_iso {C : Category} (I : @Initial C) (y : C)
  (i : @initial_obj C I ≅ y) : @Initial C :=
  @Terminal_iso (C^op) I y (Isomorphism_Opposite i).

(* The transported structures choose the new object definitionally, which
   is what makes them usable as transports rather than as bare existence
   statements. *)
Corollary Terminal_iso_obj {C : Category} (T : @Terminal C) (y : C)
  (i : @terminal_obj C T ≅ y) : @terminal_obj C (Terminal_iso T y i) = y.
Proof. reflexivity. Qed.

Corollary Initial_iso_obj {C : Category} (I : @Initial C) (y : C)
  (i : @initial_obj C I ≅ y) : @initial_obj C (Initial_iso I y i) = y.
Proof. reflexivity. Qed.

(* The dual of [terminal_unique_up_to_unique_iso]: two initial objects are
   connected by exactly one isomorphism. *)
Program Definition initial_unique_up_to_unique_iso {C : Category}
  (I1 I2 : @Initial C) :
  Unique (fun _ : @initial_obj C I1 ≅ @initial_obj C I2 => True) := {|
  unique_obj := initial_unique I1 I2;
  unique_property := I
|}.
Next Obligation.
  split.
  - apply (@zero_unique C I1).
  - apply (@zero_unique C I2).
Qed.

Program Definition initial_hom_unique {C : Category} (I1 I2 : @Initial C) :
  Unique (fun _ : @initial_obj C I1 ~> @initial_obj C I2 => True) := {|
  unique_obj := @zero C I1 (@initial_obj C I2);
  unique_property := I
|}.
Next Obligation. apply (@zero_unique C I1). Qed.

(* Any two morphisms out of an object isomorphic to `0` agree.  Transport both
   along the isomorphism -- `p ≈ (p ∘ from i) ∘ to i` -- and the transported
   halves are morphisms out of `0` proper, where [zero_unique] applies.

   This is the engine behind strict initiality (Structure/BiCCC.v's
   [initial_strict]): once an object is KNOWN isomorphic to `0`, arrows out of
   it are forced, even though arrows INTO `0` are not. *)
Lemma iso_initial_arrow_unique {C : Category} `{I : @Initial C} {y z : C}
      (i : y ≅ @initial_obj C I) (p q : y ~> z) : p ≈ q.
Proof.
  rewrite <- (id_right p), <- (id_right q).
  rewrite <- (iso_from_to i).
  rewrite !comp_assoc.
  now rewrite (@zero_unique C I z (p ∘ from i) (q ∘ from i)).
Qed.

(** To rule out a choice of initial object, refute its universal property
    at each candidate. No decision procedure for initiality is required. *)
Lemma no_Initial_of_forall {C : Category}
  (refute : ∀ x : C, IsInitialObj x → False) : @Initial C → False.
Proof. intro I; exact (refute _ (IsInitialObj_from_Initial I)). Qed.
