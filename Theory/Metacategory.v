From Coq Require Import DecidableTypeEx.
From Coq Require Import FMapFacts.
Require Import Category.Lib.FMapExt.
From Coq Require Import PeanoNat.

(* Override ++> notation with the crelation-based version. *)
#[local] Set Warnings "-notation-overridden".
Require Import Category.Lib.
Require Import Category.Theory.Category.

Generalizable All Variables.

(** Arrows-only metacategories *)

(* nLab: https://ncatlab.org/nlab/show/metacategory
   nLab: https://ncatlab.org/nlab/show/category
   Wikipedia: https://en.wikipedia.org/wiki/Category_(mathematics)

   The single-sorted ("arrows-only") axiomatization of a category, due to
   Mac Lane (Categories for the Working Mathematician, I.1, "arrows-only"
   description). A category is presented purely by a collection of arrows
   together with a partial composition (a partial magma on arrows); there is
   no separate sort of objects. Objects are recovered as the identity arrows.
   Mac Lane's notion of identity is conditional — [u] is an identity when
   [f ∘ u ≈ f] whenever [f ∘ u] is defined, and [u ∘ g ≈ g] whenever [u ∘ g]
   is defined — but the [identity] field below drops both guards and demands
   the two equations for EVERY arrow (see the note there). Two consequences
   are worth stating plainly. First, over a finite table of composable pairs
   that condition cannot be met at all, since it requires an entry [(f, u)]
   for every [f : nat]: no arrow of [ZeroArrows], [OneArrow], [TwoArrows] or
   [ThreeArrows] is an identity in this sense, so each category [FromArrows]
   builds from them — [Three] included — has no objects. Second, the three
   axioms below are NOT shown here to capture exactly a category: neither
   direction is proved, and the third axiom [identity_law] is moreover vacuous
   as written (again, see its note). What [FromArrows] does establish is the
   one direction, that every metacategory in the present sense yields a
   [Category] whose objects are the identity arrows [∃ i, identity M i].
   Theory/Metacategory/General.v carries the axioms over an arbitrary arrow
   type with neither defect, and proves both passages together with the sense
   in which they are mutually inverse.

   This module shows that an "arrows-only" metacategory is sufficient to
   define a category. The axioms defined by Mac Lane are used, with the
   "defined set of composable pairs" and "composite assignments" both encoded
   using a key-value map provided by FMap, since that provides just the
   structure we need: [M.MapsTo (f, g) h pairs] records that the composable
   pair [(f, g)] has composite [h]. Natural numbers are used to differentiate
   arrows.

   Theory/Metacategory/ArrowsOnly.v is a parallel development of the same idea
   over [arrow := N] with a more direct [find]-based composition; it carries
   the polished form of these definitions. *)

(* The first-order theory of categories, and its computable models

   nLab: https://ncatlab.org/nlab/show/metacategory
   SEP:  https://plato.stanford.edu/entries/category-theory/
   Paper: Eilenberg, Mac Lane, "General Theory of Natural
          Equivalences", Trans. AMS 58, 1945

   The word "metacategory" carries the point of the whole construction.
   Mac Lane reserves "category" for a metacategory whose objects and
   arrows form sets, and uses "metacategory" for any model of the
   first-order theory of categories, stated before a set theory is fixed.
   It follows that the (large) category Cat of small categories stands
   apart from the metacategory CAT of all categories: the latter is too
   big to be a category, yet it remains a lawful model of the same axioms
   (nLab, "metacategory"). The existing header states the arrows-only
   data and laws; this block records why an objects-free axiomatization
   was wanted, and what the finite encoding here makes computable.

   The idea is present at the origin. Eilenberg and Mac Lane defined a
   category as an "aggregate Ob" of objects with mappings under axioms C1
   through C5, and remarked at once that the objects play a secondary
   role and could be omitted, since axiom C5 attaches a unique object to
   each identity mapping (SEP, "Category Theory"). The later text makes
   this a graded build-up: a metagraph is objects and arrows with domain
   and codomain; a metacategory adds identity and composition under
   associativity and unit laws; a category is a metacategory whose data
   form sets (CWM, I.1). The arrows-only description then sets the object
   sort aside and keeps only arrows, the composable pairs, and their
   composite — the presentation this file follows. Others took the
   set-theoretic route: Grothendieck (1957) and Freyd (1964) defined
   categories through hom-sets, and the metacategory is the first-order
   ancestor those accounts specialize (SEP).

   Two purposes are served. The first is foundational: stating the axioms
   first-order makes "category" meaningful independently of a chosen set
   theory, so that a category is simply a metacategory interpreted in
   sets. This is the entry to Lawvere's elementary programme, in which the
   category of sets and the category of categories are each axiomatized
   directly (Lawvere, "An Elementary Theory of the Category of Sets",
   PNAS 52, 1964; "The Category of Categories as a Foundation for
   Mathematics", 1966). The second purpose is structural: the object sort
   is inessential, since objects ARE the identity arrows. That reduction
   is not left as a remark — [FromArrows] is its machine-checked witness,
   taking the arrow data and the three axioms to a [Category] whose
   objects are the identities [∃ i, identity M i].

   Setting the objects aside leaves an algebra. Composition is a partial
   binary operation, defined exactly when a codomain meets a domain, so a
   category reads as a partial monoid with many units — a partial
   semigroup carrying source and target — of which a one-object category
   is the ordinary total monoid ("Relational Semigroups and Object-Free
   Categories", arXiv:2001.11895, 2020). The file holds this partiality
   as data: [defined f g] records that the pair [(f, g)] has an entry,
   [composite f g h] names its value, and [pairs] is the whole partial
   operation kept as one finite table.

   Because that operation is a single finite datum, small categories are
   literal data and their laws reduce to computation rather than case
   analysis. The witnesses [ZeroArrows], [OneArrow], [TwoArrows] and
   [ThreeArrows] are written as explicit tables of composable pairs;
   [Three] is [FromArrows ThreeArrows]; [cardinality] counts the identity
   arrows, the entries [(i, i)] mapping to [i], and [ThreeArrows_card_3]
   evaluates it to three. The [structure] and [check_structure] tactics
   discharge the membership obligations for these witnesses.
   Theory/Metacategory/DecideExample.v presses the point further,
   settling the associativity coherences over
   Theory/Metacategory/ArrowsOnly.v through the proof-by-reflection
   decider of Lib/MapDecide.v ([map_decide], [solve_map]), over the
   finite-map extension Lib/FMapExt.v ([simplify_maps], [MapsTo_fun]).

   The module stands apart from the working library: nothing in Instance/,
   Construction/ or Structure/ depends on it. It is a self-contained
   witness that the arrows-only axiomatization suffices to rebuild
   [Category], and a place to hold small categories as computable data.
   The name itself has largely fallen out of general use (nLab,
   "metacategory"); the size distinctions it once marked are, in this
   library, carried instead by universe polymorphism. *)

Module PNN := PairUsualDecidableType Nat_as_DT Nat_as_DT.

Module Metacategory (M : WSfun PNN).

Module Import FMapExt := FMapExt PNN M.
Module P := FMapExt.P.
Module F := P.F.

Definition defined x y := M.In (elt:=nat) (x, y).

(* Mac Lane: "Since the objects of a metacategory correspond exactly to its
   identity arrows, it is technically possible to dispense altogether with the
   objects and deal only with arrows." *)
Record Metacategory := {
  (* "The data for an arrows-only metacategory C consist of arrows," *)
  arr := nat;

  (* "certain ordered pairs ⟨g, f⟩, called the composable pairs of arrows," *)
  pairs : M.t arr;

  (* "and an operation assigning to each composable pair ⟨g, f⟩ an arrow g∙f,
     called their composite. We say 'g∙f is defined' for '⟨g, f⟩ is a
     composable pair'". *)
  composite (f g h : arr) := M.MapsTo (f, g) h pairs;

  (* "With these data one defines an identity of C to be an arrow u such that
     f∙u = f whenever the composite f∙u is defined and u∙g = g whenever u∙g is
     defined." *)
  (* Note: Mac Lane's definition is conditional ("whenever ... defined"). The
     encoding below drops the definedness guard and instead requires
     [composite f u f] (and [composite u g g]) for *every* arrow, i.e. that
     [f ∙ u] and [u ∙ g] are defined and equal to [f]/[g] for all [f]/[g]. This
     is strictly stronger than Mac Lane's notion and is NOT satisfiable over a
     finite table (see the file header: no enumerated arrow is an identity in
     this sense, so [FromArrows] yields the empty category); the [FromArrows]
     obligations below rely on it all the same. The parallel development in
     Theory/Metacategory/ArrowsOnly.v keeps the guard, [defined f u → ...]. *)
  identity (u : arr) :=
    (∀ (f : arr), composite f u f) ∧ (∀ (g : arr), composite u g g);

  (* "The data are then required to satisfy the following three axioms:" *)

  (* First axiom: *)

  (* "The composite (k∙g)∙f is defined if and only if the composite k∙(g∙f) is
     defined. When either is defined, they are equal (and this triple
     composite is written as k∙g∙f)." *)
  composition_law (k g f kg gf : arr) :
    composite k g kg ->
    composite g f gf ->
    ∀ kgf, composite kg f kgf ↔ composite k gf kgf;

  (* Second axiom: *)

  (* "The triple composite k∙g∙f is defined whenever both composites k∙g and
     g∙f are defined." *)
  triple_composition (k g f kg gf : arr) :
    composite k g kg ->
    composite g f gf → (exists kgf : arr, composite kg f kgf)%type;

  (* Third axiom: *)

  (* "For each arrow g of C there exist identity arrows u and u' of C such
     that u'∙g and g∙u are defined." *)
  (* jww (TODO): The use of [->] below should be [/\]. The current form is
     vacuously true (any non-identity [u] makes the implication trivially
     hold), so this axiom imposes no real constraint. Substituting [/\] is not
     by itself a repair, and in THIS file even cutting the arrow type down to
     the table's support would not suffice: the [identity] field above drops
     Mac Lane's definedness guards, and under the unguarded reading no arrow
     of the tables below is an identity even restricted to the support -- so
     the conjunctive axiom would have no witnesses to point at. A faithful
     repair here must both restore the guards on [identity] and bound the
     quantifiers, in that order. The
     mistake does not affect [FromArrows], which builds its category from
     [obj := ∃ i, identity M i], not from [identity_law] — though note that
     with the unguarded [identity] above, that object type is empty for every
     example in this file. *)
  identity_law (g : arr) :
    ∃ u,  identity u  ->
    ∃ u', identity u' ->
      defined g u pairs ∧ defined u' g pairs;
}.

Definition composite_defined (M : Metacategory) (f g h : arr M) :
  composite M f g h → defined f g (pairs M) := fun H =>
  proj2 (@in_mapsto_iff _ _ _) (ex_intro _ h H).

Program Definition defined_composite (M : Metacategory) (f g : arr M) :
  defined f g (pairs M) → ∃ h : arr M, composite M f g h.
Proof.
  intro H.
  unfold defined in H.
  destruct (M.find (f, g) (pairs M)) eqn:Heqe.
  - exists n.
    apply (M.find_2 Heqe).
  - apply F.in_find_iff in H.
    contradiction.
Defined.

Lemma identity_morphism (M : Metacategory) (i : arr M) :
  identity M i → composite M i i i.
Proof. intro H; apply H. Qed.

Lemma identity_composition_between (M : Metacategory) :
  ∀ f g u,
    identity M u ->
    defined f u (pairs M) ->
    defined u g (pairs M) ->
    defined f g (pairs M).
Proof.
  intros.
  destruct H as [c c0].
  pose proof (@triple_composition M f u g f g (c f) (c0 g)) as H3;
  simpl in H3.
  destruct H3.
  apply composite_defined with (h:=x).
  exact H.
Defined.

Lemma identity_composition_left (M : Metacategory) :
  ∀ f g fg u,
    identity M u ->
    composite M f g fg ->
    defined u f (pairs M) ->
    defined u fg (pairs M).
Proof.
  intros.
  destruct H as [_ c0].
  apply composite_defined with (h:=fg); auto;
  try solve [ apply c0 ].
Qed.

Lemma identity_composition_right (M : Metacategory) :
  ∀ f g fg u,
    identity M u ->
    composite M f g fg ->
    defined g u (pairs M) ->
    defined fg u (pairs M).
Proof.
  intros.
  destruct H as [c _].
  apply composite_defined with (h:=fg); auto;
  try solve [ apply c ].
Qed.

#[local] Obligation Tactic := intros.

Program Definition FromArrows (M : Metacategory) : Category := {|
  (* The objects of the category are given by all the identity arrows of the
     arrows-only metacategory. *)
  obj := ∃ i : arr M, identity M i;

  (* The morphisms of the category from id[x] to id[y] are given by those
     arrows whose domain composes with id[x], and whose codomain composes with
     id[y]. *)
  hom := fun x y =>
    ∃ f : arr M, defined f ``x (pairs M) ∧ defined ``y f (pairs M);

  homset := fun _ _ => {| Setoid.equiv := fun f g => `1 f = `1 g |}
|}.
Next Obligation.
  equivalence; simpl in *; subst; reflexivity.
Qed.
Next Obligation.                (* id *)
  destruct x as [i [Hil Hir]].
  exists i.
  split; apply composite_defined with (h:=i); auto;
  try solve [ apply Hil
            | apply Hir ].
Defined.
Next Obligation.                (* compose *)
  destruct x as [x x_id];
  destruct y as [y y_id];
  destruct z as [z z_id];
  destruct f as [f [fl fr]];
  destruct g as [g [gl gr]]; simpl in *.
  pose proof (identity_composition_between M f g y y_id fl gr).
  destruct (defined_composite _ _ _ H) as [fg Hfg].
  exists fg; split.
  - eapply identity_composition_right; eauto.
  - eapply identity_composition_left; eauto.
Defined.
Next Obligation.
  proper.
  unfold FromArrows_obligation_3; simpl in *; subst.
  destruct (defined_composite _ _ _); reflexivity.
Qed.
Next Obligation.
  unfold FromArrows_obligation_3; simpl.
  destruct x, y, f, i as [c c0], i0 as [c1 c2], p; simpl in *; subst.
  destruct (defined_composite _ _ _) as [x2 c3].
  pose proof (c2 x1).
  unfold composite in c3, H.
  apply (FMapExt.F.MapsTo_fun c3 H).
Qed.
Next Obligation.
  unfold FromArrows_obligation_3; simpl.
  destruct x, y, f, i as [c c0], i0 as [c1 c2], p; simpl in *; subst.
  destruct (defined_composite _ _ _) as [x2 c3].
  pose proof (c x1).
  unfold composite in c3, H.
  apply (FMapExt.F.MapsTo_fun c3 H).
Qed.
Next Obligation.
  unfold FromArrows_obligation_3; simpl.
  destruct x as [x [xl_id xr_id]];
  destruct y as [y [yl_id yr_id]];
  destruct z as [z [zl_id zr_id]];
  destruct w as [w [wl_id wr_id]];
  destruct f as [f [fl fr]];
  destruct g as [g [gl gr]];
  destruct h as [h [hl hr]];
  simpl in *.
  repeat destruct (defined_composite _ _ _).
  unfold composite in *.
  pose proof (fst (composition_law M f g h x2 x0 c1 c x3) c2).
  simpl in H.
  apply (FMapExt.F.MapsTo_fun c0 H).
Qed.
Next Obligation.
  symmetry.
  unfold FromArrows_obligation_3; simpl.
  destruct x as [x [xl_id xr_id]];
  destruct y as [y [yl_id yr_id]];
  destruct z as [z [zl_id zr_id]];
  destruct w as [w [wl_id wr_id]];
  destruct f as [f [fl fr]];
  destruct g as [g [gl gr]];
  destruct h as [h [hl hr]];
  simpl in *.
  repeat destruct (defined_composite _ _ _).
  unfold composite in *.
  pose proof (fst (composition_law M f g h x2 x0 c1 c x3) c2).
  simpl in H.
  apply (FMapExt.F.MapsTo_fun c0 H).
Qed.

Notation "[map ]" := (M.empty _) (at level 9, only parsing).
Notation "x +=> y" := (M.add x y) (at level 9, only parsing).
Notation "[map  a ; .. ; b ]" := (a .. (b [map]) ..) (only parsing).

Ltac structure :=
  simpl in *;
  repeat (
    match goal with
    | [ H : (_, _) = (_, _) |- _ ] => inversion H; clear H; subst
    | [ |- ?X = ?Y → False ] =>
      let H := fresh "H" in
      intro H; inversion H; tauto
    | [ H : M.MapsTo _ _ _ |- _ ] => simplify_maps
    | [ |- M.MapsTo _ _ _ ] => simplify_maps
    | [ |- _ ↔ _ ] => split; intros
    | [ |- _ /\ _ ] => split
    | [ |- _ \/ _ ] => solve [ left; structure | right; structure ]
    end; intuition idtac; try congruence).

Ltac check_structure :=
  first [ unfold defined;
          repeat (unshelve eexists; try assumption; intros []);
          split; apply in_mapsto_iff;
          eexists; intuition
        | unshelve (structure; eexists; structure); exact 0%nat
        | structure ].

#[local] Obligation Tactic := program_simpl; check_structure.

Program Definition ZeroArrows : Metacategory := {|
  pairs := [map]
|}.

Program Definition OneArrow : Metacategory := {|
  pairs := [map (0, 0) +=> 0 ]%nat
|}.

Program Definition TwoArrows : Metacategory := {|
  pairs := [map (0, 0) +=> 0
           ;    (1, 1) +=> 1

           ;    (0, 2) +=> 2
           ;    (2, 1) +=> 2 ]%nat
|}.

Program Definition ThreeArrows : Metacategory := {|
  pairs := [map (0, 0) +=> 0
           ;    (1, 1) +=> 1
           ;    (2, 2) +=> 2

           ;    (0, 3) +=> 3
           ;    (3, 1) +=> 3

           ;    (1, 4) +=> 4
           ;    (4, 2) +=> 4

           ;    (3, 4) +=> 5

           ;    (0, 5) +=> 5
           ;    (5, 2) +=> 5 ]%nat
|}.

Definition Three : Category := FromArrows ThreeArrows.

(* The unguarded [identity] would need a table entry for arrow 6. *)
Lemma Three_no_object : obj[Three] → False.
Proof.
  intros [u [h _]].
  specialize (h 6%nat).
  unfold composite in h; simpl in h.
  repeat (apply P.F.add_mapsto_iff in h;
          destruct h as [[e _]|[_ h]]; [discriminate e|]).
  exact (proj1 (P.F.empty_mapsto_iff _ _) h).
Qed.

Definition cardinality (M : Metacategory) : nat :=
  M.cardinal (P.filter (fun '(dom, cod) v =>
                          ((dom =? v)%nat && (cod =? v)%nat)%bool)
                       (pairs M)).

Lemma elements_filter {elt} (m : M.t elt) (P : M.key → elt → bool) :
  M.elements (P.filter P m)
    = filter (fun p => P (fst p) (snd p)) (M.elements m).
Proof.
  unfold P.filter.
  apply P.fold_rec; intros.
  - rewrite (proj1 (P.elements_Empty m0) H); simpl.
    apply P.elements_empty.
  - destruct (P k e) eqn:Heqe.
    + apply add_equal_iff in H1.
Abort.

Lemma length_elements_filter {elt} (m : M.t elt) k v (P : M.key * elt → bool) :
  length (filter P (M.elements (M.add k v m)))
    = length (filter P ((k, v) :: M.elements m)).
Proof.
Abort.

Theorem elements_rect {elt} (P : list (M.key * elt) → Type) :
  (∀ m1 m2, M.Equal m1 m2 → P (M.elements m1) → P (M.elements m2))
  → ∀ m k v, P ((k, v) :: M.elements m) → P (M.elements (M.add k v m)).
Proof.
Abort.

(* jww (2017-06-10): This needs automation. A computational tactic that
   reflects on map structures would be valuable here, since we are computing
   on known results. *)
Lemma ThreeArrows_card_3 : cardinality ThreeArrows = 3%nat.
Proof.
  (* unfold cardinality; simpl. *)
  (* rewrite M.cardinal_1. *)
  (* rewrite elements_filter. *)
  (* apply elements_rect; simpl; intros. *)
  assert (P.transpose_neqkey
            M.Equal
            (λ (k : M.key) (e : nat) (m : M.t nat),
             if (let '(dom, cod) := k in
                 λ v : nat, (dom =? v)%nat && (cod =? v)%nat) e
             then k +=> e m
             else m)). {
    intros ??????.
    destruct k, k'.
    assert (n ≠ n1 \/ n0 ≠ n2). {
      destruct (Nat.eq_dec n n1); subst.
      - right; congruence.
      - left; assumption.
    }
    destruct ((n =? e)%nat && (n0 =? e)%nat) eqn:Heqe.
    - apply andb_true_iff in Heqe.
      destruct Heqe.
      apply Nat.eqb_eq in H1.
      apply Nat.eqb_eq in H2.
      subst.
      destruct ((n1 =? e')%nat && (n2 =? e')%nat) eqn:Heqe2.
      * apply andb_true_iff in Heqe2.
        destruct Heqe2.
        apply Nat.eqb_eq in H1.
        apply Nat.eqb_eq in H2.
        subst.
        apply add_associative.
        intros; congruence.
      * reflexivity.
    - destruct ((n1 =? e')%nat && (n2 =? e')%nat) eqn:Heqe2.
      * apply andb_true_iff in Heqe2.
        destruct Heqe2.
        apply Nat.eqb_eq in H1.
        apply Nat.eqb_eq in H2.
        subst.
        reflexivity.
      * reflexivity.
  }

  assert (Proper (eq ==> eq ==> M.Equal ==> M.Equal)
                 (λ (k : M.key) (e : nat) (m : M.t nat),
                  if (let '(dom, cod) := k in
                      λ v : nat, (dom =? v)%nat && (cod =? v)%nat) e
                  then k +=> e m
                  else m)). {
    intros ?????????.
    destruct x, y; subst.
    inversion H0; clear H0; subst.
    destruct ((n1 =? y0)%nat && (n2 =? y0)%nat) eqn:Heqe.
    - apply andb_true_iff in Heqe.
      destruct Heqe.
      apply Nat.eqb_eq in H0.
      apply Nat.eqb_eq in H1.
      subst.
      rewrite H2; reflexivity.
    - assumption.
  }

  unfold cardinality; simpl.
  unfold P.filter; simpl.
  repeat (rewrite P.fold_add; eauto; relational; simpl);
  try (apply not_in_mapsto_iff; intros;
       repeat (unfold not; intros; simplify_maps; try congruence)).
  rewrite P.fold_Empty; auto; [| apply M.empty_1 ].

  assert (P.transpose_neqkey eq (λ (_ : M.key) (_ : nat), S)) by proper.

  rewrite P.cardinal_fold.
  repeat (rewrite P.fold_add; eauto; relational; simpl);
  try (apply not_in_mapsto_iff; intros;
       repeat (unfold not; intros; simplify_maps; try congruence)).
  rewrite P.fold_Empty; auto; apply M.empty_1.
Qed.

(* Definition objects_of (M : Metacategory) : *)
(*   ∀ P : nat → Type, P 0%nat → (∀ n : nat, P n → P (S n)) → ∀ n : nat, P n *)

#[local] Obligation Tactic := program_simpl.

(*
Program Definition FromThree {C : Category} (c : C) : Three ⟶ C := {|
  fobj := fun x =>
   match x with
   | existT _ 0%nat _ => c
   | existT _ 1%nat _ => c
   | existT _ 2%nat _ => c
   | _ => False_rect _ _
   end
|}.
Next Obligation.
  destruct x. specialize (H1 X); contradiction.
  destruct x. specialize (H X); contradiction.
  destruct x. specialize (H0 X); contradiction.
  destruct X.
  pose proof (c0 0%nat).
  unfold composite in H2; simpl in H2.
  simplify_maps. structure.
  simplify_maps. structure.
  simplify_maps. structure.
  simplify_maps. discriminate.
  simplify_maps. structure.
  simplify_maps. structure.
  simplify_maps. structure.
  simplify_maps. structure.
  simplify_maps. discriminate.
  simplify_maps. structure.
Qed.
*)

End Metacategory.
