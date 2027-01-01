Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Functor.Bifunctor.
Require Import Category.Construction.Product.
Require Import Category.Structure.Cocartesian.
Require Import Category.Structure.Initial.
Require Import Category.Structure.Terminal.
Require Import Category.Structure.Pushout.
Require Import Category.Structure.Monoidal.
Require Import Category.Structure.Monoidal.Symmetric.
Require Import Category.Functor.Structure.Monoidal.
Require Import Category.Construction.Cospan.Category.
Require Import Category.Construction.DecoratedCospan.

Require Export Category.Construction.DecoratedCospan.Decoration.

Generalizable All Variables.

(** * DecoratedCospanCat as a Category

    nLab: https://ncatlab.org/nlab/show/decorated+cospan
    Wikipedia: none-exists (the Wikipedia "Cospan" article does not
    cover decorated cospans or hypergraph categories).

    Reference: Brendan Fong, "Decorated Cospans", arXiv:1502.00872
    (Theory and Applications of Categories 30 (33), 2015, 1096-1120).
    The fact that the F-decorated cospans form a category — composition
    by pushout, identity by the empty decoration, morphisms taken up to
    apex-iso — is Fong's [3.2. Proposition].  (The earlier draft of this
    header miscited it as "Theorem 2.3"; in the paper Section 2 is about
    plain [Cospan(C)], and [2.3] is not a theorem about [FCospan].)

    [Construction/DecoratedCospan.v] supplies the data layer: the
    [DecoratedCospanArrow] record, the [dec_cospan_equiv] setoid,
    identity, and composition.  This module assembles those into a
    [Category] record [DecoratedCospanCat], discharging the four
    obligations:

      (a) [dec_cospan_compose] is [Proper] w.r.t. [dec_cospan_equiv];
      (b) identity laws  [id ∘ f ≈ f]  and  [f ∘ id ≈ f];
      (c) associativity  [(h ∘ g) ∘ f ≈ h ∘ (g ∘ f)].

    Each obligation has TWO components:

      - the COSPAN-level fact (already proven in [Cospan.Category]):
        [cospan_compose_respects_aux], [cospan_id_left/right],
        [cospan_compose_assoc];
      - the DECORATION-level fact: that the composite-decoration
        formula respects the apex-iso transport produced by the
        cospan-level proof.

    For the canonical coproduct tensor, [DecCospan_Coherent_from_lax]
    proves the decoration half by addition at the common pushout apex.
    No braid is needed for the category laws. The generic builder retains
    explicit coherence parameters for arbitrary identity and merge data,
    in particular for [forget_decoration] in [Cospan.BlackBox]. *)

Section DecoratedCospanCategory.

Context {C : Category}.
Context (HP : HasPushouts C).
Context `{H_Coc : @Cocartesian C}.
Context `{MC : @Monoidal C}.
Context {D : Category}.
Context `{MD : @Monoidal D}.
Context {F : C ⟶ D}.
Context (LM : @LaxMonoidalFunctor C D MC MD F).
Context (id_decoration : forall X : C, @I D _ ~{D}~> F X).
Context (cospan_merge :
          forall (N M : C), (N ⨂[MC] M)%object ~{C}~> (N + M)%object).

(** ** Coherence class for the decorated-cospan category

    Bundles the four conditions implicit in Fong's [3.1. Definition] /
    [3.2. Proposition] of "Decorated Cospans":

      (i) the decoration laws are [Proper] under the apex-iso
          transport produced by [cospan_equiv];
      (ii) the identity decoration composes coherently on the left;
      (iii) the identity decoration composes coherently on the right;
      (iv) the composite decoration is associative.

    The cospan-level part of each law is proved generically below
    using [Cospan.Category]'s lemmas; the decoration-level part is
    delegated to the [DecCospan_Coherent] fields. *)

Class DecCospan_Coherent : Type := {
  (** Apex-iso transport for decoration equivalence: if two decorated
      cospans agree at the cospan level (via some [phi]) and the
      composite-decoration formula on either side transports through
      [F phi], they agree.

      Concretely this is the field that says: when forming
      [dec_cospan_compose g f] vs [dec_cospan_compose g' f'] for
      pairwise-equivalent decorated cospans, the apex iso between the
      two composite pushouts (built by [cospan_compose_respects_aux])
      transports the decoration correctly. *)
  dc_compose_respects_dec :
    forall {X Y Z : C}
           (g g' : DecoratedCospanArrow Y Z)
           (f f' : DecoratedCospanArrow X Y)
           (Hf : dec_cospan_equiv f f')
           (Hg : dec_cospan_equiv g g'),
      fmap[F] (to (projT1 (cospan_compose_respects_aux HP
                              (dc_cospan g) (dc_cospan g')
                              (dc_cospan f) (dc_cospan f')
                              (dce_cospan_eq Hf) (dce_cospan_eq Hg))))
        ∘ dec_compose_decoration HP LM cospan_merge g f
      ≈ dec_compose_decoration HP LM cospan_merge g' f';

  (** Identity-decoration left coherence: the composite-decoration of
      [(id_decoration Y) ∘ f] equals [dc_decoration f] after transport
      along the cospan-level identity-left apex iso. *)
  dc_id_left_dec :
    forall {X Y : C} (f : DecoratedCospanArrow X Y),
      fmap[F] (to (projT1 (cospan_id_left HP (dc_cospan f))))
        ∘ dec_compose_decoration HP LM cospan_merge
            (dec_cospan_id id_decoration Y) f
      ≈ dc_decoration f;

  (** Identity-decoration right coherence: symmetric, for f ∘ id. *)
  dc_id_right_dec :
    forall {X Y : C} (f : DecoratedCospanArrow X Y),
      fmap[F] (to (projT1 (cospan_id_right HP (dc_cospan f))))
        ∘ dec_compose_decoration HP LM cospan_merge
            f (dec_cospan_id id_decoration X)
      ≈ dc_decoration f;

  (** Associativity of the decoration: the composite-decoration of
      [(h ∘ g) ∘ f] equals that of [h ∘ (g ∘ f)] after transport along
      the cospan-level associativity apex iso. *)
  dc_compose_assoc_dec :
    forall {X Y Z W : C}
           (h : DecoratedCospanArrow Z W)
           (g : DecoratedCospanArrow Y Z)
           (f : DecoratedCospanArrow X Y),
      fmap[F] (to (projT1 (cospan_compose_assoc HP
                              (dc_cospan h)
                              (dc_cospan g)
                              (dc_cospan f))))
        ∘ dec_compose_decoration HP LM cospan_merge
            h (dec_cospan_compose HP LM cospan_merge g f)
      ≈ dec_compose_decoration HP LM cospan_merge
          (dec_cospan_compose HP LM cospan_merge h g) f
}.

(** ** The Category record

    With [DecCospan_Coherent] in scope, all four [Category] obligations
    pair the corresponding cospan-level lemma with the matching
    decoration-level coherence field. *)

(** Proper instance for composition.  The cospan part comes from
    [cospan_compose_respects_aux]; the decoration part from
    [dc_compose_respects_dec]. *)
Lemma dec_cospan_compose_respects_aux `{DCC : DecCospan_Coherent}
      {X Y Z : C}
      (g g' : DecoratedCospanArrow Y Z) (f f' : DecoratedCospanArrow X Y)
      (Hf : dec_cospan_equiv f f') (Hg : dec_cospan_equiv g g') :
  dec_cospan_equiv
    (dec_cospan_compose HP LM cospan_merge g f)
    (dec_cospan_compose HP LM cospan_merge g' f').
Proof.
  unshelve econstructor.
  - exact (cospan_compose_respects_aux HP
             (dc_cospan g) (dc_cospan g')
             (dc_cospan f) (dc_cospan f')
             (dce_cospan_eq Hf) (dce_cospan_eq Hg)).
  - simpl.
    exact (dc_compose_respects_dec g g' f f' Hf Hg).
Qed.

#[export] Program Instance dec_cospan_compose_respects `{DCC : DecCospan_Coherent} {X Y Z : C} :
  Proper (equiv ==> equiv ==> equiv)
    (@dec_cospan_compose C HP MC D MD F LM H_Coc cospan_merge X Y Z).
Next Obligation.
  proper.
  now apply dec_cospan_compose_respects_aux.
Qed.

(** Identity laws and associativity, each pairing the cospan-level
    lemma with the matching coherence field. *)

Lemma dec_cospan_id_left `{DCC : DecCospan_Coherent} {X Y : C} (f : DecoratedCospanArrow X Y) :
  dec_cospan_equiv
    (dec_cospan_compose HP LM cospan_merge (dec_cospan_id id_decoration Y) f)
    f.
Proof.
  unshelve econstructor.
  - exact (cospan_id_left HP (dc_cospan f)).
  - simpl. exact (dc_id_left_dec f).
Qed.

Lemma dec_cospan_id_right `{DCC : DecCospan_Coherent} {X Y : C} (f : DecoratedCospanArrow X Y) :
  dec_cospan_equiv
    (dec_cospan_compose HP LM cospan_merge f (dec_cospan_id id_decoration X))
    f.
Proof.
  unshelve econstructor.
  - exact (cospan_id_right HP (dc_cospan f)).
  - simpl. exact (dc_id_right_dec f).
Qed.

Lemma dec_cospan_compose_assoc `{DCC : DecCospan_Coherent} {X Y Z W : C}
      (h : DecoratedCospanArrow Z W)
      (g : DecoratedCospanArrow Y Z)
      (f : DecoratedCospanArrow X Y) :
  dec_cospan_equiv
    (dec_cospan_compose HP LM cospan_merge h
       (dec_cospan_compose HP LM cospan_merge g f))
    (dec_cospan_compose HP LM cospan_merge
       (dec_cospan_compose HP LM cospan_merge h g) f).
Proof.
  unshelve econstructor.
  - exact (cospan_compose_assoc HP (dc_cospan h) (dc_cospan g) (dc_cospan f)).
  - exact (dc_compose_assoc_dec h g f).
Qed.

Lemma dec_cospan_compose_assoc_sym `{DCC : DecCospan_Coherent} {X Y Z W : C}
      (h : DecoratedCospanArrow Z W)
      (g : DecoratedCospanArrow Y Z)
      (f : DecoratedCospanArrow X Y) :
  dec_cospan_equiv
    (dec_cospan_compose HP LM cospan_merge
       (dec_cospan_compose HP LM cospan_merge h g) f)
    (dec_cospan_compose HP LM cospan_merge h
       (dec_cospan_compose HP LM cospan_merge g f)).
Proof.
  apply dec_cospan_equiv_sym, dec_cospan_compose_assoc.
Qed.

(** ** [DecoratedCospanCat] as a [Category] record *)

Program Definition DecoratedCospanCat `{DCC : DecCospan_Coherent} : Category := {|
  obj      := @obj C;
  hom      := fun X Y => DecoratedCospanArrow X Y;
  homset   := fun X Y => DecoratedCospanArrow_Setoid;
  id       := fun X => dec_cospan_id id_decoration X;
  compose  := fun X Y Z g f => dec_cospan_compose HP LM cospan_merge g f;
  compose_respects := fun X Y Z => @dec_cospan_compose_respects DCC X Y Z;
  id_left  := fun X Y f => dec_cospan_id_left f;
  id_right := fun X Y f => dec_cospan_id_right f;
  comp_assoc := fun X Y Z W f g h => dec_cospan_compose_assoc f g h;
  comp_assoc_sym := fun X Y Z W f g h => dec_cospan_compose_assoc_sym f g h
|}.

End DecoratedCospanCategory.

Arguments DecoratedCospanCat
  {C} HP {H_Coc} {MC} {D} {MD} {F} LM id_decoration cospan_merge {DCC}.

Section CanonicalCategory.
Context {C : Category} (HP : HasPushouts C).
Context `{H_Coc : @Cocartesian C} `{H_Ini : @Initial C}.
Context {D : Category} `{MD : @Monoidal D} {F : C ⟶ D}.
Context (LM : @LaxMonoidalFunctor C D Coproduct_SymmetricMonoidal MD F).

Local Abbreviation Arrow := (@DecoratedCospanArrow C D MD F).

(** Equation (6.76) in the common-apex form. *)
Lemma compose_decoration_add {x y z : C} (g : Arrow y z) (f : Arrow x y) :
  let P := pushout (cospan_in2 (dc_cospan f)) (cospan_in1 (dc_cospan g)) in
  dec_compose_decoration HP LM decoration_merge g f
    ≈ add_decoration LM (fmap[F] (pushout_in1 P) ∘ dc_decoration f)
                        (fmap[F] (pushout_in2 P) ∘ dc_decoration g).
Proof.
  unfold dec_compose_decoration, decoration_merge.
  rewrite fmap_id, id_right, <- !comp_assoc.
  rewrite <- copair_decoration. unfold pair_decoration. now rewrite <- comp_assoc.
Qed.

Lemma decoration_map_comp {x y z : C} (g : y ~> z) (f : x ~> y) (a : @I D MD ~{D}~> F x) :
  fmap[F] g ∘ (fmap[F] f ∘ a) ≈ fmap[F] (g ∘ f) ∘ a.
Proof. now rewrite comp_assoc, fmap_comp. Qed.

Lemma decoration_map_id {x : C} (f : x ~> x) (a : @I D MD ~{D}~> F x) :
  f ≈ id -> fmap[F] f ∘ a ≈ a.
Proof. intro H. now rewrite H, fmap_id, id_left. Qed.

#[export] Instance DecCospan_Coherent_from_lax :
  DecCospan_Coherent HP LM (empty_decoration LM) decoration_merge.
Proof.
  constructor.
  - intros X Y Z g g' f f' [ [phi [H1 H2]] Hf ] [ [psi [H3 H4]] Hg ].
    cbn [dce_cospan_eq projT1] in *.
    rewrite !compose_decoration_add, add_decoration_natural.
    rewrite !decoration_map_comp. apply add_decoration_respects.
    + etransitivity.
      * apply compose_respects; [apply fmap_respects; apply pushout_med_in1|reflexivity].
      * now rewrite <- decoration_map_comp, Hf.
    + etransitivity.
      * apply compose_respects; [apply fmap_respects; apply pushout_med_in2|reflexivity].
      * now rewrite <- decoration_map_comp, Hg.
  - intros X Y f. rewrite compose_decoration_add, add_decoration_natural.
    cbn [dc_decoration dec_cospan_id].
    rewrite !empty_decoration_natural, add_decoration_empty_right.
    rewrite decoration_map_comp. apply decoration_map_id, pushout_med_in1.
  - intros X Y f. rewrite compose_decoration_add, add_decoration_natural.
    cbn [dc_decoration dec_cospan_id].
    rewrite !empty_decoration_natural, add_decoration_empty_left.
    rewrite decoration_map_comp. apply decoration_map_id, pushout_med_in2.
  - intros X Y Z W h g f. rewrite !compose_decoration_add.
    cbn [dc_decoration dec_cospan_compose].
    rewrite !compose_decoration_add, !add_decoration_natural, add_decoration_assoc.
    rewrite !decoration_map_comp.
    apply add_decoration_respects; [|apply add_decoration_respects];
      (apply compose_respects; [apply fmap_respects|reflexivity]).
    + etransitivity; [apply compose_respects; [apply pushout_med_in1|reflexivity]|].
      apply pushout_med_in1.
    + etransitivity; [apply compose_respects; [apply pushout_med_in1|reflexivity]|].
      apply pushout_med_in2.
    + apply pushout_med_in2.
Qed.

End CanonicalCategory.
