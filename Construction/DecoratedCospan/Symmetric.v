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
Require Import Category.Structure.Monoidal.Braided.
Require Import Category.Structure.Monoidal.Symmetric.
Require Import Category.Functor.Structure.Monoidal.
Require Import Category.Functor.Structure.Monoidal.Braided.
Require Import Category.Construction.Cospan.Category.
Require Import Category.Construction.Cospan.Hypergraph.
Require Import Category.Construction.Cospan.Symmetric.
Require Import Category.Construction.DecoratedCospan.
Require Import Category.Construction.DecoratedCospan.Category.

Generalizable All Variables.

(** * Symmetric monoidal structure on [DecoratedCospanCat]

    Reference: Brendan Fong, "Decorated Cospans", arXiv:1502.00872,
    Theorem 3.5 (the decorated-cospan category is a symmetric monoidal
    hypergraph category whenever the decorating functor is a lax braided
    (symmetric) monoidal functor).
    nLab: https://ncatlab.org/nlab/show/decorated+cospan
    Wikipedia: https://en.wikipedia.org/wiki/Symmetric_monoidal_category

    The tensor uses the same laxator as composition. Naturality suffices
    for transport along apex isomorphisms, but interchange exchanges the
    two middle decorations at the common apex. This is where the symmetric
    lax hypothesis of Seven Sketches, Definition 6.68 first enters. *)

Section DecoratedCospanSymmetric.

Context {C : Category}.
Context (HP : HasPushouts C).
Context `{H_Coc : @Cocartesian C}.
Context `{H_Ini : @Initial C}.
Context `{MC : @Monoidal C}.
Context {D : Category}.
Context `{MD : @Monoidal D}.
Context {F : C ⟶ D}.
Context (LM : @LaxMonoidalFunctor C D MC MD F).
Context (id_decoration : forall X : C, @I D _ ~{D}~> F X).
Context (cospan_merge :
          forall (N M : C), (N ⨂[MC] M)%object ~{C}~> (N + M)%object).

(** ** Decorated cospan tensor

    Given decorated cospans [f : X → X'] (apex [Nf], decoration [d_f])
    and [g : Y → Y'] (apex [Ng], decoration [d_g]), the tensor cospan
    [f ⊗ g : X+Y → X'+Y'] has:

      - cospan part: [cospan_tensor (dc_cospan f) (dc_cospan g)] with apex
        [Nf + Ng] (built in [Construction/Cospan/Hypergraph.v]);
      - decoration: the composite

           I  -unit_left⁻¹->  I ⨂ I  -d_f ⨂ d_g->  F Nf ⨂ F Ng
              -lax_ap->  F (Nf ⨂_C Ng)  -F (cospan_merge)->  F (Nf + Ng)

        That is, the same combinator used in [dec_compose_decoration]
        applied to the apex pair. *)

Definition dec_tensor_decoration
  {X X' Y Y' : C}
  (f : DecoratedCospanArrow X X')
  (g : DecoratedCospanArrow Y Y')
  : @I D _ ~{D}~> F (cospan_apex (cospan_tensor (dc_cospan f) (dc_cospan g))) :=
  let Nf := cospan_apex (dc_cospan f) in
  let Ng := cospan_apex (dc_cospan g) in
  fmap[F] (cospan_merge Nf Ng)
    ∘ lax_ap[F]
    ∘ bimap (dc_decoration f) (dc_decoration g)
    ∘ from (@unit_left D _ (@I D _)).

Definition dec_cospan_tensor
  {X X' Y Y' : C}
  (f : DecoratedCospanArrow X X')
  (g : DecoratedCospanArrow Y Y')
  : DecoratedCospanArrow (X + Y) (X' + Y') := {|
  dc_cospan := cospan_tensor (dc_cospan f) (dc_cospan g);
  dc_decoration := dec_tensor_decoration f g
|}.

(** ** Bifunctor coherence class

    The Bifunctor instance on [DecoratedCospanCat] requires three
    decoration-side coherences (the cospan-side counterparts already
    live in [Construction/Cospan/Hypergraph.v]):

      (i) [dec_tensor_id_dec]: tensor-of-identities decoration equals
          identity decoration up to apex iso;

      (ii) [dec_tensor_respects_dec]: pairwise [dec_cospan_equiv]
          transports through the tensor;

      (iii) [dec_tensor_compose_compat_dec]: tensor distributes over composition
          (interchange law on the decoration side).

    The comparison in (iii) uses [pushout_cover_combine]. *)

Class DecCospan_Bifunctor_Coherent : Type := {
  (** Decoration coherence for [tensor_id]: the tensor of two identity
      decorated cospans equals the identity decorated cospan on the
      coproduct, after transport along the cospan-level iso. *)
  dec_tensor_id_dec :
    forall (X Y : C),
      fmap[F] (to (projT1 (cospan_tensor_id X Y)))
        ∘ dec_tensor_decoration
            (dec_cospan_id id_decoration X)
            (dec_cospan_id id_decoration Y)
      ≈ id_decoration (X + Y)%object;

  (** Decoration coherence for [tensor_respects]: pairwise equivalent
      decorated cospans yield equivalent tensors, with the decoration
      transporting along the per-component apex isos. *)
  dec_tensor_respects_dec :
    forall {X Y X' Y' : C}
           (f f' : DecoratedCospanArrow X Y)
           (g g' : DecoratedCospanArrow X' Y')
           (Hf : dec_cospan_equiv f f')
           (Hg : dec_cospan_equiv g g'),
      fmap[F] (to (projT1 (cospan_tensor_respects
                              (dc_cospan f) (dc_cospan f')
                              (dc_cospan g) (dc_cospan g')
                              (dce_cospan_eq Hf) (dce_cospan_eq Hg))))
        ∘ dec_tensor_decoration f g
      ≈ dec_tensor_decoration f' g';

  (** Decoration interchange: the tensor of two composites equals the
      composite of two tensors, with decorations matching after the
      cospan-level apex-iso transport. *)
  dec_tensor_compose_compat_dec :
    forall {X Y Z X' Y' Z' : C}
           (g : DecoratedCospanArrow Y Z) (f : DecoratedCospanArrow X Y)
           (g' : DecoratedCospanArrow Y' Z') (f' : DecoratedCospanArrow X' Y'),
      fmap[F] (to (projT1 (cospan_tensor_compose_compat HP
                              (dc_cospan g) (dc_cospan f)
                              (dc_cospan g') (dc_cospan f'))))
        ∘ dec_tensor_decoration
            (dec_cospan_compose HP LM cospan_merge g f)
            (dec_cospan_compose HP LM cospan_merge g' f')
      ≈ dec_compose_decoration HP LM cospan_merge
          (dec_cospan_tensor g g')
          (dec_cospan_tensor f f')
}.

Set Default Proof Using "All".

(** ** Bifunctor-level lemmas, pairing cospan + decoration coherences *)

Lemma dec_cospan_tensor_id
  `{DCC : @DecCospan_Coherent C HP H_Coc MC D MD F LM
            id_decoration cospan_merge}
  `{DCBC : DecCospan_Bifunctor_Coherent} (X Y : C) :
  dec_cospan_equiv
    (dec_cospan_tensor
       (dec_cospan_id id_decoration X)
       (dec_cospan_id id_decoration Y))
    (dec_cospan_id id_decoration (X + Y)%object).
Proof.
  unshelve econstructor.
  - exact (cospan_tensor_id X Y).
  - simpl. exact (dec_tensor_id_dec X Y).
Qed.

Lemma dec_cospan_tensor_respects
  `{DCC : @DecCospan_Coherent C HP H_Coc MC D MD F LM
            id_decoration cospan_merge}
  `{DCBC : DecCospan_Bifunctor_Coherent}
      {X Y X' Y' : C}
      (f f' : DecoratedCospanArrow X Y)
      (g g' : DecoratedCospanArrow X' Y')
      (Hf : dec_cospan_equiv f f')
      (Hg : dec_cospan_equiv g g') :
  dec_cospan_equiv
    (dec_cospan_tensor f g)
    (dec_cospan_tensor f' g').
Proof.
  unshelve econstructor.
  - exact (cospan_tensor_respects
             (dc_cospan f) (dc_cospan f')
             (dc_cospan g) (dc_cospan g')
             (dce_cospan_eq Hf) (dce_cospan_eq Hg)).
  - simpl. exact (dec_tensor_respects_dec f f' g g' Hf Hg).
Qed.

Lemma dec_cospan_tensor_compose_compat
  `{DCC : @DecCospan_Coherent C HP H_Coc MC D MD F LM
            id_decoration cospan_merge}
  `{DCBC : DecCospan_Bifunctor_Coherent}
      {X Y Z X' Y' Z' : C}
      (g : DecoratedCospanArrow Y Z) (f : DecoratedCospanArrow X Y)
      (g' : DecoratedCospanArrow Y' Z') (f' : DecoratedCospanArrow X' Y') :
  dec_cospan_equiv
    (dec_cospan_tensor
       (dec_cospan_compose HP LM cospan_merge g f)
       (dec_cospan_compose HP LM cospan_merge g' f'))
    (dec_cospan_compose HP LM cospan_merge
       (dec_cospan_tensor g g')
       (dec_cospan_tensor f f')).
Proof.
  unshelve econstructor.
  - exact (cospan_tensor_compose_compat HP
             (dc_cospan g) (dc_cospan f)
             (dc_cospan g') (dc_cospan f')).
  - simpl. exact (dec_tensor_compose_compat_dec g f g' f').
Qed.

(** ** [DecoratedCospan_Bifunctor]: the Bifunctor on [DecoratedCospanCat] *)

#[export] Program Instance dec_cospan_tensor_respects_proper
  `{DCC : @DecCospan_Coherent C HP H_Coc MC D MD F LM
            id_decoration cospan_merge}
  `{DCBC : DecCospan_Bifunctor_Coherent}
  {X Y X' Y' : C} :
  Proper (equiv ==> equiv ==> equiv)
    (@dec_cospan_tensor X X' Y Y').
Next Obligation.
  proper.
  now apply dec_cospan_tensor_respects.
Qed.

Program Definition DecoratedCospan_Bifunctor
  `{DCC : @DecCospan_Coherent C HP H_Coc MC D MD F LM
            id_decoration cospan_merge}
  `{DCBC : DecCospan_Bifunctor_Coherent}
  : ((DecoratedCospanCat HP LM id_decoration cospan_merge)
       ∏ (DecoratedCospanCat HP LM id_decoration cospan_merge))
    ⟶ (DecoratedCospanCat HP LM id_decoration cospan_merge) := {|
  fobj := fun xy => @Cospan_tensor_obj C H_Coc (fst xy) (snd xy);
  fmap := fun xy uv fg => dec_cospan_tensor (fst fg) (snd fg)
|}.
Next Obligation.
  proper; simpl in *.
  apply dec_cospan_tensor_respects; assumption.
Qed.
Next Obligation.
  apply dec_cospan_tensor_id.
Qed.
Next Obligation.
  apply dec_cospan_tensor_compose_compat.
Qed.

(** ** Decorated lift of a C-morphism

    Given [f : X ~> Y] in [C], the natural decorated-cospan lift is
    [mor_as_cospan f] (apex = Y) carrying [id_decoration Y].  This is
    the canonical "structural" decoration, used to lift the
    unitor/associator/braid of [CospanCat] to [DecoratedCospanCat]. *)

Definition dec_mor_as_cospan {X Y : C} (f : X ~> Y)
  : DecoratedCospanArrow X Y :=
  {| dc_cospan := mor_as_cospan f;
     dc_decoration := id_decoration Y |}.

End DecoratedCospanSymmetric.

Section CanonicalTensor.
Context {C : Category} `{H_Coc : @Cocartesian C} `{H_Ini : @Initial C}.
Context {D : Category} `{MD : @Monoidal D} {F : C ⟶ D}.
Context (LM : @LaxMonoidalFunctor C D Coproduct_SymmetricMonoidal MD F).
Local Abbreviation Arrow := (@DecoratedCospanArrow C D MD F).

Lemma tensor_decoration_pair {x y z w : C} (f : Arrow x y) (g : Arrow z w) :
  dec_tensor_decoration LM decoration_merge f g
    ≈ pair_decoration LM (dc_decoration f) (dc_decoration g).
Proof.
  unfold dec_tensor_decoration, decoration_merge, pair_decoration.
  now rewrite fmap_id, id_left.
Qed.

Lemma tensor_decoration_add {x y z w : C} (f : Arrow x y) (g : Arrow z w) :
  dec_tensor_decoration LM decoration_merge f g
    ≈ add_decoration LM (fmap[F] inl ∘ dc_decoration f)
                        (fmap[F] inr ∘ dc_decoration g).
Proof.
  rewrite tensor_decoration_pair, <- copair_decoration.
  now rewrite merge_inl_inr, fmap_id, id_left.
Qed.

End CanonicalTensor.

Section TensorInterchange.
Context {C : Category} (HP : HasPushouts C).
Context `{H_Coc : @Cocartesian C} `{H_Ini : @Initial C}.
Context {D : Category} `{SD : @SymmetricMonoidal D} {F : C ⟶ D}.
Context (S : @SymmetricLaxMonoidalFunctor C D Coproduct_SymmetricMonoidal SD F).
Local Abbreviation LM := (@braided_is_lax _ _ _ _ _ S).

#[export] Instance DecCospan_Bifunctor_Coherent_from_lax :
  DecCospan_Bifunctor_Coherent HP LM (empty_decoration LM) decoration_merge.
Proof.
  constructor.
  - intros X Y. rewrite tensor_decoration_add.
    cbn [dec_cospan_id dc_decoration].
    now rewrite !empty_decoration_natural, add_decoration_empty_left, empty_decoration_natural.
  - intros X Y X' Y' f f' g g' [[phi [H1 H2]] Hf] [[psi [H3 H4]] Hg].
    cbn [projT1] in Hf, Hg. rewrite !tensor_decoration_pair.
    etransitivity; [apply (pair_decoration_natural LM (to phi) (to psi))|].
    now rewrite Hf, Hg.
  - intros X Y Z X' Y' Z' g f g' f'.
    rewrite tensor_decoration_add, compose_decoration_add.
    cbn [dc_decoration dec_cospan_compose dec_cospan_tensor].
    rewrite !tensor_decoration_add, !compose_decoration_add, !add_decoration_natural.
    rewrite add_decoration_exchange, !decoration_map_comp.
    apply add_decoration_respects; apply add_decoration_respects;
      (apply compose_respects; [apply fmap_respects|reflexivity]);
      (etransitivity; [apply compose_respects; [first [apply inl_merge | apply inr_merge]|reflexivity]|]);
      first [apply pushout_med_in1 | apply pushout_med_in2].
Qed.

End TensorInterchange.
