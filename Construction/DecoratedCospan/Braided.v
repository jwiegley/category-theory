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
Require Import Category.Construction.Cospan.Bridging.
Require Import Category.Construction.Cospan.Hypergraph.
Require Import Category.Construction.Cospan.Symmetric.
Require Import Category.Construction.DecoratedCospan.
Require Import Category.Construction.DecoratedCospan.Category.
Require Import Category.Construction.DecoratedCospan.Symmetric.
Require Import Category.Construction.DecoratedCospan.Monoidal.

Generalizable All Variables.

(** * Braided and Symmetric Monoidal structure on [DecoratedCospanCat] *)

(* nLab: https://ncatlab.org/nlab/show/braided+monoidal+category
   nLab: https://ncatlab.org/nlab/show/symmetric+monoidal+category
   Wikipedia: https://en.wikipedia.org/wiki/Braided_monoidal_category
   Wikipedia: https://en.wikipedia.org/wiki/Symmetric_monoidal_category

   The braiding on [DC] is the decorated lift [dec_mor_as_cospan paws] of the
   C-coproduct swap [paws], carrying the canonical [id_decoration] on the apex.
   It satisfies naturality and the two hexagon identities ([hexagon_identity],
   [hexagon_identity_sym]) of a braided monoidal category, and is involutive
   ([braid ∘ braid ≈ id]) for the symmetric structure; the concept definitions
   live in Structure/Monoidal/Braided.v and Structure/Monoidal/Symmetric.v. *)

(*
    Reference: Brendan Fong, "Decorated Cospans", arXiv:1502.00872,
    Theorem 3.5 (the symmetric-monoidal / hypergraph structure; in the
    arXiv numbering 3.1 is the Definition, 3.2 the Proposition, 3.4 a
    Remark, and 3.5 the Theorem).  This module assembles the [BraidedMonoidal] and
    [SymmetricMonoidal] instances on [DecoratedCospanCat] by layering
    decoration coherences on top of [Cospan_BraidedMonoidal] /
    [Cospan_SymmetricMonoidal] from [Construction/Cospan/Symmetric.v].

    For the canonical data, [lax_braid_compat] proves naturality of the
    swap on arbitrary decorations via [pair_decoration_braid]. Both
    hexagons and involutivity have only empty decorations, so inherit
    their cospan equations without further assumptions. *)

Section DecoratedCospanBraided.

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

Local Abbreviation Dtensor f g := (dec_cospan_tensor LM cospan_merge f g).
Local Abbreviation Dcompose g f := (dec_cospan_compose HP LM cospan_merge g f).
Local Abbreviation Did X := (dec_cospan_id id_decoration X).
Local Abbreviation Dlift f := (dec_mor_as_cospan id_decoration f).

(** ** Coherence class for the Braided structure on [DecoratedCospanCat]

    The braiding on [DC] is [dec_mor_as_cospan paws]: the decorated lift
    of the C-coproduct swap, with the canonical [id_decoration] on the
    apex.  The Braided-class obligations are:

      - [braid_natural]   : the naturality square for [braid] is a
                            decorated-cospan equivalence;
      - [hexagon_identity], [hexagon_identity_sym] : the hexagon
                            coherence relating [braid] with
                            [tensor_assoc], in both forms.

    Each field below pairs the LHS and RHS of the corresponding
    obligation directly. *)

Class DecCospan_Braided_Coherent : Type := {

  (** Naturality of [braid] : as a decorated-cospan equation.
      Goal shape (matching [@braid_natural]):
        [bimap h f ∘ braid_{x,z} ≈ braid_{y,w} ∘ bimap f h]
      where the bimap is [dec_cospan_tensor] and braid is
      [Dlift paws]. *)
  dec_braid_natural_eq :
    forall {x y z w : C}
           (f : DecoratedCospanArrow x y)
           (h : DecoratedCospanArrow z w),
      dec_cospan_equiv
        (Dcompose (Dtensor h f) (Dlift (@paws C H_Coc x z)))
        (Dcompose (Dlift (@paws C H_Coc y w)) (Dtensor f h));

  (** Hexagon identity (to form).  LHS and RHS are both
      RIGHT-associated.  The corresponding [Monoidal] obligation is
      left-associated; the proof reassociates via
      [dec_cospan_compose_assoc] before applying this field. *)
  dec_hexagon_identity_eq :
    forall {x y z : C},
      dec_cospan_equiv
        (Dcompose
           (Dlift (to (@coprod_assoc C H_Coc y z x)))
           (Dcompose
              (Dlift (@paws C H_Coc x (y + z)%object))
              (Dlift (to (@coprod_assoc C H_Coc x y z)))))
        (Dcompose
           (Dtensor (Did y) (Dlift (@paws C H_Coc x z)))
           (Dcompose
              (Dlift (to (@coprod_assoc C H_Coc y x z)))
              (Dtensor (Dlift (@paws C H_Coc x y)) (Did z))));

  (** Hexagon identity (from form), RIGHT-associated. *)
  dec_hexagon_identity_sym_eq :
    forall {x y z : C},
      dec_cospan_equiv
        (Dcompose
           (Dlift (from (@coprod_assoc C H_Coc z x y)))
           (Dcompose
              (Dlift (@paws C H_Coc (x + y)%object z))
              (Dlift (from (@coprod_assoc C H_Coc x y z)))))
        (Dcompose
           (Dtensor (Dlift (@paws C H_Coc x z)) (Did y))
           (Dcompose
              (Dlift (from (@coprod_assoc C H_Coc x z y)))
              (Dtensor (Did x) (Dlift (@paws C H_Coc y z)))))
}.

Set Default Proof Using "All".

(** ** [DecoratedCospan_BraidedMonoidal] : the BraidedMonoidal instance *)

Program Definition DecoratedCospan_BraidedMonoidal
  `{DCC : @DecCospan_Coherent C HP H_Coc MC D MD F LM
            id_decoration cospan_merge}
  `{DCBC : @DecCospan_Bifunctor_Coherent C HP H_Coc MC D MD F LM
            id_decoration cospan_merge}
  `{DCMC : @DecCospan_Monoidal_Coherent C HP H_Coc H_Ini MC D MD F LM
            id_decoration cospan_merge}
  `{DCBrC : DecCospan_Braided_Coherent}
  : @BraidedMonoidal (DecoratedCospanCat HP LM id_decoration cospan_merge) := {|
  braided_is_monoidal := DecoratedCospan_Monoidal HP LM id_decoration cospan_merge;
  braid := fun X Y => Dlift (@paws C H_Coc X Y)
|}.
Next Obligation.
  (* braid_natural: arity-2 naturality.
     The Coq-level shape (after Bifunctor unfolds to [dec_cospan_tensor]):
       Dcompose (Dcompose (Dtensor h f) (Dlift paws)) ?
     We use the same pattern as in [Cospan_BraidedMonoidal] —
     re-associate the outer compose, fuse via tensor_compose_compat
     and tensor_respects, then apply the coherence field. *)
  eapply dec_cospan_equiv_trans.
  { apply (dec_cospan_compose_respects_aux HP LM id_decoration cospan_merge).
    - apply dec_cospan_equiv_refl.
    - apply dec_cospan_equiv_sym.
      apply (dec_cospan_tensor_compose_compat HP LM id_decoration cospan_merge
                h (Did _) (Did _) g). }
  eapply dec_cospan_equiv_trans.
  { apply (dec_cospan_compose_respects_aux HP LM id_decoration cospan_merge).
    - apply dec_cospan_equiv_refl.
    - apply (dec_cospan_tensor_respects HP LM id_decoration cospan_merge).
      + apply (dec_cospan_id_right HP LM id_decoration cospan_merge).
      + apply (dec_cospan_id_left HP LM id_decoration cospan_merge). }
  apply dec_cospan_equiv_sym.
  eapply dec_cospan_equiv_trans.
  { apply dec_cospan_equiv_sym.
    apply (dec_cospan_compose_assoc HP LM id_decoration cospan_merge). }
  eapply dec_cospan_equiv_trans.
  { apply (dec_cospan_compose_respects_aux HP LM id_decoration cospan_merge).
    - apply dec_cospan_equiv_sym.
      apply (dec_cospan_tensor_compose_compat HP LM id_decoration cospan_merge
               (Did _) g h (Did _)).
    - apply dec_cospan_equiv_refl. }
  eapply dec_cospan_equiv_trans.
  { apply (dec_cospan_compose_respects_aux HP LM id_decoration cospan_merge).
    - apply (dec_cospan_tensor_respects HP LM id_decoration cospan_merge).
      + apply (dec_cospan_id_left HP LM id_decoration cospan_merge).
      + apply (dec_cospan_id_right HP LM id_decoration cospan_merge).
    - apply dec_cospan_equiv_refl. }
  apply dec_cospan_equiv_sym.
  apply dec_braid_natural_eq.
Qed.
Next Obligation.
  (* Hexagon LHS and RHS are both left-associated in the Monoidal goal;
     the [dec_hexagon_identity_eq] coherence is right-associated.
     Reassociate both sides via [dec_cospan_compose_assoc_sym]. *)
  eapply dec_cospan_equiv_trans.
  { apply dec_cospan_equiv_sym.
    apply (dec_cospan_compose_assoc HP LM id_decoration cospan_merge). }
  eapply dec_cospan_equiv_trans.
  { apply dec_hexagon_identity_eq. }
  apply (dec_cospan_compose_assoc HP LM id_decoration cospan_merge).
Qed.
Next Obligation.
  eapply dec_cospan_equiv_trans.
  { apply dec_cospan_equiv_sym.
    apply (dec_cospan_compose_assoc HP LM id_decoration cospan_merge). }
  eapply dec_cospan_equiv_trans.
  { apply dec_hexagon_identity_sym_eq. }
  apply (dec_cospan_compose_assoc HP LM id_decoration cospan_merge).
Qed.

(** ** Coherence class for the Symmetric structure on [DecoratedCospanCat]

    A single field: [braid ∘ braid ≈ id] on the decorated side.
    Cospan-level: [cospan_braid_invol_C] (from [Cospan_SymmetricMonoidal]). *)

Class DecCospan_Symmetric_Coherent : Type := {
  dec_braid_invol_eq :
    forall {x y : C},
      dec_cospan_equiv
        (Dcompose (Dlift (@paws C H_Coc x y))
                  (Dlift (@paws C H_Coc y x)))
        (Did (y + x)%object)
}.

(** ** [DecoratedCospan_SymmetricMonoidal] : the SymmetricMonoidal instance *)

Program Definition DecoratedCospan_SymmetricMonoidal
  `{DCC : @DecCospan_Coherent C HP H_Coc MC D MD F LM
            id_decoration cospan_merge}
  `{DCBC : @DecCospan_Bifunctor_Coherent C HP H_Coc MC D MD F LM
            id_decoration cospan_merge}
  `{DCMC : @DecCospan_Monoidal_Coherent C HP H_Coc H_Ini MC D MD F LM
            id_decoration cospan_merge}
  `{DCBrC : DecCospan_Braided_Coherent}
  `{DCSC : DecCospan_Symmetric_Coherent}
  : @SymmetricMonoidal (DecoratedCospanCat HP LM id_decoration cospan_merge) := {|
  symmetric_is_braided := DecoratedCospan_BraidedMonoidal
|}.
Next Obligation.
  apply dec_braid_invol_eq.
Qed.

End DecoratedCospanBraided.

Section CanonicalBraid.
Context {C : Category} (HP : HasPushouts C).
Context `{H_Coc : @Cocartesian C} `{H_Ini : @Initial C}.
Context {D : Category} `{SD : @SymmetricMonoidal D} {F : C ⟶ D}.
Context (S : @SymmetricLaxMonoidalFunctor C D Coproduct_SymmetricMonoidal SD F).
Local Abbreviation LM := (@braided_is_lax _ _ _ _ _ S).
Local Abbreviation Dtensor := (dec_cospan_tensor LM decoration_merge).

#[export] Instance DecCospan_Braided_Coherent_from_lax :
  DecCospan_Braided_Coherent HP LM (empty_decoration LM) decoration_merge.
Proof.
  constructor.
  - intros x y z w f h.
    apply (dec_lift_natural HP LM (Dtensor f h) (Dtensor h f)
             coprod_comm coprod_comm coprod_comm).
    + apply cover_paws.
    + apply cover_paws.
    + cbn [dc_decoration dec_cospan_tensor]. rewrite !tensor_decoration_pair.
      apply pair_decoration_braid.
  - intros x y z. apply (empty_decoration_equiv LM); [|prove_empty_decoration..].
    eapply cospan_equiv_trans; [apply cospan_compose_assoc|].
    eapply cospan_equiv_trans; [|apply cospan_compose_assoc_sym].
    exact (@hexagon_identity _ (Cospan_BraidedMonoidal HP) x y z).
  - intros x y z. apply (empty_decoration_equiv LM); [|prove_empty_decoration..].
    eapply cospan_equiv_trans; [apply cospan_compose_assoc|].
    eapply cospan_equiv_trans; [|apply cospan_compose_assoc_sym].
    exact (@hexagon_identity_sym _ (Cospan_BraidedMonoidal HP) x y z).
Qed.

#[export] Instance DecCospan_Symmetric_Coherent_from_lax :
  DecCospan_Symmetric_Coherent HP LM (empty_decoration LM) decoration_merge.
Proof.
  constructor. intros x y. apply (empty_decoration_equiv LM); [|prove_empty_decoration..].
  exact (@cospan_braid_invol_C C H_Coc HP x y).
Qed.

End CanonicalBraid.
