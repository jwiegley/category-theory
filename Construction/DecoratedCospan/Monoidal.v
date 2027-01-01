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
Require Import Category.Construction.Cospan.Bridging.
Require Import Category.Construction.Cospan.Hypergraph.
Require Import Category.Construction.DecoratedCospan.
Require Import Category.Construction.DecoratedCospan.Category.
Require Import Category.Construction.DecoratedCospan.Symmetric.

Generalizable All Variables.

(** * Monoidal structure on [DecoratedCospanCat]

    Reference: Brendan Fong, "Decorated Cospans", arXiv:1502.00872,
    Theorem 3.5 (the symmetric-monoidal hypergraph structure on
    [F Cospan]).  This module assembles the plain [Monoidal] layer of
    that theorem on [DecoratedCospanCat HP LM id_decoration cospan_merge],
    layering a decoration coherence class on top of [Cospan_Monoidal]
    from [Construction/Cospan/Hypergraph.v].  The braiding and symmetry
    that complete Theorem 3.5 are added in the sibling [Braided] and
    [Symmetric] modules; here we ask only for a plain
    [LaxMonoidalFunctor], which suffices for the associator and unitors.

    nLab: https://ncatlab.org/nlab/show/decorated+cospan
    Wikipedia: https://en.wikipedia.org/wiki/Monoidal_category

    In library notation the monoidal data follows Fong's Theorem 3.5:
    the tensor of objects is the coproduct ([I := initial_obj], and
    [tensor := DecoratedCospan_Bifunctor], whose object part is the
    coproduct [X + Y]); the tensor of morphisms combines the two
    decorations via the laxator [lax_ap[F]] (see [dec_tensor_decoration]
    in [Symmetric]); the monoidal unit is the initial object [0]
    decorated trivially; and the associator/unitors are the [Dlift] of
    the corresponding [Cocartesian] isos [coprod_assoc],
    [coprod_zero_l], [coprod_zero_r], each carrying [id_decoration] on
    its codomain apex.

    For the canonical choices, [dec_lift_natural] reduces the naturality
    equations to squares on apexes. The remaining diagrams have only empty
    decorations, so lift directly from [Cospan_Monoidal]. These arguments
    use plain laxity; the bifunctor feeding the builder uses symmetry for
    interchange. *)

Section DecoratedCospanMonoidal.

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

(** Local aliases that fix the [LM], [cospan_merge], [id_decoration]
    arguments to those of the ambient section, so the proofs below
    don't have to re-pass them at every use. *)

Local Abbreviation Dtensor f g := (dec_cospan_tensor LM cospan_merge f g).
Local Abbreviation Dcompose g f := (dec_cospan_compose HP LM cospan_merge g f).
Local Abbreviation Did X := (dec_cospan_id id_decoration X).
Local Abbreviation Dlift f := (dec_mor_as_cospan id_decoration f).

(** ** Coherence class for the Monoidal structure on [DecoratedCospanCat]

    Each field states a [dec_cospan_equiv] between the decorated-cospan
    LHS and RHS of the corresponding [Monoidal] obligation, with the
    unitors and associator on each side built as [Dlift] of the
    underlying C-iso (carrying the canonical [id_decoration]).

    The cospan-level part of every such equivalence is supplied
    generically (via [Cospan_Monoidal]); the decoration part — i.e.,
    that the apex iso of the cospan-level equivalence transports the
    LHS decoration to the RHS decoration — is the genuine content of
    each field.  For concrete decoration data (Fong's circuits, Markov
    processes) each field reduces to a short calculation in the lax
    monoidal data. *)

Class DecCospan_Monoidal_Coherent : Type := {

  (** Naturality of [to (unit_left)]: as a decorated-cospan equation. *)
  dec_to_unit_left_natural_eq :
    forall {x y : C} (g : DecoratedCospanArrow x y),
      dec_cospan_equiv
        (Dcompose g (Dlift (to (@coprod_zero_l C H_Coc H_Ini x))))
        (Dcompose (Dlift (to (@coprod_zero_l C H_Coc H_Ini y)))
                  (Dtensor (Did 0%object) g));

  (** Naturality of [from (unit_left)]. *)
  dec_from_unit_left_natural_eq :
    forall {x y : C} (g : DecoratedCospanArrow x y),
      dec_cospan_equiv
        (Dcompose (Dtensor (Did 0%object) g)
                  (Dlift (from (@coprod_zero_l C H_Coc H_Ini x))))
        (Dcompose (Dlift (from (@coprod_zero_l C H_Coc H_Ini y))) g);

  (** Naturality of [to (unit_right)]. *)
  dec_to_unit_right_natural_eq :
    forall {x y : C} (g : DecoratedCospanArrow x y),
      dec_cospan_equiv
        (Dcompose g (Dlift (to (@coprod_zero_r C H_Coc H_Ini x))))
        (Dcompose (Dlift (to (@coprod_zero_r C H_Coc H_Ini y)))
                  (Dtensor g (Did 0%object)));

  (** Naturality of [from (unit_right)]. *)
  dec_from_unit_right_natural_eq :
    forall {x y : C} (g : DecoratedCospanArrow x y),
      dec_cospan_equiv
        (Dcompose (Dtensor g (Did 0%object))
                  (Dlift (from (@coprod_zero_r C H_Coc H_Ini x))))
        (Dcompose (Dlift (from (@coprod_zero_r C H_Coc H_Ini y))) g);

  (** Naturality of [to (tensor_assoc)]. *)
  dec_to_tensor_assoc_natural_eq :
    forall {x y z w v u : C}
           (g : DecoratedCospanArrow x y)
           (h : DecoratedCospanArrow z w)
           (i : DecoratedCospanArrow v u),
      dec_cospan_equiv
        (Dcompose (Dtensor g (Dtensor h i))
                  (Dlift (to (@coprod_assoc C H_Coc x z v))))
        (Dcompose (Dlift (to (@coprod_assoc C H_Coc y w u)))
                  (Dtensor (Dtensor g h) i));

  (** Naturality of [from (tensor_assoc)]. *)
  dec_from_tensor_assoc_natural_eq :
    forall {x y z w v u : C}
           (g : DecoratedCospanArrow x y)
           (h : DecoratedCospanArrow z w)
           (i : DecoratedCospanArrow v u),
      dec_cospan_equiv
        (Dcompose (Dtensor (Dtensor g h) i)
                  (Dlift (from (@coprod_assoc C H_Coc x z v))))
        (Dcompose (Dlift (from (@coprod_assoc C H_Coc y w u)))
                  (Dtensor g (Dtensor h i)));

  (** Triangle identity. *)
  dec_triangle_identity_eq :
    forall {x y : C},
      dec_cospan_equiv
        (Dtensor (Dlift (to (@coprod_zero_r C H_Coc H_Ini x))) (Did y))
        (Dcompose (Dtensor (Did x)
                           (Dlift (to (@coprod_zero_l C H_Coc H_Ini y))))
                  (Dlift (to (@coprod_assoc C H_Coc x 0%object y))));

  (** Pentagon identity.

      LHS reads (right-to-left, as Coq composes):
        [bimap α_{xyz} id_w] : ((x+y)+z)+w → (x+(y+z))+w
        [α_{x,(y+z),w}]      : (x+(y+z))+w → x+((y+z)+w)
        [bimap id_x α_{yzw}] : x+((y+z)+w) → x+(y+(z+w))
      RHS: [α_{x,y,(z+w)} ∘ α_{(x+y),z,w}]
        ((x+y)+z)+w → (x+y)+(z+w) → x+(y+(z+w)). *)
  dec_pentagon_identity_eq :
    forall {x y z w : C},
      dec_cospan_equiv
        (Dcompose
           (Dtensor (Did x) (Dlift (to (@coprod_assoc C H_Coc y z w))))
           (Dcompose
              (Dlift (to (@coprod_assoc C H_Coc x (y + z)%object w)))
              (Dtensor (Dlift (to (@coprod_assoc C H_Coc x y z))) (Did w))))
        (Dcompose
           (Dlift (to (@coprod_assoc C H_Coc x y (z + w)%object)))
           (Dlift (to (@coprod_assoc C H_Coc (x + y)%object z w))));

  (** Decoration coherence for the unit_left iso laws.  The [to ∘ from]
      composite of [dec_iso_lift coprod_zero_l] reduces to [id] in
      [DC]; this requires the decoration coherence on the identity-cospan
      result of composing [Dlift (to phi)] with [Dlift (from phi)].  The
      cospan-level fact comes from [iso_to_from] / [iso_from_to] of
      [mor_iso_lift].  This single field handles all unitor / associator
      iso-laws uniformly because the decoration-side is the same
      [id_decoration]-composite reduction in every case. *)
  dec_iso_lift_to_from :
    forall {X Y : C} (phi : X ≅ Y),
      dec_cospan_equiv
        (Dcompose (Dlift (to phi)) (Dlift (from phi)))
        (Did Y);

  dec_iso_lift_from_to :
    forall {X Y : C} (phi : X ≅ Y),
      dec_cospan_equiv
        (Dcompose (Dlift (from phi)) (Dlift (to phi)))
        (Did X)
}.

Set Default Proof Using "All".

(** ** [DecoratedCospan_Monoidal] : the Monoidal instance

    Each obligation is dispatched by the corresponding coherence-class
    field.  The structural iso-laws use [dec_iso_lift_to_from] /
    [dec_iso_lift_from_to]; the naturality / triangle / pentagon
    obligations use the matching [dec_*_eq] field. *)

Program Definition DecoratedCospan_Monoidal
  `{DCC : @DecCospan_Coherent C HP H_Coc MC D MD F LM
            id_decoration cospan_merge}
  `{DCBC : @DecCospan_Bifunctor_Coherent C HP H_Coc MC D MD F LM
            id_decoration cospan_merge}
  `{DCMC : DecCospan_Monoidal_Coherent} :
  @Monoidal (DecoratedCospanCat HP LM id_decoration cospan_merge) := {|
  I := @initial_obj C H_Ini;
  tensor := DecoratedCospan_Bifunctor HP LM id_decoration cospan_merge;
  unit_left :=
    fun X => {| to   := Dlift (to (@coprod_zero_l C H_Coc H_Ini X));
                from := Dlift (from (@coprod_zero_l C H_Coc H_Ini X));
                iso_to_from := _;
                iso_from_to := _ |};
  unit_right :=
    fun X => {| to   := Dlift (to (@coprod_zero_r C H_Coc H_Ini X));
                from := Dlift (from (@coprod_zero_r C H_Coc H_Ini X));
                iso_to_from := _;
                iso_from_to := _ |};
  tensor_assoc :=
    fun X Y Z => {| to   := Dlift (to (@coprod_assoc C H_Coc X Y Z));
                    from := Dlift (from (@coprod_assoc C H_Coc X Y Z));
                    iso_to_from := _;
                    iso_from_to := _ |}
|}.
Next Obligation. apply (dec_iso_lift_to_from (@coprod_zero_l C H_Coc H_Ini X)). Qed.
Next Obligation. apply (dec_iso_lift_from_to (@coprod_zero_l C H_Coc H_Ini X)). Qed.
Next Obligation. apply (dec_iso_lift_to_from (@coprod_zero_r C H_Coc H_Ini X)). Qed.
Next Obligation. apply (dec_iso_lift_from_to (@coprod_zero_r C H_Coc H_Ini X)). Qed.
Next Obligation. apply (dec_iso_lift_to_from (@coprod_assoc C H_Coc X Y Z)). Qed.
Next Obligation. apply (dec_iso_lift_from_to (@coprod_assoc C H_Coc X Y Z)). Qed.
Next Obligation. apply dec_to_unit_left_natural_eq. Qed.
Next Obligation. apply dec_from_unit_left_natural_eq. Qed.
Next Obligation. apply dec_to_unit_right_natural_eq. Qed.
Next Obligation. apply dec_from_unit_right_natural_eq. Qed.
Next Obligation. apply dec_to_tensor_assoc_natural_eq. Qed.
Next Obligation. apply dec_from_tensor_assoc_natural_eq. Qed.
Next Obligation. apply dec_triangle_identity_eq. Qed.
Next Obligation.
  (* Reassociate via dec_cospan_compose_assoc_sym, then apply the proved identity. *)
  eapply dec_cospan_equiv_trans.
  { apply dec_cospan_equiv_sym.
    apply (dec_cospan_compose_assoc HP LM id_decoration cospan_merge).
  }
  apply dec_pentagon_identity_eq.
Qed.

End DecoratedCospanMonoidal.

Set Default Proof Using "Type".

Section EmptyDecoration.
Context {C : Category} (HP : HasPushouts C).
Context `{H_Coc : @Cocartesian C} `{H_Ini : @Initial C}.
Context {D : Category} `{MD : @Monoidal D} {F : C ⟶ D}.
Context (LM : @LaxMonoidalFunctor C D Coproduct_SymmetricMonoidal MD F).
Local Abbreviation Arrow := (@DecoratedCospanArrow C D MD F).
Local Abbreviation DC := (DecoratedCospanCat HP LM (empty_decoration LM) decoration_merge).
Local Abbreviation Dtensor := (dec_cospan_tensor LM decoration_merge).
Local Abbreviation Dcompose := (dec_cospan_compose HP LM decoration_merge).
Local Abbreviation Dlift := (dec_mor_as_cospan (empty_decoration LM)).

Definition decorate_empty {x y : C} (f : CospanArrow x y) : Arrow x y :=
  {| dc_cospan := f; dc_decoration := empty_decoration LM (cospan_apex f) |}.

Definition has_empty_decoration {x y : C} (f : Arrow x y) :=
  dc_decoration f ≈ empty_decoration LM (cospan_apex (dc_cospan f)).

Lemma compose_empty {x y z : C} (g : Arrow y z) (f : Arrow x y) :
  has_empty_decoration g -> has_empty_decoration f -> has_empty_decoration (Dcompose g f).
Proof.
  unfold has_empty_decoration. intros Hg Hf. cbn [dc_decoration dec_cospan_compose].
  rewrite compose_decoration_add, Hg, Hf, !empty_decoration_natural.
  apply add_decoration_empty_left.
Qed.

Lemma tensor_empty {x y z w : C} (f : Arrow x y) (g : Arrow z w) :
  has_empty_decoration f -> has_empty_decoration g -> has_empty_decoration (Dtensor f g).
Proof.
  unfold has_empty_decoration. intros Hf Hg. cbn [dc_decoration dec_cospan_tensor].
  rewrite tensor_decoration_add, Hg, Hf, !empty_decoration_natural.
  apply add_decoration_empty_left.
Qed.

Lemma empty_decoration_equiv {x y : C} (f g : Arrow x y) :
  cospan_equiv (dc_cospan f) (dc_cospan g) ->
  has_empty_decoration f -> has_empty_decoration g -> dec_cospan_equiv f g.
Proof.
  unfold has_empty_decoration. intros H Hf Hg.
  refine {| dce_cospan_eq := H |}. now rewrite Hf, Hg, empty_decoration_natural.
Qed.

End EmptyDecoration.

Ltac prove_empty_decoration :=
  first [apply compose_empty; prove_empty_decoration
        |apply tensor_empty; prove_empty_decoration
        |unfold has_empty_decoration; reflexivity].

Section CanonicalMonoidal.
Context {C : Category} (HP : HasPushouts C).
Context `{H_Coc : @Cocartesian C} `{H_Ini : @Initial C}.
Context {D : Category} `{MD : @Monoidal D} {F : C ⟶ D}.
Context (LM : @LaxMonoidalFunctor C D Coproduct_SymmetricMonoidal MD F).
Local Abbreviation Arrow := (@DecoratedCospanArrow C D MD F).
Local Abbreviation DC := (DecoratedCospanCat HP LM (empty_decoration LM) decoration_merge).
Local Abbreviation Dtensor := (dec_cospan_tensor LM decoration_merge).
Local Abbreviation Dcompose := (dec_cospan_compose HP LM decoration_merge).
Local Abbreviation Dlift := (dec_mor_as_cospan (empty_decoration LM)).

Definition dec_iso_lift {x y : C} (i : x ≅ y) : @Isomorphism DC x y.
Proof.
  unshelve refine (@Build_Isomorphism DC x y (Dlift (to i)) (Dlift (from i)) _ _).
  - apply (empty_decoration_equiv LM); [exact (iso_to_from (mor_iso_lift HP i))| |];
      prove_empty_decoration.
  - apply (empty_decoration_equiv LM); [exact (iso_from_to (mor_iso_lift HP i))| |];
      prove_empty_decoration.
Defined.

(** A square of apex isomorphisms lifts when its middle map transports
    the decoration. Collapse the two boundary pushouts before comparing. *)
Lemma dec_lift_natural {x y u v : C} (f : Arrow x y) (g : Arrow u v)
    (i : x ≅ u) (j : y ≅ v)
    (k : cospan_apex (dc_cospan f) ≅ cospan_apex (dc_cospan g)) :
  to k ∘ cospan_in1 (dc_cospan f) ≈ cospan_in1 (dc_cospan g) ∘ to i ->
  to k ∘ cospan_in2 (dc_cospan f) ≈ cospan_in2 (dc_cospan g) ∘ to j ->
  fmap[F] (to k) ∘ dc_decoration f ≈ dc_decoration g ->
  dec_cospan_equiv (Dcompose g (Dlift (to i))) (Dcompose (Dlift (to j)) f).
Proof.
  intros H1 H2 Hd.
  pose (l := {| dc_cospan := Build_CospanArrow _
    (cospan_in1 (dc_cospan g) ∘ to i) (cospan_in2 (dc_cospan g));
    dc_decoration := dc_decoration g |} : Arrow x v).
  pose (r := {| dc_cospan := Build_CospanArrow _
    (cospan_in1 (dc_cospan f)) (cospan_in2 (dc_cospan f) ∘ from j);
    dc_decoration := dc_decoration f |} : Arrow x v).
  eapply dec_cospan_equiv_trans with (g:=l).
  - unshelve econstructor.
    { exact (cospan_compose_mor_as_cospan_right HP (dc_cospan g) (to i)). }
    cbn [dc_decoration dec_cospan_compose]. rewrite compose_decoration_add.
    cbn [dc_decoration dec_mor_as_cospan].
    rewrite empty_decoration_natural, add_decoration_empty_left, decoration_map_comp.
    apply decoration_map_id, pushout_med_in2.
  - apply dec_cospan_equiv_sym. eapply dec_cospan_equiv_trans with (g:=r).
    + unshelve econstructor.
      { exact (cospan_compose_mor_iso_left HP (dc_cospan f) j). }
      cbn [dc_decoration dec_cospan_compose]. rewrite compose_decoration_add.
      cbn [dc_decoration dec_mor_as_cospan].
      rewrite empty_decoration_natural, add_decoration_empty_right, decoration_map_comp.
      apply decoration_map_id, pushout_med_in1.
    + unshelve econstructor.
      * exists k. split; [exact H1|].
        change (to k ∘ (cospan_in2 (dc_cospan f) ∘ from j) ≈ cospan_in2 (dc_cospan g)).
        now rewrite comp_assoc, H2, <- comp_assoc, iso_to_from, id_right.
      * exact Hd.
Qed.

Local Abbreviation Did := (dec_cospan_id (empty_decoration LM)).

Lemma dec_unit_left_natural {x y : C} (f : Arrow x y) :
  dec_cospan_equiv (Dcompose f (Dlift (to coprod_zero_l)))
                   (Dcompose (Dlift (to coprod_zero_l)) (Dtensor (Did 0%object) f)).
Proof.
  apply (dec_lift_natural (Dtensor (Did 0%object) f) f coprod_zero_l coprod_zero_l coprod_zero_l).
  - symmetry. exact (@to_unit_left_natural C Coproduct_SymmetricMonoidal _ _ (cospan_in1 (dc_cospan f))).
  - symmetry. exact (@to_unit_left_natural C Coproduct_SymmetricMonoidal _ _ (cospan_in2 (dc_cospan f))).
  - cbn [dc_decoration dec_cospan_tensor]. rewrite tensor_decoration_add.
    cbn [dc_decoration dec_cospan_id].
    rewrite empty_decoration_natural, add_decoration_empty_left, decoration_map_comp.
    apply decoration_map_id, inr_merge.
Qed.

Lemma dec_unit_right_natural {x y : C} (f : Arrow x y) :
  dec_cospan_equiv (Dcompose f (Dlift (to coprod_zero_r)))
                   (Dcompose (Dlift (to coprod_zero_r)) (Dtensor f (Did 0%object))).
Proof.
  apply (dec_lift_natural (Dtensor f (Did 0%object)) f coprod_zero_r coprod_zero_r coprod_zero_r).
  - symmetry. exact (@to_unit_right_natural C Coproduct_SymmetricMonoidal _ _ (cospan_in1 (dc_cospan f))).
  - symmetry. exact (@to_unit_right_natural C Coproduct_SymmetricMonoidal _ _ (cospan_in2 (dc_cospan f))).
  - cbn [dc_decoration dec_cospan_tensor]. rewrite tensor_decoration_add.
    cbn [dc_decoration dec_cospan_id].
    rewrite empty_decoration_natural, add_decoration_empty_right, decoration_map_comp.
    apply decoration_map_id, inl_merge.
Qed.

Lemma dec_tensor_assoc_natural {x y z w v u : C}
    (g : Arrow x y) (h : Arrow z w) (i : Arrow v u) :
  dec_cospan_equiv (Dcompose (Dtensor g (Dtensor h i)) (Dlift (to coprod_assoc)))
                   (Dcompose (Dlift (to coprod_assoc)) (Dtensor (Dtensor g h) i)).
Proof.
  apply (dec_lift_natural (Dtensor (Dtensor g h) i) (Dtensor g (Dtensor h i)) coprod_assoc coprod_assoc coprod_assoc).
  - apply cover_assoc_to.
  - apply cover_assoc_to.
  - cbn [dc_decoration dec_cospan_tensor]. rewrite !tensor_decoration_pair.
    cbn [dc_decoration dec_cospan_tensor]. rewrite !tensor_decoration_pair.
    apply pair_decoration_assoc.
Qed.

#[export] Instance DecCospan_Monoidal_Coherent_from_lax :
  DecCospan_Monoidal_Coherent HP LM (empty_decoration LM) decoration_merge.
Proof.
  constructor.
  - exact (@dec_unit_left_natural).
  - intros x y g. exact (from_naturality_of_to_M
      (dec_iso_lift coprod_zero_l) (dec_iso_lift coprod_zero_l)
      g (Dtensor (Did 0%object) g) (dec_unit_left_natural g)).
  - exact (@dec_unit_right_natural).
  - intros x y g. exact (from_naturality_of_to_M
      (dec_iso_lift coprod_zero_r) (dec_iso_lift coprod_zero_r)
      g (Dtensor g (Did 0%object)) (dec_unit_right_natural g)).
  - exact (@dec_tensor_assoc_natural).
  - intros x y z w v u g h i. exact (from_naturality_of_to_M
      (dec_iso_lift coprod_assoc) (dec_iso_lift coprod_assoc)
      (Dtensor g (Dtensor h i)) (Dtensor (Dtensor g h) i) (dec_tensor_assoc_natural g h i)).
  - intros x y. apply (empty_decoration_equiv LM);
      [exact (@cospan_triangle_identity C H_Coc H_Ini HP x y)| |]; prove_empty_decoration.
  - intros x y z w. apply (empty_decoration_equiv LM);
      [exact (@cospan_pentagon_identity C H_Coc HP x y z w)| |]; prove_empty_decoration.
  - intros X Y phi. exact (iso_to_from (dec_iso_lift phi)).
  - intros X Y phi. exact (iso_from_to (dec_iso_lift phi)).
Qed.

End CanonicalMonoidal.
