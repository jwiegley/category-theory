Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Construction.Opposite.
Require Import Category.Construction.Product.
Require Import Category.Functor.Opposite.
Require Import Category.Functor.Construction.Product.
Require Import Category.Functor.Hom.
Require Import Category.Instance.Fun.
Require Import Category.Instance.Fun.TransformLimit.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.End.
Require Import Category.Instance.Sets.Products.
Require Import Category.Structure.Wedge.
Require Import Category.Structure.End.
Require Import Category.Structure.End.Existence.
Require Import Category.Structure.Limit.Product.
Require Import Category.Structure.Limit.FromProducts.
Require Import Category.Structure.Equalizer.Fork.
Require Import Category.Theory.Coend.Yoneda.

(** * Natural transformations as an end (Mac Lane §IX.5, equation 2)

    The hom of the functor category already carries a universal wedge
    [transformation_wedge]. Compare it with the compatible families of
    [Sets_End] by sending a transformation to its components, and a
    family to the transformation obtained by evaluating its wedge.
    To form the set of families at the common hom level, the objects
    of J must fit at that level; the objects of C need not. *)
Section NaturalFamilies.
Context {J C : Category} (F G : J ⟶ C).

Definition NatHom : J^op ∏ J ⟶ Sets := Hom C ◯ (F^op ∏⟶ G).
Local Abbreviation N := ([[[J,C]]](F,G)).

Definition family_wedge {Y : Sets} (t : Y ~{Sets}~> N) : Wedge NatHom.
Proof.
  refine (@Build_Wedge _ _ NatHom Y (fun x => transformation_component F G x ∘ t) _).
  intros x y f; rewrite !comp_assoc.
  apply compose_respects; [exact (@ump_wedges _ _ _ (transformation_wedge F G) x y f)|reflexivity].
Defined.

Lemma family_roundtrip {Y : Sets} (t : Y ~{Sets}~> N) :
  transformation_mediator F G (family_wedge t) ≈ t.
Proof. intros e x; reflexivity. Qed.

Lemma family_wedge_roundtrip (W : Wedge NatHom) (x : J) :
  @wedge_map _ _ _ (family_wedge (transformation_mediator F G W)) x ≈ @wedge_map _ _ _ W x.
Proof. intro e; reflexivity. Qed.

Definition Nat_is_end : N ≅[Sets] Sets_End_obj NatHom.
Proof.
  refine {| to := Sets_End_mediator NatHom (transformation_wedge F G);
            from := transformation_mediator F G (Sets_End_Wedge NatHom) |}.
  - intros s x; reflexivity.
  - intros t x; reflexivity.
Defined.

Lemma Nat_is_end_to (t : F ⟹ G) (x : J) :
  end_projection NatHom x (to Nat_is_end t) ≈ transform[t] x.
Proof. reflexivity. Qed.

Lemma Nat_is_end_from (s : Sets_End_obj NatHom) (x : J) :
  transform[from Nat_is_end s] x ≈ end_projection NatHom x s.
Proof. reflexivity. Qed.

(** * The equalizer formula (Riehl §3.2.v)

    Use the direct product pair of §IX.6 Exercise 2, not a presentation
    of the limit of the subdivision diagram. Its two maps act on an
    arbitrary tuple, before any naturality equations are imposed. *)
Local Abbreviation HP := Sets_HasIndexedProducts.
Local Abbreviation entries := (fun x : J => NatHom (x,x)).
Local Abbreviation slots := (fun a : @ArrowIx J => NatHom (aix_dom a,aix_cod a)).
Definition Nat_objects : Sets := indexed_product entries.
Definition Nat_arrows : Sets := indexed_product slots.
Definition Nat_post : Nat_objects ~{Sets}~> Nat_arrows := end_pair_left HP NatHom.
Definition Nat_pre : Nat_objects ~{Sets}~> Nat_arrows := end_pair_right HP NatHom.

Lemma Nat_post_at (s : Nat_objects) {x y : J} (f : x ~> y) :
  Nat_post s (mk_arrow f) ≈ fmap[G] f ∘ s x.
Proof. simpl; rewrite fmap_id, id_right; reflexivity. Qed.

Lemma Nat_pre_at (s : Nat_objects) {x y : J} (f : x ~> y) :
  Nat_pre s (mk_arrow f) ≈ s y ∘ fmap[F] f.
Proof. simpl; rewrite fmap_id, id_left; reflexivity. Qed.

Definition Nat_components : N ~{Sets}~> Nat_objects :=
  unique_obj (iprod_desc (indexed_product_ump entries) (transformation_component F G)).

Lemma Nat_components_at (t : F ⟹ G) (x : J) :
  Nat_components t x ≈ transform[t] x.
Proof. reflexivity. Qed.

Definition Nat_equalizer : IsEqualizer Nat_post Nat_pre N Nat_components.
Proof.
  constructor.
  - apply (snd (end_equalizes_iff HP NatHom Nat_components)).
    exact (@ump_wedges _ _ _ (transformation_wedge F G)).
  - intros Y u h.
    pose (W := @Build_Wedge J Sets NatHom Y (fun x => indexed_product_proj entries x ∘ u)
      (fst (end_equalizes_iff HP NatHom u) h)).
    pose (m := @ump_ends _ _ _ (transformation_end F G) W).
    refine (Build_Unique _ _ _ (unique_obj m) _ _).
    + intros e x; exact (unique_property m x e).
    + intros v hv; apply (uniqueness m); intros x e; exact (hv e x).
Defined.
End NaturalFamilies.

(** * Representable source

    For the covariant representable C(c,−) the two hom actions compute
    to the actions in [YoE]. Repackage the same families and their
    compatibility proofs across the two setoid presentations before
    applying the existing Yoneda reduction. *)
Section Representable.
Context {C : Category} (F : C ⟶ Sets) (c : C).
Local Abbreviation R := (Curried_Hom C c).
Local Abbreviation H := (NatHom R F).

Definition representable_end : Sets_End_obj H ≅[Sets] Sets_End_obj (YoE F c).
Proof.
  unshelve eapply Build_Isomorphism.
  - unshelve notypeclasses refine {| morphism := fun s : end_family H => (`1 s; _) |}.
    + exact (`2 s).
    + intros s t e x; exact (e x).
  - unshelve notypeclasses refine {| morphism := fun s : end_family (YoE F c) => (`1 s; _) |}.
    + exact (`2 s).
    + intros s t e x; exact (e x).
  - intros s x; reflexivity.
  - intros s x; reflexivity.
Defined.

Definition Nat_YoE : [[[C,Sets]]](R,F) ≅[Sets] Sets_End_obj (YoE F c) :=
  iso_compose representable_end (Nat_is_end R F).

Definition Nat_yoneda : [[[C,Sets]]](R,F) ≅[Sets] F c :=
  iso_compose (yoneda_reduction F c) Nat_YoE.

Lemma Nat_yoneda_eval (t : R ⟹ F) : to Nat_yoneda t ≈ transform[t] c id.
Proof. reflexivity. Qed.
End Representable.
