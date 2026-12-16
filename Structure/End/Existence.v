Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Construction.Product.
Require Import Category.Construction.Opposite.
Require Import Category.Functor.Bifunctor.
Require Import Category.Structure.Wedge.
Require Import Category.Structure.End.
Require Import Category.Structure.End.Limit.
Require Import Category.Structure.Complete.
Require Import Category.Structure.Limit.Product.
Require Import Category.Structure.Limit.FromProducts.
Require Import Category.Structure.Equalizer.Fork.

(** * Existence of small ends (Mac Lane §IX.5 Corollary 2)

    Smallness puts both objects and arrows of C within the shape
    universe of completeness. The target's objects need not be small.
    The limit of the section functor restricts to a universal wedge. *)
Definition complete_has_ends@{o h d +} {X : Category@{d h h}}
  (H : @Complete@{h h h d} X) {C : Category@{o h h}} (S : C^op ∏ C ⟶ X) : End S :=
  limit_diagram_end (subdivision_end_diagram S) (H _ (SubdivisionFunctor S)).

(** * A direct construction (Mac Lane §IX.6 Exercise 2)

    Take the product P of the diagonal values S(x,x), and the product Q
    of S(x,y) over arrows f : x → y. Each arrow gives two ways of mapping
    P to its factor of Q. Equalizing the induced maps P ⇉ Q imposes all
    the wedge equations at once. From [Structure.Limit.FromProducts] we
    use only the arrow index and joint detection by product projections. *)
Section ProductsEqualizers.
Context {X : Category} (HP : HasIndexedProducts X) (HE : HasEqualizers X).
Context {C : Category} (S : C^op ∏ C ⟶ X).

Local Abbreviation diagonal := (fun x : C => S (x,x)).
Local Abbreviation arrow_values := (fun a : @ArrowIx C => S (aix_dom a, aix_cod a)).
Local Abbreviation P := (indexed_product diagonal).
Local Abbreviation Q := (indexed_product arrow_values).
Local Abbreviation projP := (indexed_product_proj diagonal).
Local Abbreviation projQ := (indexed_product_proj arrow_values).

Definition end_source (a : @ArrowIx C) : P ~> arrow_values a :=
  bimap[S] id (aix_arr a) ∘ projP (aix_dom a).

Definition end_target (a : @ArrowIx C) : P ~> arrow_values a :=
  bimap[S] (op (aix_arr a)) id ∘ projP (aix_cod a).

Definition end_pair_left : P ~> Q :=
  unique_obj (iprod_desc (indexed_product_ump arrow_values) end_source).
Definition end_pair_right : P ~> Q :=
  unique_obj (iprod_desc (indexed_product_ump arrow_values) end_target).

Lemma end_pair_left_proj (a : @ArrowIx C) : projQ a ∘ end_pair_left ≈ end_source a.
Proof. exact (unique_property (iprod_desc (indexed_product_ump arrow_values) end_source) a). Qed.

Lemma end_pair_right_proj (a : @ArrowIx C) : projQ a ∘ end_pair_right ≈ end_target a.
Proof. exact (unique_property (iprod_desc (indexed_product_ump arrow_values) end_target) a). Qed.

Lemma end_equalizes_iff {Z : X} (u : Z ~> P) :
  end_pair_left ∘ u ≈ end_pair_right ∘ u ↔
  ∀ (x y : C) (f : x ~> y),
    bimap[S] id f ∘ (projP x ∘ u) ≈ bimap[S] (op f) id ∘ (projP y ∘ u).
Proof.
  split.
  - intros e x y f; rewrite !comp_assoc.
    change (end_source (mk_arrow f) ∘ u ≈ end_target (mk_arrow f) ∘ u).
    rewrite <- end_pair_left_proj, <- end_pair_right_proj, <- !comp_assoc, e.
    reflexivity.
  - intro h; apply (pe_iprod_ext (indexed_product_ump arrow_values)); intro a.
    rewrite !comp_assoc, end_pair_left_proj, end_pair_right_proj.
    unfold end_source, end_target; rewrite <- !comp_assoc.
    exact (h _ _ (aix_arr a)).
Qed.

Definition end_equalizer := @equalizer X HE _ _ end_pair_left end_pair_right.
Definition end_inclusion : `1 end_equalizer ~> P := `1 (`2 end_equalizer).
Local Abbreviation fork := (`2 (`2 end_equalizer)).

Definition equalizer_wedge : Wedge S :=
  @Build_Wedge _ _ S (`1 end_equalizer) (fun x => projP x ∘ end_inclusion)
    (fst (end_equalizes_iff end_inclusion) (fork_eq fork)).

Section Mediation.
Context (W : Wedge S).
Local Abbreviation tuple := (iprod_desc (indexed_product_ump diagonal) (@wedge_map _ _ S W)).

Lemma wedge_tuple_equalizes :
  end_pair_left ∘ unique_obj tuple ≈ end_pair_right ∘ unique_obj tuple.
Proof.
  apply (snd (end_equalizes_iff _)); intros x y f.
  rewrite (unique_property tuple x), (unique_property tuple y); exact (@ump_wedges _ _ S W x y f).
Qed.

Definition wedge_descent := eq_desc fork (unique_obj tuple) wedge_tuple_equalizes.

Lemma wedge_descent_leg (x : C) :
  @wedge_map _ _ S equalizer_wedge x ∘ unique_obj wedge_descent ≈ @wedge_map _ _ S W x.
Proof.
  change ((projP x ∘ end_inclusion) ∘ unique_obj wedge_descent ≈ @wedge_map _ _ S W x).
  rewrite <- comp_assoc; etransitivity.
  - apply compose_respects; [reflexivity|exact (unique_property wedge_descent)].
  - exact (unique_property tuple x).
Qed.

Lemma wedge_descent_unique (v : Wedge_to_obj S W ~> Wedge_to_obj S equalizer_wedge)
  (h : ∀ x, @wedge_map _ _ S equalizer_wedge x ∘ v ≈ @wedge_map _ _ S W x) :
  unique_obj wedge_descent ≈ v.
Proof.
  apply (uniqueness wedge_descent); symmetry; apply (uniqueness tuple).
  intro x; rewrite comp_assoc; exact (h x).
Qed.
End Mediation.

Definition products_equalizers_has_ends : End S :=
  @Build_End _ _ S equalizer_wedge (fun W =>
    Build_Unique _ _ _ (unique_obj (wedge_descent W))
      (wedge_descent_leg W) (wedge_descent_unique W)).
End ProductsEqualizers.
