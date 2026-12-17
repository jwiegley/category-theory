Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Construction.Product.
Require Import Category.Construction.Opposite.
Require Import Category.Functor.Bifunctor.
Require Import Category.Functor.Opposite.
Require Import Category.Natural.Transformation.Opposite.
Require Import Category.Instance.Fun.
Require Import Category.Structure.Wedge.
Require Import Category.Structure.End.
Require Import Category.Structure.Coend.

(** * Functoriality of ends and coends

    Mac Lane, Categories for the Working Mathematician, 2nd ed.,
    §IX.7, Proposition 1 (p. 228), equations (1) and (2).
    Postcompose the legs of a wedge with the diagonal components of the
    transformation. Naturality makes this a wedge over the new integrand.
    The target end's universal property then supplies the map and its laws. *)
Section Ends.
Context {C X : Category} {S T : C^op ∏ C ⟶ X} (gamma : S ⟹ T).

Definition wedge_along (W : Wedge S) : Wedge T.
Proof using Type gamma.
  refine (@Build_Wedge C X T (Wedge_to_obj S W)
    (fun c => transform[gamma] (c,c) ∘ @wedge_map _ _ S W c) _).
  intros a b f; unfold bimap; simpl.
  rewrite !comp_assoc.
  rewrite (naturality gamma (a,a) (a,b) (id,f)),
          (naturality gamma (b,b) (a,b) (op f,id)).
  rewrite <- !(comp_assoc (transform[gamma] (a,b))).
  apply compose_respects; [reflexivity|exact (@ump_wedges _ _ S W a b f)].
Defined.

Definition end_fmap (E : End S) (E' : End T) :
  E ~{X}~> E' :=
  unique_obj (@ump_ends _ _ T E' (wedge_along (@end_wedge _ _ S E))).

Lemma end_fmap_leg (E : End S) (E' : End T) (c : C) :
  @wedge_map _ _ T (@end_wedge _ _ T E') c ∘ end_fmap E E' ≈
  transform[gamma] (c,c) ∘ @wedge_map _ _ S (@end_wedge _ _ S E) c.
Proof. exact (unique_property (@ump_ends _ _ T E' (wedge_along (@end_wedge _ _ S E))) c). Qed.

Lemma end_fmap_unique (E : End S) (E' : End T) (f : E ~{X}~> E') :
  (∀ c, @wedge_map _ _ T (@end_wedge _ _ T E') c ∘ f ≈
    transform[gamma] (c,c) ∘ @wedge_map _ _ S (@end_wedge _ _ S E) c) → f ≈ end_fmap E E'.
Proof.
  intro h; symmetry.
  exact (uniqueness (@ump_ends _ _ T E' (wedge_along (@end_wedge _ _ S E))) f h).
Qed.
End Ends.

Section Laws.
Context {C X : Category} {S T U : C^op ∏ C ⟶ X}.

Lemma end_fmap_respects (E : End S) (E' : End T)
  (gamma delta : S ⟹ T) (h : gamma ≈ delta) :
  end_fmap gamma E E' ≈ end_fmap delta E E'.
Proof.
  apply end_fmap_unique; intro c; rewrite end_fmap_leg.
  apply compose_respects; [exact (h (c,c))|reflexivity].
Qed.

Lemma end_fmap_id (E : End S) : end_fmap nat_id E E ≈ id.
Proof.
  symmetry; apply end_fmap_unique; intro c.
  simpl; rewrite fmap_id, id_right, id_left; reflexivity.
Qed.

Lemma end_fmap_comp (E : End S) (E' : End T) (E'' : End U)
  (gamma : S ⟹ T) (delta : T ⟹ U) :
  end_fmap (nat_compose delta gamma) E E'' ≈ end_fmap delta E' E'' ∘ end_fmap gamma E E'.
Proof.
  symmetry; apply end_fmap_unique; intro c.
  rewrite comp_assoc, (end_fmap_leg delta E' E'' c).
  rewrite <- (comp_assoc (transform[delta] (c,c))), (end_fmap_leg gamma E E' c).
  apply comp_assoc.
Qed.
End Laws.

(** The opposite of the product converts to the product of opposites.
    Read the same end construction in [X^op], with the two end arguments
    reversed because the opposite transformation reverses direction. *)
Section Coends.
Context {C X : Category} {S T U : C^op ∏ C ⟶ X}.

Definition coend_fmap (gamma : S ⟹ T) (E : Coend S) (E' : Coend T) :
  coend_obj E ~{X}~> coend_obj E' :=
  @end_fmap (C^op) (X^op) (T^op) (S^op) (Opposite_Transform gamma) E' E.

Lemma coend_fmap_inj (gamma : S ⟹ T) (E : Coend S) (E' : Coend T) (c : C) :
  coend_fmap gamma E E' ∘ @coend_inj _ _ _ E c ≈
  @coend_inj _ _ _ E' c ∘ transform[gamma] (c,c).
Proof. exact (@end_fmap_leg (C^op) (X^op) (T^op) (S^op) (Opposite_Transform gamma) E' E c). Qed.

Lemma coend_fmap_cowedge (gamma : S ⟹ T) (E' : Coend T) :
  Cowedge_cond S (coend_obj E')
    (fun c => @coend_inj _ _ _ E' c ∘ transform[gamma] (c,c)).
Proof.
  intros x y f; symmetry.
  exact (@ump_wedges (C^op) (X^op) (S^op)
    (@wedge_along (C^op) (X^op) (T^op) (S^op) (Opposite_Transform gamma)
      (@end_wedge (C^op) (X^op) (T^op) E')) y x (op f)).
Qed.

Lemma coend_fmap_unique (gamma : S ⟹ T) (E : Coend S) (E' : Coend T)
  (f : coend_obj E ~{X}~> coend_obj E') :
  (∀ c, f ∘ @coend_inj _ _ _ E c ≈ @coend_inj _ _ _ E' c ∘ transform[gamma] (c,c)) →
  f ≈ coend_fmap gamma E E'.
Proof. exact (@end_fmap_unique (C^op) (X^op) (T^op) (S^op) (Opposite_Transform gamma) E' E f). Qed.

Lemma coend_fmap_respects (E : Coend S) (E' : Coend T)
  (gamma delta : S ⟹ T) (h : gamma ≈ delta) :
  coend_fmap gamma E E' ≈ coend_fmap delta E E'.
Proof.
  apply (end_fmap_respects E' E); intro c; exact (h c).
Qed.

End Coends.

Section CoendLaws.
Context {C X : Category} {S T U : C^op ∏ C ⟶ X}.

Lemma coend_fmap_id (E : Coend S) : coend_fmap (S:=S) (T:=S) nat_id E E ≈ id.
Proof.
  unfold coend_fmap; transitivity (@end_fmap (C^op) (X^op) (S^op) (S^op) nat_id E E).
  - apply (end_fmap_respects E E); intro c; reflexivity.
  - exact (@end_fmap_id (C^op) (X^op) (S^op) E).
Qed.

Lemma coend_fmap_comp (E : Coend S) (E' : Coend T) (E'' : Coend U)
  (gamma : S ⟹ T) (delta : T ⟹ U) :
  coend_fmap (nat_compose delta gamma) E E'' ≈ coend_fmap delta E' E'' ∘ coend_fmap gamma E E'.
Proof.
  unfold coend_fmap; transitivity (@end_fmap (C^op) (X^op) (U^op) (S^op)
    (nat_compose (Opposite_Transform gamma) (Opposite_Transform delta)) E'' E).
  - apply (end_fmap_respects E'' E); intro c; reflexivity.
  - exact (@end_fmap_comp (C^op) (X^op) (U^op) (T^op) (S^op) E'' E' E
      (Opposite_Transform delta) (Opposite_Transform gamma)).
Qed.
End CoendLaws.

(** A chosen end (or coend) for every integrand suffices. These are
    functors on the full functor category, with natural transformations
    compared componentwise. The map construction itself only needs the
    two chosen ends or coends involved. *)
Section Functors.
Context (C X : Category).
Local Abbreviation B := ([C^op ∏ C, X])%category.

Definition EndFunctor (choose : ∀ S : B, End S) : B ⟶ X.
Proof.
  refine {| fobj := fun S => (choose S : X);
            fmap := fun S T gamma => end_fmap gamma (choose S) (choose T) |}.
  - intros S T gamma delta h; exact (end_fmap_respects (choose S) (choose T) gamma delta h).
  - intro S; exact (end_fmap_id (choose S)).
  - intros S T U delta gamma; exact (end_fmap_comp (choose S) (choose T) (choose U) gamma delta).
Defined.

Definition CoendFunctor (choose : ∀ S : B, Coend S) : B ⟶ X.
Proof.
  refine {| fobj := fun S => coend_obj (choose S);
            fmap := fun S T gamma => coend_fmap gamma (choose S) (choose T) |}.
  - intros S T gamma delta h; exact (coend_fmap_respects (choose S) (choose T) gamma delta h).
  - intro S; exact (coend_fmap_id (choose S)).
  - intros S T U delta gamma; exact (coend_fmap_comp (choose S) (choose T) (choose U) gamma delta).
Defined.
End Functors.
