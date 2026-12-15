Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Theory.Dinatural.
Require Import Category.Construction.Product.
Require Import Category.Construction.Opposite.
Require Import Category.Functor.Diagonal.
Require Import Category.Functor.Bifunctor.
Require Import Category.Functor.Bifunctor.Partial.
Require Import Category.Functor.Opposite.
Require Import Category.Functor.Construction.Product.
Require Import Category.Functor.Hom.
Require Import Category.Structure.Terminal.
Require Import Category.Instance.Sets.
Require Import Category.Instance.One.
Require Import Category.Instance.Fun.

(** * Dummy variables (Mac Lane, CWM §IX.4)

    The projection [P] deletes the dummy slots. Factorization here is in
    the strict functor setoid: objects agree, arrows agree up to [≈] after
    transport. A natural isomorphism alone would allow the objects to vary. *)
Definition Dummy {I J B : Category} (P : I ⟶ J) (F : I ⟶ B) :=
  { G : J ⟶ B & @equiv _ Functor_StrictEq_Setoid F (G ◯ P) }.

Section DummyVariables.
Context {C D B : Category} (F : C ∏ D ⟶ B).

Definition DummyFirst := Dummy (@Snd C D) F.
Definition DummySecond := Dummy (@Fst C D) F.
Definition DummyBoth := { b : B & @equiv _ Functor_StrictEq_Setoid F (Δ(b)) }.

(** Forgetting both arguments amounts to factoring through the point. *)
Lemma dummy_both_iff : Dummy (Erase (C ∏ D)) F ↔ DummyBoth.
Proof.
  split.
  - intros [G h]; exists (G ttt).
    transitivity (G ◯ Erase (C ∏ D)); [exact h|].
    exists (fun _ => eq_refl); intros; exact (@fmap_id _ _ G ttt).
  - intros [b h]; exists (Δ[_1](b)); exact h.
Qed.

Lemma dummy_both_separate : DummyBoth → DummyFirst * DummySecond.
Proof.
  intros [b e]; split.
  - exists (Δ[D](b)); exact e.
  - exists (Δ[C](b)); exact e.
Qed.

(** A point of either factor suffices to read off a constant value.
    The functor from the product of two empty categories into the empty
    category shows why a point is needed. *)
Lemma dummy_separate_both (point : (obj[C] + obj[D])%type) :
  DummyFirst → DummySecond → DummyBoth.
Proof.
  intros [G e] [H h]; destruct point as [c|d].
  - exists (H c).
    pose (P := Partial_r (@Id (C ∏ D)) c ◯ @Snd C D).
    transitivity (G ◯ @Snd C D).
    + exact e.
    + transitivity (F ◯ P).
      * symmetry. exact (Compose_respects_stricteq _ _ e P P (reflexivity P)).
      * transitivity ((H ◯ @Fst C D) ◯ P).
        -- exact (Compose_respects_stricteq _ _ h P P (reflexivity P)).
        -- exists (fun _ => eq_refl); intros; exact (@fmap_id _ _ H c).
  - exists (G d).
    pose (P := Partial_l (@Id (C ∏ D)) d ◯ @Fst C D).
    transitivity (H ◯ @Fst C D).
    + exact h.
    + transitivity (F ◯ P).
      * symmetry. exact (Compose_respects_stricteq _ _ h P P (reflexivity P)).
      * transitivity ((G ◯ @Snd C D) ◯ P).
        -- exact (Compose_respects_stricteq _ _ e P P (reflexivity P)).
        -- exists (fun _ => eq_refl); intros; exact (@fmap_id _ _ G d).
Qed.
End DummyVariables.

(** * Extranaturality (Mac Lane §IX.4; Riehl §1.4, Exercise ix)

    Write both mixed pairs with the contravariant argument first.
    The shared parameter [A] may itself be a product. At each [a] the
    source square is a cowedge in [C], the target square a wedge in [D]. *)
Section Combined.
Context {C A D B : Category}.
Context (S : (C^op ∏ C) ∏ A ⟶ B) (T : A ∏ (D^op ∏ D) ⟶ B).

Class Extranatural := {
  extra_component : ∀ (c : C) (a : A) (d : D), S ((c,c),a) ~> T (a,(d,d));
  extra_natural : ∀ c d a a' (f : a ~{A}~> a'),
    fmap[Partial_l T (d,d)] f ∘ extra_component c a d ≈
    extra_component c a' d ∘ fmap[Partial_r S (c,c)] f;
  extra_source : ∀ a d c c' (f : c ~{C}~> c'),
    extra_component c a d ∘ bimap[Partial_l S a] (op f) id ≈
    extra_component c' a d ∘ bimap[Partial_l S a] id f;
  extra_target : ∀ a c d d' (f : d ~{D}~> d'),
    bimap[Partial_r T a] id f ∘ extra_component c a d ≈
    bimap[Partial_r T a] (op f) id ∘ extra_component c a d'
}.

(** Mac Lane's combined transformation and Riehl's extranatural
    transformation share one record, with the slots ordered as above. *)
Definition MultiNatural := Extranatural.

#[export] Instance Extranatural_Setoid : Setoid Extranatural.
Proof.
  refine {| equiv := fun α β => ∀ c a d,
    @equiv _ (@homset B _ _) (@extra_component α c a d) (@extra_component β c a d) |}.
  constructor.
  - intros α c a d; reflexivity.
  - intros α β e c a d; symmetry; apply e.
  - intros α β γ e h c a d.
    transitivity (@extra_component β c a d); [apply e|apply h].
Defined.

Definition extra_slice (α : Extranatural) (c : C) (d : D) :
  Partial_r S (c,c) ⟹ Partial_l T (d,d) :=
  @Build_Transform' A B (Partial_r S (c,c)) (Partial_l T (d,d))
    (fun a => @extra_component α c a d) (@extra_natural α c d).
End Combined.

Arguments extra_component {_ _ _ _ _ _} _ _ _ _.
Arguments extra_natural {_ _ _ _ _ _} _ _ _ _ _ _.
Arguments extra_source {_ _ _ _ _ _} _ _ _ _ _ _.
Arguments extra_target {_ _ _ _ _ _} _ _ _ _ _ _.
Arguments extra_slice {_ _ _ _ _ _} _ _ _.

(** ** Separating a product parameter

    The mixed squares do not involve arrows of [A ∏ A']. For each
    [c,d], the remaining square is precisely ordinary naturality between
    two partial functors, so the bifunctor lemma applies. *)
Section ProductParameter.
Context {C A A' D B : Category}.
Context {S : (C^op ∏ C) ∏ (A ∏ A') ⟶ B} {T : (A ∏ A') ∏ (D^op ∏ D) ⟶ B}.
Context (c : C) (d : D).
Local Abbreviation L := (Partial_r S (c,c)).
Local Abbreviation R := (Partial_l T (d,d)).

Theorem extra_natural_product (α : ∀ p, L p ~> R p) :
  (∀ p q (f : p ~{A ∏ A'}~> q), fmap[R] f ∘ α p ≈ α q ∘ fmap[L] f) ↔
  (@NaturalIn1 A A' B L R (fun a b => α (a,b)) *
   @NaturalIn2 A A' B L R (fun a b => α (a,b))).
Proof.
  split.
  - intro h; pose (τ := @Build_Transform' _ _ L R α h).
    exact (transform_natural_in1 τ, transform_natural_in2 τ).
  - intros [h k] [a b] [a' b'] f.
    exact (naturality (@Transform_from_partial _ _ _ L R
      (fun x y => α (x,y)) h k) (a,b) (a',b') f).
Qed.
End ProductParameter.

(** ** Ordinary transformations: both mixed pairs are dummy.

    Use the terminal category in each absent slot, so projection onto
    the natural parameter also gives the inverse on components. Both
    specializations below use the common hom level of [Compose]. *)
Section Ordinary.
Context {A B : Category} {F G : A ⟶ B}.
Local Abbreviation L := (F ◯ @Snd (_1^op ∏ _1) A).
Local Abbreviation R := (G ◯ @Fst A (_1^op ∏ _1)).

Definition transform_extra (τ : F ⟹ G) : @Extranatural _1 A _1 B L R.
Proof.
  refine (@Build_Extranatural _1 A _1 B L R (fun _ a _ => transform τ a) _ _ _).
  - intros c d; exact (naturality τ).
  - intros; reflexivity.
  - intros; reflexivity.
Defined.

Definition extra_transform (α : @Extranatural _1 A _1 B L R) : F ⟹ G :=
  @Build_Transform' _ _ F G (fun a => extra_component α ttt a ttt)
    (extra_natural α ttt ttt).

#[export] Instance transform_extra_respects :
  Proper (equiv ==> equiv) transform_extra.
Proof. intros σ τ h c a d; apply h. Qed.

#[export] Instance extra_transform_respects :
  Proper (equiv ==> equiv) extra_transform.
Proof. intros α β h a; apply h. Qed.

Lemma transform_extra_roundtrip (τ : F ⟹ G) :
  extra_transform (transform_extra τ) ≈ τ.
Proof. intro a; reflexivity. Qed.

Lemma extra_transform_roundtrip (α : @Extranatural _1 A _1 B L R) :
  transform_extra (extra_transform α) ≈ α.
Proof. intros [] a []; reflexivity. Qed.
End Ordinary.

(** * Dinaturality as extranaturality

    The two private variables of an extranatural transformation vary
    independently. A dinatural transformation instead uses the same
    variable on both sides. Put both occurrences in a single mixed pair:

      K(x,y) = Hom(S(y,x), T(x,y)).

    A point of K(x,x) is a component, and the wedge condition in K(x,y)
    is exactly the hexagon. The parameter and source pair are dummy. *)
Section DinaturalCase.
Context {C B : Category} (S T : C^op ∏ C ⟶ B).

Definition dinatural_hom : C^op ∏ C ⟶ Sets :=
  Hom B ◯ (((S^op ◯ @Swap (C^op) C) ∏⟶ T) ◯ Diagonal_Product (C^op ∏ C)).

Local Abbreviation L := (Δ[(_1^op ∏ _1) ∏ _1](@terminal_obj Sets Sets_Terminal)).
Local Abbreviation R := (dinatural_hom ◯ @Snd _1 (C^op ∏ C)).

Definition dinatural_extra (α : @Dinatural C B S T) :
  @Extranatural _1 _1 C Sets L R.
Proof.
  unshelve refine (@Build_Extranatural _1 _1 C Sets L R
    (fun _ _ x => {| morphism := fun _ => ditransform[α] (x:=x) |}) _ _ _).
  - intros u v e; reflexivity.
  - intros c d a b f u; simpl; now rewrite !fmap_id, id_left, id_right.
  - intros; reflexivity.
  - intros a c x y f u; symmetry; exact (@dinaturality _ _ _ _ α x y f).
Defined.

Definition extra_dinatural (γ : @Extranatural _1 _1 C Sets L R) :
  @Dinatural C B S T.
Proof.
  refine (@Build_Dinatural C B S T (fun x => extra_component γ ttt ttt x ttt) _).
  intros x y f; symmetry; exact (extra_target γ ttt ttt x y f ttt).
Defined.

#[export] Instance dinatural_extra_respects :
  Proper (equiv ==> equiv) dinatural_extra.
Proof. intros α β h c a d u; apply h. Qed.

#[export] Instance extra_dinatural_respects :
  Proper (equiv ==> equiv) extra_dinatural.
Proof. intros α β h d; exact (h ttt ttt d ttt). Qed.

Lemma dinatural_extra_roundtrip (α : @Dinatural C B S T) :
  extra_dinatural (dinatural_extra α) ≈ α.
Proof. intro x; reflexivity. Qed.

Lemma extra_dinatural_roundtrip (γ : @Extranatural _1 _1 C Sets L R) :
  dinatural_extra (extra_dinatural γ) ≈ γ.
Proof. intros [] [] x []; reflexivity. Qed.
End DinaturalCase.
