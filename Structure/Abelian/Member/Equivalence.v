Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Morphisms.
Require Import Category.Theory.Morphisms.Stability.
Require Import Category.Structure.Terminal.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.AbCategory.
Require Import Category.Structure.Pullback.
Require Import Category.Structure.Abelian.
Require Import Category.Structure.Abelian.Pullback.
Require Import Category.Construction.Slice.
Require Import Category.Instance.Sets.

(** * Members of an object (Mac Lane, CWM, VIII.4)

    The representatives are the objects of the slice: arrows with the
    specified codomain and arbitrary source. Their equality as members
    is neither equality of parallel arrows nor isomorphism in the slice.
    Instead the two sources have a common cover by epimorphisms on
    which the arrows agree. The setoid below presents the classes. *)

Definition Member {C : Category} (a : C) := obj[Slice C a].
Definition member {C : Category} {d a : C} (u : d ~> a) : Member a := (d; u).

Definition member_equiv {C : Category} {a : C} (x y : Member a) : Type :=
  ∃ (t : C) (u : t ~> `1 x) (v : t ~> `1 y),
    Epic u ∧ Epic v ∧ `2 x ∘ u ≈ `2 y ∘ v.

Infix "≡ₘ" := member_equiv (at level 79) : category_theory_scope.

Section Representatives.
Context {C : Category}.

Lemma member_cover {a : C} (x y : Member a) (u : `1 x ~> `1 y) :
  Epic u → `2 x ≈ `2 y ∘ u → x ≡ₘ y.
Proof.
  intros U H. exists (`1 x), id, u. split; [apply id_epic | split; [exact U |]].
  now rewrite id_right.
Qed.

Lemma member_parallel {d a : C} (u v : d ~> a) : u ≈ v → member u ≡ₘ member v.
Proof.
  intro H; apply (member_cover (member u) (member v) id); [apply id_epic |].
  simpl; now rewrite id_right.
Qed.

Definition member_map {a b : C} (f : a ~> b) (x : Member a) : Member b :=
  member (f ∘ `2 x).

#[export] Instance member_map_respects {a b : C} :
  Proper (equiv ==> member_equiv ==> member_equiv) (@member_map a b).
Proof.
  intros f g F x y [t [u [v [U [V H]]]]].
  exists t, u, v. split; [exact U | split; [exact V |]].
  simpl. now rewrite <- !comp_assoc, F, H.
Qed.

Definition member_negative {A : AbEnriched C} {a : C} (x : Member a) : Member a :=
  member (abneg (`2 x)).

#[export] Instance member_negative_respects {A : AbEnriched C} {a : C} :
  Proper (member_equiv ==> member_equiv) (@member_negative A a).
Proof.
  intros x y [t [u [v [U [V H]]]]].
  exists t, u, v. split; [exact U | split; [exact V |]].
  simpl. now rewrite !compose_abneg_right, H.
Qed.

Definition member_zero {Z : @ZeroObject C} (a : C) : Member a :=
  member (@zero_mor C Z zero_obj a).

Lemma member_zero_iff {Z : @ZeroObject C} {a : C} (x : Member a) :
  x ≡ₘ member_zero a ↔ `2 x ≈ zero_mor.
Proof.
  split.
  - intros [t [u [v [U [_ H]]]]]. apply (@epic C _ _ u U).
    change (`2 x ∘ u ≈ zero_mor ∘ v) in H. now rewrite H, !zero_mor_right.
  - intro H. apply (member_cover x (member_zero a) zero_mor).
    + apply retractions_are_epic. exists zero_mor.
      apply (@one_unique C (@zero_terminal C Z)).
    + simpl. now rewrite zero_mor_right.
Qed.

Lemma member_map_zero_iff {Z : @ZeroObject C} {a b : C} (f : a ~> b) (x : Member a) :
  member_map f x ≡ₘ member_zero b ↔ f ∘ `2 x ≈ zero_mor.
Proof. exact (member_zero_iff (member_map f x)). Qed.

Lemma member_map_zero {Z : @ZeroObject C} {a b : C} (f : a ~> b) :
  member_map f (member_zero a) ≡ₘ member_zero b.
Proof. apply (snd (member_zero_iff _)); apply zero_mor_left. Qed.

End Representatives.

Section Classes.
Context {C : Category} {A : Abelian C} {a : C}.

Lemma member_equiv_trans (x y z : Member a) : x ≡ₘ y → y ≡ₘ z → x ≡ₘ z.
Proof using A.
  intros [s [u [v [U [V E]]]]] [t [w [k [W [K F]]]]].
  pose (P := abelian_pullback v w). pose (S := pullback_is_pullback v w P).
  exists (Pull v w P), (u ∘ pullback_fst v w P), (k ∘ pullback_snd v w P).
  split; [exact (epi_compose U (abelian_pullback_epi (is_pullback_transpose S) W)) | split].
  - exact (epi_compose K (abelian_pullback_epi S V)).
  - rewrite !comp_assoc, E, <- F, <- !comp_assoc. now rewrite (pullback_commutes v w P).
Qed.

#[export] Instance member_equiv_equivalence : Equivalence (@member_equiv C a).
Proof using A.
  constructor.
  - intro x. apply (member_cover x x id); [apply id_epic | symmetry; apply id_right].
  - intros x y [t [u [v [U [V H]]]]]. exists t, v, u.
    split; [exact V | split; [exact U | now symmetry]].
  - exact member_equiv_trans.
Qed.

#[export] Instance Member_Setoid : Setoid (Member a) :=
  {| equiv := member_equiv; setoid_equiv := member_equiv_equivalence |}.
End Classes.

(** The source of a representative may be any object of [C], so the
    setoid of members need not live in the hom universe. *)
Definition Members@{o h i m sm +} {C : Category@{o h h}} (A : Abelian@{o h i} C) :
  C ⟶ Sets@{m sm}.
Proof.
  unshelve refine {|
    fobj := fun a : C => ({| carrier := Member a; is_setoid := @Member_Setoid C A a |} : Sets@{m sm});
    fmap := fun a b f => {| morphism := member_map f;
                            proper_morphism := member_map_respects f f (reflexivity f) |}
  |}.
  - intros a b f g E x. apply member_map_respects; [exact E | reflexivity].
  - intros a [d u]. apply member_parallel; apply id_left.
  - intros a b c f g x. apply member_parallel; symmetry; apply comp_assoc.
Defined.
