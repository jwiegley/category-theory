Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Skeleton.
Require Import Category.Functor.Bifunctor.
Require Import Category.Structure.Monoidal.
Require Import Category.Structure.Thin.
Require Import Category.Construction.Enriched.
Require Import Category.Construction.Enriched.Compose.

(** * V-adjunctions (Seven Sketches §4.3.3, Remark 4.39, display (4.40))

    The book works over monoidal preorders, where a pointwise isomorphism
    suffices. Over a general monoidal base the two actions on hom-objects
    matter. The squares below express enriched naturality by precomposition
    and postcomposition, with no braiding or internal hom required. They are
    equations in K, not tests on elements out of the unit. We orient the
    isomorphism as in [Adjunction], from D(Fx,y) to C(x,Gy); its inverse
    reads in the direction of (4.40). *)

#[local] Arguments efobj {_ _ _ _} _ _.
#[local] Arguments efmap {_ _ _ _} _ _ _.

Class EnrichedAdjunction {K : Category} `{M : @Monoidal K}
    {C D : Enriched K} (F : EnrichedFunctor K C D) (G : EnrichedFunctor K D C) := {
  eadj (x : C) (y : D) : (efobj F x ⟿ y) ≅[K] (x ⟿ efobj G y);
  eadj_nat_l (x y : C) (z : D) :
    to (eadj x z) ∘ (ecompose ∘ (id ⨂ efmap F x y)) ≈
    ecompose ∘ (to (eadj y z) ⨂ id);
  eadj_nat_r (x : C) (y z : D) :
    to (eadj x z) ∘ ecompose ≈
    ecompose ∘ (efmap G y z ⨂ to (eadj x y))
}.

#[local] Arguments eadj {_ _ _ _ _ _} _ _ _.
#[local] Arguments eadj_nat_l {_ _ _ _ _ _} _ _ _ _.
#[local] Arguments eadj_nat_r {_ _ _ _ _ _} _ _ _ _.

Section Composition.
  Context {K : Category} `{M : @Monoidal K} {C D E : Enriched K}.
  Context {F : EnrichedFunctor K C D} {G : EnrichedFunctor K D C}.
  Context {L : EnrichedFunctor K D E} {R : EnrichedFunctor K E D}.

  Definition enriched_adjunction_compose (A : EnrichedAdjunction F G)
      (B : EnrichedAdjunction L R) :
    EnrichedAdjunction (EnrichedCompose L F) (EnrichedCompose G R).
  Proof.
    unshelve refine (@Build_EnrichedAdjunction K M C E (EnrichedCompose L F)
      (EnrichedCompose G R)
      (fun x z => iso_compose (eadj A x (efobj R z)) (eadj B (efobj F x) z)) _ _).
    - intros x y z; simpl.
      rewrite bimap_comp_id_left, <- !comp_assoc.
      rewrite (comp_assoc ecompose), (comp_assoc (to (eadj B _ _))).
      rewrite eadj_nat_l, <- comp_assoc, bimap_id_right_left.
      rewrite <- bimap_id_left_right.
      rewrite (comp_assoc ecompose), comp_assoc, eadj_nat_l.
      rewrite <- comp_assoc, <- bimap_comp_id_right.
      reflexivity.
    - intros x y z; simpl.
      rewrite <- comp_assoc, eadj_nat_r, comp_assoc, eadj_nat_r.
      rewrite <- comp_assoc, <- bimap_comp.
      reflexivity.
  Defined.
End Composition.

Section Collapse.
  Context {K : Category} `{M : @Monoidal K} {C D : Enriched K}.
  Context (F : EnrichedFunctor K C D) (G : EnrichedFunctor K D C).

  (** In a monoidal preorder the two inequalities are precisely (4.40).
      Use the Type-valued collapse, not a squash requiring a choice of maps. *)
  Theorem enriched_adjunction_thin (T : Thin K) :
    EnrichedAdjunction F G ↔
    (∀ (x : C) (y : D), ((x ⟿ efobj G y) ~{K}~> (efobj F x ⟿ y)) ∧
                         ((efobj F x ⟿ y) ~{K}~> (x ⟿ efobj G y))).
  Proof.
    split.
    - intros A x y.
      exact (fst (thin_iso_iff_homs T _ _) (iso_sym (eadj A x y))).
    - intro H.
      refine (@Build_EnrichedAdjunction K M C D F G
        (fun x y => iso_sym (snd (thin_iso_iff_homs T _ _) (H x y))) _ _);
        intros; apply T.
  Defined.

  (** Skeletality of K alone suffices here, even without thinness. *)
  Theorem enriched_adjunction_skeletal_eq (S : Skeletal K)
      (A : EnrichedAdjunction F G) (x : C) (y : D) :
    (x ⟿ efobj G y) = (efobj F x ⟿ y).
  Proof. exact (S _ _ (iso_sym (eadj A x y))). Qed.
End Collapse.

(** The separate skeletality condition on a V-category over a monoidal
    preorder: in the underlying preorder, x ≤ y means I ≤ C(x,y).
    Opposing arrows then suffice for isomorphism. This is not the notion
    of skeletality for enrichment over an arbitrary non-thin base. *)
Section Uniqueness.
  Context {K : Category} `{M : @Monoidal K}.

  Definition EnrichedPreorderSkeletal (C : Enriched K) :=
    ∀ x y : C, (I ~{K}~> (x ⟿ y)) → (I ~{K}~> (y ⟿ x)) → x = y.

  (** As for strict functor equality, compare objects by equality, and
      hom maps by ≈ after transporting their target along those equalities. *)
  Definition EnrichedFunctorStrictEq {C D : Enriched K}
      (F H : EnrichedFunctor K C D) :=
    { p : ∀ x : C, efobj F x = efobj H x &
      ∀ x y : C, Logic.transport (fun z => (x ⟿ y) ~{K}~> z)
        (f_equal2 (@ehom K M D) (p x) (p y)) (efmap F x y) ≈ efmap H x y }.

  Context {C D : Enriched K} {F : EnrichedFunctor K C D}
          {G : EnrichedFunctor K D C}.

  Theorem enriched_left_adjoint_unique (T : Thin K) (S : EnrichedPreorderSkeletal D)
      {H : EnrichedFunctor K C D} (A : EnrichedAdjunction F G)
      (B : EnrichedAdjunction H G) : EnrichedFunctorStrictEq F H.
  Proof.
    unshelve eexists.
    - intro x; apply S.
      + exact (from (eadj A x (efobj H x)) ∘ to (eadj B x (efobj H x)) ∘ eid).
      + exact (from (eadj B x (efobj F x)) ∘ to (eadj A x (efobj F x)) ∘ eid).
    - intros; apply T.
  Defined.

  Theorem enriched_right_adjoint_unique (T : Thin K) (S : EnrichedPreorderSkeletal C)
      {H : EnrichedFunctor K D C} (A : EnrichedAdjunction F G)
      (B : EnrichedAdjunction F H) : EnrichedFunctorStrictEq G H.
  Proof.
    unshelve eexists.
    - intro y; apply S.
      + exact (to (eadj B (efobj G y) y) ∘ from (eadj A (efobj G y) y) ∘ eid).
      + exact (to (eadj A (efobj H y) y) ∘ from (eadj B (efobj H y) y) ∘ eid).
    - intros; apply T.
  Defined.
End Uniqueness.

Require Import Category.Instance.Sets.
Require Import Category.Theory.Adjunction.
Require Import Category.Adjunction.Hom.

(** The ordinary category of a Sets-enrichment is already defined by
    [Category_is_Enriched_over_Set]. Its functor dictionary starts from
    ordinary categories, so first give the action for arbitrary enrichments. *)
Section Underlying.
  Context {C D : @Enriched Sets Sets_Product_Monoidal}.
  Local Abbreviation underlying := (fst Category_is_Enriched_over_Set).
  Definition underlying_Sets_functor (F : EnrichedFunctor Sets C D) :
    underlying C ⟶ underlying D.
  Proof.
    refine (@Build_Functor (underlying C) (underlying D)
      (efobj F) (fun x y => efmap F x y) _ _ _).
    - intro x. exact (@efmap_id _ _ _ _ F x ttt).
    - intros x y z f g. symmetry. exact (@efmap_comp _ _ _ _ F x y z (f, g)).
  Defined.
End Underlying.

Local Definition via_Adjunction_Hom {X : Type} {C D : Category}
    {F : C ⟶ D} {G : D ⟶ C} (bridge : X ↔ (F ⊣ G)) : X ↔ Adjunction_Hom F G :=
  (fun A => Adjunction_Universal_to_Hom (fst bridge A),
   fun A => snd bridge (@Adjunction_Hom_to_Universal _ _ F G A)).

(** Evaluate the enriched squares on pairs of arrows. [Build_Adjunction']
    recovers inverse naturality. *)
Section SetsUnderlying.
  Context {C D : @Enriched Sets Sets_Product_Monoidal}.
  Context (F : EnrichedFunctor Sets C D) (G : EnrichedFunctor Sets D C).
  Local Abbreviation UF := (underlying_Sets_functor F).
  Local Abbreviation UG := (underlying_Sets_functor G).

  Theorem enriched_adjunction_Sets_underlying :
    EnrichedAdjunction F G ↔ (UF ⊣ UG).
  Proof.
    split; intro A.
    - refine (@Build_Adjunction' _ _ UF UG (eadj A) _ _).
      + intros x y z f g. exact (eadj_nat_l A x y z (f, g)).
      + intros x y z f g. exact (eadj_nat_r A x y z (f, g)).
    - refine (@Build_EnrichedAdjunction Sets Sets_Product_Monoidal _ _ F G
                (@adj _ _ _ _ A) _ _).
      + intros x y z [f g]. exact (@to_adj_nat_l _ _ _ _ A x y z f g).
      + intros x y z [f g]. exact (@to_adj_nat_r _ _ _ _ A x y z f g).
  Defined.

  Definition enriched_adjunction_Sets_underlying_Hom :
    EnrichedAdjunction F G ↔ Adjunction_Hom UF UG :=
    via_Adjunction_Hom enriched_adjunction_Sets_underlying.
End SetsUnderlying.

(** When starting from ordinary functors, the underlying functors of
    their enrichments have the original actions but rebuilt law proofs.
    Repackage the same transposes and naturality proofs at F and G. *)
Section SetsBridge.
  Context {C D : Category} (F : C ⟶ D) (G : D ⟶ C).
  Local Abbreviation EF := (snd (Functor_is_Enriched_over_Set C D) F).
  Local Abbreviation EG := (snd (Functor_is_Enriched_over_Set D C) G).

  Theorem enriched_adjunction_Sets_is_Adjunction :
    EnrichedAdjunction EF EG ↔ (F ⊣ G).
  Proof.
    split; intro A.
    - pose (B := fst (enriched_adjunction_Sets_underlying EF EG) A).
      exact (@Build_Adjunction' _ _ F G (@adj _ _ _ _ B)
        (@to_adj_nat_l _ _ _ _ B) (@to_adj_nat_r _ _ _ _ B)).
    - apply (snd (enriched_adjunction_Sets_underlying EF EG)).
      exact (@Build_Adjunction' _ _
        (underlying_Sets_functor EF) (underlying_Sets_functor EG)
        (@adj _ _ _ _ A) (@to_adj_nat_l _ _ _ _ A) (@to_adj_nat_r _ _ _ _ A)).
  Defined.

  Definition enriched_adjunction_Sets_is_Adjunction_Hom :
    EnrichedAdjunction EF EG ↔ Adjunction_Hom F G :=
    via_Adjunction_Hom enriched_adjunction_Sets_is_Adjunction.
End SetsBridge.

Require Import Category.Instance.Two.
Require Import Category.Instance.Two.Monoidal.
Require Import Category.Construction.Enriched.Two.
Require Import Category.Instance.Proset.Galois.
Require Import Stdlib.Classes.RelationClasses.

(** Truth values are the walking arrow with meet. [TwoPreorder] allows
    Type-valued relations, whereas [GaloisConnection] expects Prop. For
    an actual enrichment the relation of [TwoPreorder_of_Enriched] is
    definitionally the following equality, so no truncation is needed. *)
Definition enriched_two_le (C : @Enriched _2 Two_Monoidal) (x y : C) : Prop :=
  (x ⟿ y) = TwoY.

Definition enriched_two_preorder (C : @Enriched _2 Two_Monoidal) :
    PreOrder (enriched_two_le C) := {|
  PreOrder_Reflexive := tpre_refl (TwoPreorder_of_Enriched C);
  PreOrder_Transitive := fun x y z f g =>
    tpre_trans (TwoPreorder_of_Enriched C) x y z g f
|}.

Lemma two_hom_iff_top (a b : TwoObj) :
  TwoHom a b ↔ (a = TwoY → b = TwoY).
Proof.
  split.
  - intros f e. subst a. exact (two_from_top f).
  - intro h. destruct a.
    + exact (two_bot b).
    + rewrite (h eq_refl). exact TwoIdY.
Defined.

Section BoolBridge.
  Context {C D : @Enriched _2 Two_Monoidal}.
  Context (F : EnrichedFunctor _2 C D) (G : EnrichedFunctor _2 D C).

  (** Pin the two maps: an unrelated Galois connection between these
      orders would say nothing about adjointness of F and G. *)
  Theorem enriched_adjunction_Bool_is_galois :
    EnrichedAdjunction F G ↔
    { H : GaloisConnection (enriched_two_le C) (enriched_two_le D) &
      (∀ x, gal_l H x = efobj F x) ∧ (∀ y, gal_r H y = efobj G y) }.
  Proof.
    split.
    - intro A.
      exists {| gal_l := efobj F; gal_r := efobj G;
        gal_mono_l := fun x y => fst (two_hom_iff_top _ _) (efmap F x y);
        gal_mono_r := fun x y => fst (two_hom_iff_top _ _) (efmap G x y);
        gal_to := fun x y => fst (two_hom_iff_top _ _) (to (eadj A x y));
        gal_from := fun x y => fst (two_hom_iff_top _ _) (from (eadj A x y)) |}.
      split; intro; reflexivity.
    - intros [H [l r]].
      apply (snd (enriched_adjunction_thin F G (@two_thin))).
      intros x y. rewrite <- l, <- r.
      split; apply (snd (two_hom_iff_top _ _)).
      + exact (gal_from H x y).
      + exact (gal_to H x y).
  Defined.
End BoolBridge.
