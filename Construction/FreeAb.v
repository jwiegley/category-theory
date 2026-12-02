Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Propositional.
Require Import Category.Instance.CMon.
Require Import Category.Instance.Ab.
Require Import Category.Instance.Ab.Free.
Require Import Category.Structure.Preadditive.
Require Import Category.Structure.AbCategory.
Require Import Category.Adjunction.Additive.
Require Import Category.Instance.Ab.Monoidal.
Require Import Category.Construction.Enriched.
Require Import Category.Construction.Enriched.Ab.

(** * The free Ab-category on a category (Mac Lane VIII.2, Exercise 5)

    Objects are unchanged. On each hom-setoid take the free abelian group
    of [Instance.Ab.Free]. Extend ordinary composition first in the inner
    arrow and then in the outer arrow, into the group of homomorphisms.
    This makes composition a homomorphism in each argument. *)

Lemma free_ab_hom_ext {X : Sets} {A : AbObject}
  (f g : FreeAbObject X ~{Ab}~> A)
  (H : ∀ x : carrier X, cmon_map f (fa_gen x) ≈ cmon_map g (fa_gen x)) :
  f ≈ g.
Proof.
  pose (k := fmap[Ab_Forget] g ∘ free_ab_insert X).
  intro t; transitivity (fa_eval k t).
  - exact (free_ab_extend_unique A k f H t).
  - symmetry; apply (free_ab_extend_unique A k g); intro x; reflexivity.
Qed.

Section Linearization.
Universes o h p.
Context (C : Category@{o h p}).

(** The free group takes an object of [Sets], whose carrier and relation
    live at one level. Repack the original arrows at their relation's
    level; neither the arrows nor their equivalence changes. *)
Definition free_ab_arrows (x y : C) : SetoidObject@{p p}.
Proof.
  unshelve refine {| carrier := x ~{C}~> y;
    is_setoid := {| equiv := fun f g => @equiv _ (@homset C x y) f g;
                    setoid_equiv := _ |} |}.
  constructor.
  - intro f; exact (@Equivalence_Reflexive _ _ (@setoid_equiv _ (@homset C x y)) f).
  - intros f g H; exact (@Equivalence_Symmetric _ _ (@setoid_equiv _ (@homset C x y)) f g H).
  - intros f g k H K; exact (@Equivalence_Transitive _ _ (@setoid_equiv _ (@homset C x y)) f g k H K).
Defined.

Definition free_ab_hom (x y : C) : AbObject :=
  FreeAbObject (free_ab_arrows x y).

Local Abbreviation T x y := (FATerm (free_ab_arrows x y)).
Local Abbreviation G x y := (free_ab_hom x y).

Definition free_ab_post_generator (x : C) {y z : C} (g : y ~> z) :
  free_ab_arrows x y ~{Sets}~> Ab_Forget (G x z).
Proof.
  refine (@Build_SetoidMorphism _ _ _ _ (fun f => fa_gen (X:=free_ab_arrows x z) (g ∘ f)) _).
  intros f f' Hf; apply fae_gen; apply compose_respects; [reflexivity | exact Hf].
Defined.

Definition free_ab_generator_action (x y z : C) :
  free_ab_arrows y z ~{Sets}~> Ab_Forget (hom_ab Ab_AbEnriched (G x y) (G x z)).
Proof.
  refine (@Build_SetoidMorphism _ _ _ _
    (fun g => free_ab_extend (free_ab_post_generator x g)) _).
  intros g g' Hg; apply free_ab_hom_ext; intro f.
  apply fae_gen; apply compose_respects; [exact Hg | reflexivity].
Defined.

Definition free_ab_bilinear (x y z : C) :
  G y z ~{Ab}~> hom_ab Ab_AbEnriched (G x y) (G x z) :=
  free_ab_extend (free_ab_generator_action x y z).

Definition free_ab_left (x : C) {y z : C} (s : T y z) :
  G x y ~{Ab}~> G x z := cmon_map (free_ab_bilinear x y z) s.

Definition free_ab_comp {x y z : C} (s : T y z) (t : T x y) : T x z :=
  cmon_map (free_ab_left x s) t.

Definition free_ab_right (z : C) {x y : C} (t : T x y) :
  G y z ~{Ab}~> G x z.
Proof.
  exact (@Build_CMonHom (G y z) (G x z)
    (@Build_SetoidMorphism _ _ _ _ (fun s => free_ab_comp s t)
      (fun s s' Hs => proper_morphism (cmon_map (free_ab_bilinear x y z)) s s' Hs t))
    (cmon_map_zero (free_ab_bilinear x y z) t)
    (fun s s' => cmon_map_plus (free_ab_bilinear x y z) s s' t)).
Defined.

Lemma free_ab_comp_respects {x y z : C}
  (s s' : T y z) (Hs : fa_eq s s') (t t' : T x y) (Ht : fa_eq t t') :
  fa_eq (free_ab_comp s t) (free_ab_comp s' t').
Proof.
  refine (fae_trans _ (proper_morphism (cmon_map (free_ab_left x s')) t t' Ht)).
  exact (proper_morphism (cmon_map (free_ab_right z t)) s s' Hs).
Qed.

Lemma free_ab_comp_id_left {x y : C} (t : T x y) :
  fa_eq (free_ab_comp (fa_gen (X:=free_ab_arrows y y) id) t) t.
Proof.
  refine (free_ab_hom_ext (free_ab_left x (fa_gen (X:=free_ab_arrows y y) id))
                          (@id Ab (G x y)) _ t).
  intro f; apply fae_gen; apply id_left.
Qed.

Lemma free_ab_comp_id_right {x y : C} (s : T x y) :
  fa_eq (free_ab_comp s (fa_gen (X:=free_ab_arrows x x) id)) s.
Proof.
  refine (free_ab_hom_ext (free_ab_right y (fa_gen (X:=free_ab_arrows x x) id))
                          (@id Ab (G x y)) _ s).
  intro f; apply fae_gen; apply id_right.
Qed.

Lemma free_ab_comp_assoc {a b c d : C} (s : T c d) (t : T b c) (u : T a b) :
  fa_eq (free_ab_comp s (free_ab_comp t u)) (free_ab_comp (free_ab_comp s t) u).
Proof.
  refine (free_ab_hom_ext (free_ab_left a s ∘[Ab] free_ab_left a t)
                          (free_ab_left a (free_ab_comp s t)) _ u).
  intro k.
  refine (free_ab_hom_ext (free_ab_left a s ∘[Ab] free_ab_right c (fa_gen (X:=free_ab_arrows a b) k))
                          (free_ab_right d (fa_gen (X:=free_ab_arrows a b) k) ∘[Ab] free_ab_left b s) _ t).
  intro g.
  refine (free_ab_hom_ext (free_ab_right d (fa_gen (X:=free_ab_arrows a c) (g ∘ k)))
    (free_ab_right d (fa_gen (X:=free_ab_arrows a b) k) ∘[Ab]
     free_ab_right d (fa_gen (X:=free_ab_arrows b c) g)) _ s).
  intro f; apply fae_gen; apply comp_assoc.
Qed.

Definition FreeAbCategory : Category.
Proof using C.
  refine {| obj := obj[C]; hom := fun x y => T x y;
            homset := fun x y => fa_Setoid (free_ab_arrows x y);
            id := fun x => fa_gen (X:=free_ab_arrows x x) id;
            compose := @free_ab_comp;
            compose_respects := @free_ab_comp_respects;
            id_left := @free_ab_comp_id_left; id_right := @free_ab_comp_id_right;
            comp_assoc := @free_ab_comp_assoc |}.
  intros a b c d f g h; exact (fae_sym (free_ab_comp_assoc f g h)).
Defined.

Definition FreeAb_Preadditive : Preadditive FreeAbCategory.
Proof.
  refine (@Build_Preadditive FreeAbCategory
    (fun x y => @fa_plus (free_ab_arrows x y)) (fun x y => @fa_zero (free_ab_arrows x y))
    _ _ _ _ _ _ _ _).
  - intros x y s s' Hs t t' Ht; exact (fae_plus Hs Ht).
  - intros; apply fae_assoc.
  - intros; apply fae_comm.
  - intros; apply fae_zero_l.
  - intros x y z s t u; exact (cmon_map_plus (free_ab_left x s) t u).
  - intros x y z s t u; exact (cmon_map_plus (free_ab_right z u) s t).
  - intros x y z t; exact (cmon_map_zero (free_ab_right z t)).
  - intros x y z s; exact (cmon_map_zero (free_ab_left x s)).
Defined.

Definition FreeAb_AbEnriched : AbEnriched FreeAbCategory.
Proof.
  refine (@Build_AbEnriched FreeAbCategory FreeAb_Preadditive
             (fun x y => @fa_neg (free_ab_arrows x y)) _ _).
  - intros x y s t H; exact (fae_neg H).
  - intros x y s; exact (fae_trans (fae_comm s (fa_neg s)) (fae_neg_l s)).
Defined.

Definition FreeAb_LocallyPropositional : LocallyPropositional FreeAbCategory.
Proof. constructor; intros x y; exact (cmon_prop (G x y)). Defined.

Definition FreeAb_inclusion : C ⟶ FreeAbCategory.
Proof.
  refine (@Build_Functor C FreeAbCategory (fun x : C => x)
    (fun (x y : C) (f : x ~{C}~> y) => fa_gen (X:=free_ab_arrows x y) f) _ _ _).
  - intros x y f g H; exact (@fae_gen (free_ab_arrows x y) f g H).
  - intro x; apply fa_refl.
  - intros x y z f g; apply fa_refl.
Defined.

End Linearization.

Definition FreeAb_bundle (C : Category) : AbCatObj :=
  (FreeAbCategory C; FreeAb_AbEnriched C).

Definition FreeAb_enriched (C : Category) : @Enriched Ab Ab_Monoidal :=
  @Enriched_of_AbEnriched (FreeAbCategory C) (FreeAb_AbEnriched C)
    (FreeAb_LocallyPropositional C).

(** * Universal additive extension

    A target with actual hom-objects in [Ab] comes with a propositional
    presentation of each hom equivalence. In the unbundled interface this
    is [LocallyPropositional D]: the free group's [fa_eq] is in [Prop],
    whereas an arbitrary [AbEnriched D] may have proof-relevant hom
    equivalences. No local propositionality is required of the source.
    [FreeAb_universal_enriched] takes the tensor-enriched target directly. *)

Section Extension.
Universes co ch p dob.
Context {C : Category@{co ch p}} {D : Category@{dob p p}}
  (AD : AbEnriched D) (LP : LocallyPropositional D).
Context (F : C ⟶ D).

Local Abbreviation H u v := (@ehom_ab D AD LP u v).
Local Abbreviation G x y := (free_ab_hom C x y).

Definition free_ab_image_generators (x y : C) :
  free_ab_arrows C x y ~{Sets}~> Ab_Forget (H (F x) (F y)) :=
  @Build_SetoidMorphism _ (is_setoid (free_ab_arrows C x y)) _ (@homset D (F x) (F y))
    (fun f => fmap[F] f) (fun f g Hfg => @fmap_respects C D F x y f g Hfg).

Definition FreeAb_extend_hom (x y : C) : G x y ~{Ab}~> H (F x) (F y) :=
  free_ab_extend (free_ab_image_generators x y).

Lemma free_ab_image_comp {x y z : C}
  (s : FATerm (free_ab_arrows C y z)) (t : FATerm (free_ab_arrows C x y)) :
  cmon_map (FreeAb_extend_hom x z) (free_ab_comp C s t)
    ≈ cmon_map (FreeAb_extend_hom y z) s ∘[D] cmon_map (FreeAb_extend_hom x y) t.
Proof.
  refine (free_ab_hom_ext (FreeAb_extend_hom x z ∘[Ab] free_ab_left C x s)
    (@postcomp_hom D AD LP (F x) (F y) (F z) (cmon_map (FreeAb_extend_hom y z) s)
       ∘[Ab] FreeAb_extend_hom x y) _ t).
  intro f.
  refine (free_ab_hom_ext (FreeAb_extend_hom x z ∘[Ab]
    free_ab_right C z (fa_gen (X:=free_ab_arrows C x y) f))
    (@precomp_hom D AD LP (F x) (F y) (F z) (fmap[F] f) ∘[Ab] FreeAb_extend_hom y z) _ s).
  intro g; exact (@fmap_comp C D F x y z g f).
Qed.

Definition FreeAb_extend : FreeAbCategory C ⟶ D.
Proof using AD C D F LP.
  exact (@Build_Functor (FreeAbCategory C) D (fun x : C => F x)
    (fun x y => cmon_map (FreeAb_extend_hom x y))
    (fun x y => proper_morphism (cmon_map (FreeAb_extend_hom x y)))
    (fun x => @fmap_id C D F x) (@free_ab_image_comp)).
Defined.

Definition FreeAb_extend_additive :
  @AdditiveFunctor (FreeAbCategory C) D (FreeAb_AbEnriched C) AD FreeAb_extend.
Proof. constructor; intros x y; exact (cmon_map_plus (FreeAb_extend_hom x y)). Defined.

(** The usual functor equivalence describes this same natural isomorphism
    on restrictions, but its setoid puts all homs at one level. State its
    generator squares directly so a source can have smaller arrows. *)
Definition FreeAb_generator_agreement (B : FreeAbCategory C ⟶ D) :=
  { i : ∀ x : C, F x ≅ B x
  & ∀ (x y : C) (f : x ~> y),
      fmap[F] f ≈ from (i y) ∘[D] fmap[B] (fmap[FreeAb_inclusion C] f) ∘[D] to (i x) }.

Lemma FreeAb_extend_generators : FreeAb_generator_agreement FreeAb_extend.
Proof.
  exists (fun x => iso_id).
  intros x y f; change (fmap[F] f ≈ id ∘[D] fmap[F] f ∘[D] id).
  now rewrite id_left, id_right.
Qed.


Section Competitor.
Context (B : FreeAbCategory C ⟶ D).
Context (AB : @AdditiveFunctor (FreeAbCategory C) D (FreeAb_AbEnriched C) AD B).

Definition free_ab_competitor_hom (x y : C) : G x y ~{Ab}~> H (B x) (B y) :=
  @Build_CMonHom (G x y) (H (B x) (B y))
    (@Build_SetoidMorphism _ _ _ _ (@fmap _ D B x y) (@fmap_respects _ D B x y))
    (@fmap_pzero _ D (FreeAb_AbEnriched C) AD B AB x y)
    (@fmap_padd _ D (FreeAb_AbEnriched C) AD B AB x y).

(** Generator agreement may use nonidentity comparison isomorphisms:
    the same components conjugate both homomorphisms on every formal sum. *)
Lemma FreeAb_extend_unique_on_generators (p : FreeAb_generator_agreement B) :
  FreeAb_extend ≈ B.
Proof using AB AD B C D F LP.
  destruct p as [i Hi]; exists i; intros x y t.
  refine (free_ab_hom_ext (FreeAb_extend_hom x y)
    (@precomp_hom D AD LP (F x) (B x) (F y) (to (i x)) ∘[Ab]
     @postcomp_hom D AD LP (B x) (B y) (F y) (from (i y)) ∘[Ab]
     free_ab_competitor_hom x y) _ t).
  intro f; exact (Hi x y f).
Qed.


End Competitor.

(** No common object universe for [C] and [D] is needed here. Uniqueness
    compares the underlying extension functors by the library's [≈]. *)
Theorem FreeAb_universal_on_generators :
  ∃! B : FreeAbCategory C ⟶ D,
    (@AdditiveFunctor _ D (FreeAb_AbEnriched C) AD B * FreeAb_generator_agreement B)%type.
Proof using AD C D F LP.
  unshelve eexists.
  - exact FreeAb_extend.
  - split; [exact FreeAb_extend_additive | exact FreeAb_extend_generators].
  - intros B [AB p]; exact (FreeAb_extend_unique_on_generators B AB p).
Qed.

End Extension.

(** The functor setoid expresses generator agreement as [F ≈ B ◯ J]
    when the source and target have a common diagonal hom universe.
    Bundling the functors in [AbCat] also identifies object universes. *)
Section BundledExtension.
Context {C D : Category} (AD : AbEnriched D) (LP : LocallyPropositional D).
Context (F : C ⟶ D).

Lemma FreeAb_extend_restrict : F ≈ FreeAb_extend AD LP F ◯ FreeAb_inclusion C.
Proof. exact (FreeAb_extend_generators AD LP F). Qed.

Lemma FreeAb_extend_unique (B : FreeAbCategory C ⟶ D)
  (AB : @AdditiveFunctor _ D (FreeAb_AbEnriched C) AD B)
  (p : F ≈ B ◯ FreeAb_inclusion C) : FreeAb_extend AD LP F ≈ B.
Proof. exact (FreeAb_extend_unique_on_generators AD LP F B AB p). Qed.

Theorem FreeAb_universal :
  ∃! B : FreeAb_bundle C ~{AbCat}~> (D; AD), F ≈ (`1 B) ◯ FreeAb_inclusion C.
Proof using AD C D F LP.
  pose (U := FreeAb_universal_on_generators AD LP F).
  unshelve eexists.
  - exact (unique_obj U; fst (unique_property U)).
  - exact (snd (unique_property U)).
  - intros [B AB] p; exact (uniqueness U B (AB, p)).
Qed.

End BundledExtension.

Corollary FreeAb_universal_enriched {C : Category} (E : @Enriched Ab Ab_Monoidal)
  (F : C ⟶ Category_of_Enriched_Ab E) :
  ∃! B : FreeAb_bundle C ~{AbCat}~> (Category_of_Enriched_Ab E; AbEnriched_of_Enriched_Ab E),
    F ≈ (`1 B) ◯ FreeAb_inclusion C.
Proof.
  exact (FreeAb_universal (AbEnriched_of_Enriched_Ab E)
           (LocallyPropositional_of_Enriched_Ab E) F).
Qed.
