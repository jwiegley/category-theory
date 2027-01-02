Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Functor.Bifunctor.
Require Import Category.Structure.Monoidal.
Require Import Category.Functor.Structure.Monoidal.
Require Import Category.Construction.Enriched.
Require Import Category.Construction.Enriched.Cat.
Require Import Category.Functor.Structure.Monoidal.Id.
Require Import Category.Functor.Structure.Monoidal.Compose.
Require Import Category.Functor.Structure.Monoidal.MonoidTransport.
Require Import Category.Instance.Fun.
Require Import Category.Structure.Monoidal.Preorder.Weak.
Require Import Category.Functor.Structure.Monoidal.Preorder.
Require Import Category.Instance.Proset.
From Stdlib Require Import Classes.RelationClasses Relations.Relation_Definitions.

Generalizable All Variables.

(** * Change of base of enrichment *)

(* nLab: https://ncatlab.org/nlab/show/change+of+enriching+category
   Seven Sketches, Construction 2.64 (section 2.4.1, printed pp. 64-65)
   Mathlib: CategoryTheory/Enriched/Basic.lean, [TransportEnrichment]

   A lax monoidal functor F : V ⟶ W turns a V-category into a W-category with
   the same objects, by applying F to every hom-object
   ([Enriched_BaseChange]).  The identity at x is fmap[F] eid ∘ lax_pure and
   the composition is fmap[F] ecompose ∘ lax_ap.  The unit laws use the unit
   laws of F, and associativity uses its associativity law; no comparison map
   is inverted, so F need not be strong.

   The construction makes the base of enrichment a variable.  It is a functor
   [BaseChange] from [VCat V] to [VCat W].  Along the identity functor it is
   naturally isomorphic to the identity ([BaseChange_id]), and along a
   composite to the composite of the two base changes ([BaseChange_compose]).
   Both isomorphisms are the identity on objects and on hom-objects.  They are
   not stated as equalities: the structure maps of the two sides agree up to
   ≈ only.

   Over monoidal preorders the functor is a monoidal monotone, and
   [monotone_base_change] is the construction of the book.  Its two conditions
   are read off the general one; the composition of [Enriched] takes its
   factors in the opposite order to the book, so
   [monotone_base_change_comp] also uses the symmetry of the target.  The monotones of Instance/Cost/Bool.v
   from Cost to Bool, [cost_to_bool_zero_strict] and
   [cost_to_bool_finite_strict], are applied in Test/ProbeBaseChange792.v.
   That they induce different preorders is proved in
   Instance/Cost/BaseChange.v (#793). *)

Section Transport.
Context {V W : Category} `{MV : @Monoidal V} `{MW : @Monoidal W}.
Context {F : V ⟶ W} (L : LaxMonoidalFunctor F).

(* Maps in the image of F slide through the product comparison. *)
Lemma lax_ap_slide {a b c d e : V} {x y : W} (h : (b ⨂ d)%object ~> e)
  (f : a ~> b) (g : c ~> d) (u : x ~> F a) (v : y ~> F c) :
  (fmap[F] h ∘ lax_ap) ∘ bimap (fmap[F] f ∘ u) (fmap[F] g ∘ v)
    ≈ fmap[F] (h ∘ bimap f g) ∘ lax_ap ∘ bimap u v.
Proof.
  rewrite bimap_comp, fmap_comp, <- !comp_assoc.
  apply compose_respects; [ reflexivity | ].
  rewrite !comp_assoc.
  apply compose_respects; [ apply (lax_ap_natural F L) | reflexivity ].
Qed.

Lemma lax_ap_slide_left {a b c e : V} {x : W} (h : (b ⨂ c)%object ~> e)
  (f : a ~> b) (u : x ~> F a) :
  (fmap[F] h ∘ lax_ap) ∘ bimap (fmap[F] f ∘ u) (id[F c])
    ≈ fmap[F] (h ∘ bimap f id) ∘ lax_ap ∘ bimap u id.
Proof.
  rewrite <- lax_ap_slide.
  apply compose_respects; [ reflexivity | ].
  apply bimap_respects; [ reflexivity | ].
  now rewrite fmap_id, id_left.
Qed.

Lemma lax_ap_slide_right {b c d e : V} {y : W} (h : (b ⨂ d)%object ~> e)
  (g : c ~> d) (v : y ~> F c) :
  (fmap[F] h ∘ lax_ap) ∘ bimap (id[F b]) (fmap[F] g ∘ v)
    ≈ fmap[F] (h ∘ bimap id g) ∘ lax_ap ∘ bimap id v.
Proof.
  rewrite <- lax_ap_slide.
  apply compose_respects; [ reflexivity | ].
  apply bimap_respects; [ | reflexivity ].
  now rewrite fmap_id, id_left.
Qed.

Definition Enriched_BaseChange (C : Enriched V) : Enriched W.
Proof using L.
  unshelve refine (@Build_Enriched W MW (@eobj V MV C)
    (fun x y => F (@ehom V MV C x y))
    (fun x => fmap[F] eid ∘ lax_pure)
    (fun x y z => fmap[F] ecompose ∘ lax_ap) _ _ _).
  - intros x y.
    etransitivity; [ apply lax_ap_slide_left | ].
    rewrite eid_left; symmetry; apply lax_monoidal_unit_left.
  - intros x y.
    etransitivity; [ apply lax_ap_slide_right | ].
    rewrite eid_right; symmetry; apply lax_monoidal_unit_right.
  - intros x y z w.
    etransitivity; [ apply lax_ap_slide_left | ].
    etransitivity;
      [ | apply compose_respects; [ symmetry; apply lax_ap_slide_right
                                  | reflexivity ] ].
    rewrite ecompose_assoc, fmap_comp, <- !comp_assoc.
    apply compose_respects; [ reflexivity | ].
    rewrite !comp_assoc; apply lax_monoidal_assoc.
Defined.

Definition EnrichedFunctor_BaseChange {C D : Enriched V}
  (G : EnrichedFunctor V C D) :
  EnrichedFunctor W (Enriched_BaseChange C) (Enriched_BaseChange D).
Proof using L.
  unshelve refine (@Build_EnrichedFunctor W MW
    (Enriched_BaseChange C) (Enriched_BaseChange D)
    (@efobj _ _ _ _ G) (fun x y => fmap[F] (@efmap _ _ _ _ G x y)) _ _).
  - intro x; simpl.
    now rewrite comp_assoc, <- fmap_comp, efmap_id.
  - intros x y z; simpl.
    rewrite <- comp_assoc, (lax_ap_natural F L), !comp_assoc, <- !fmap_comp.
    now rewrite efmap_comp.
Defined.

Lemma efmap_transport_BaseChange {D : Enriched V} {a : V} {x y x' y' : D}
  (p : x = x') (q : y = y') (f : a ~> @ehom V MV D x y) :
  @efmap_transport W MW (Enriched_BaseChange D) (F a) x y x' y' p q (fmap[F] f)
    ≈ fmap[F] (efmap_transport p q f).
Proof. destruct p, q; reflexivity. Qed.

Definition BaseChange : VCat V ⟶ VCat W.
Proof using L.
  unshelve refine (@Build_Functor (VCat V) (VCat W) Enriched_BaseChange
    (fun C D G => EnrichedFunctor_BaseChange G) _ _ _).
  - intros C D G G' [p Hp]; exists p; intros x y.
    etransitivity; [ apply efmap_transport_BaseChange | ].
    apply fmap_respects, Hp.
  - intro C; exists (fun _ => eq_refl); intros x y; apply fmap_id.
  - intros C D E G G'; exists (fun _ => eq_refl); intros x y; apply fmap_comp.
Defined.
End Transport.

(** ** Identity and composite base changes *)

Section Identity.
Context {V : Category} `{MV : @Monoidal V}.

Definition BaseChange_id_to (C : Enriched V) :
  EnrichedFunctor V (Enriched_BaseChange Id_LaxMonoidalFunctor C) C.
Proof.
  unshelve refine (@Build_EnrichedFunctor V MV
    (Enriched_BaseChange Id_LaxMonoidalFunctor C) C
    (fun x => x) (fun x y => id) _ _).
  - intro x; simpl; cat.
  - intros x y z; simpl; rewrite bimap_id_id; cat.
Defined.

Definition BaseChange_id_from (C : Enriched V) :
  EnrichedFunctor V C (Enriched_BaseChange Id_LaxMonoidalFunctor C).
Proof.
  unshelve refine (@Build_EnrichedFunctor V MV
    C (Enriched_BaseChange Id_LaxMonoidalFunctor C)
    (fun x => x) (fun x y => id) _ _).
  - intro x; simpl; cat.
  - intros x y z; simpl; rewrite bimap_id_id; cat.
Defined.

Definition BaseChange_id :
  BaseChange Id_LaxMonoidalFunctor ≅[Fun] Id[VCat V].
Proof.
  unshelve refine (@Build_Isomorphism Fun _ _
    (@Build_Transform' (VCat V) (VCat V)
       (BaseChange Id_LaxMonoidalFunctor) Id[VCat V] BaseChange_id_to _)
    (@Build_Transform' (VCat V) (VCat V)
       Id[VCat V] (BaseChange Id_LaxMonoidalFunctor) BaseChange_id_from _) _ _).
  - intros C D G; exists (fun _ => eq_refl); intros x y; simpl; cat.
  - intros C D G; exists (fun _ => eq_refl); intros x y; simpl; cat.
  - intro C; exists (fun _ => eq_refl); intros x y; simpl; cat.
  - intro C; exists (fun _ => eq_refl); intros x y; simpl; cat.
Defined.
End Identity.

Section Composite.
Context {U V W : Category}
        `{MU : @Monoidal U} `{MV : @Monoidal V} `{MW : @Monoidal W}.
Context {G : U ⟶ V} {F : V ⟶ W}.
Context (M : LaxMonoidalFunctor F) (N : LaxMonoidalFunctor G).

Definition BaseChange_compose_to (C : Enriched U) :
  EnrichedFunctor W (Enriched_BaseChange (Compose_LaxMonoidalFunctor M N) C)
    (Enriched_BaseChange M (Enriched_BaseChange N C)).
Proof using M N.
  unshelve refine (@Build_EnrichedFunctor W MW
    (Enriched_BaseChange (Compose_LaxMonoidalFunctor M N) C)
    (Enriched_BaseChange M (Enriched_BaseChange N C))
    (fun x => x) (fun x y => id) _ _).
  - intro x; simpl; rewrite id_left, fmap_comp, comp_assoc; reflexivity.
  - intros x y z; simpl.
    rewrite bimap_id_id, id_left, id_right, fmap_comp.
    exact (comp_assoc_sym _ _ _).
Defined.

Definition BaseChange_compose_from (C : Enriched U) :
  EnrichedFunctor W (Enriched_BaseChange M (Enriched_BaseChange N C))
    (Enriched_BaseChange (Compose_LaxMonoidalFunctor M N) C).
Proof using M N.
  unshelve refine (@Build_EnrichedFunctor W MW
    (Enriched_BaseChange M (Enriched_BaseChange N C))
    (Enriched_BaseChange (Compose_LaxMonoidalFunctor M N) C)
    (fun x => x) (fun x y => id) _ _).
  - intro x; simpl; rewrite id_left, fmap_comp, comp_assoc; reflexivity.
  - intros x y z; simpl.
    rewrite bimap_id_id, id_left, id_right, fmap_comp.
    exact (comp_assoc _ _ _).
Defined.

Definition BaseChange_compose :
  BaseChange (Compose_LaxMonoidalFunctor M N)
    ≅[Fun] BaseChange M ◯ BaseChange N.
Proof using M N.
  unshelve refine (@Build_Isomorphism Fun _ _
    (@Build_Transform' (VCat U) (VCat W)
       (BaseChange (Compose_LaxMonoidalFunctor M N))
       (BaseChange M ◯ BaseChange N) BaseChange_compose_to _)
    (@Build_Transform' (VCat U) (VCat W)
       (BaseChange M ◯ BaseChange N)
       (BaseChange (Compose_LaxMonoidalFunctor M N)) BaseChange_compose_from _) _ _).
  - intros C D J; exists (fun _ => eq_refl); intros x y; simpl; cat.
  - intros C D J; exists (fun _ => eq_refl); intros x y; simpl; cat.
  - intro C; exists (fun _ => eq_refl); intros x y; simpl; cat.
  - intro C; exists (fun _ => eq_refl); intros x y; simpl; cat.
Defined.
End Composite.

(** ** Seven Sketches, Construction 2.64 *)

Section Preorder.
Context {A B : Type} {RA : relation A} {RB : relation B}
        {P : PreOrder RA} {Q : PreOrder RB}
        {WP : WeakSymmetricMonoidalPreorder P}
        {WQ : WeakSymmetricMonoidalPreorder Q}.

Local Abbreviation MP := (weak_preorder_monoidal WP).
Local Abbreviation MQ := (weak_preorder_monoidal WQ).

Definition monotone_base_change (f : MonoidalMonotone WP WQ)
  (X : @Enriched (Proset P) MP) : @Enriched (Proset Q) MQ :=
  @Enriched_BaseChange _ _ MP MQ _ (projT2 (lax_of_monotone WP WQ f)) X.

Context (f : MonoidalMonotone WP WQ) (X : @Enriched (Proset P) MP).

Example monotone_base_change_obj :
  @eobj _ MQ (monotone_base_change f X) = @eobj _ MP X := eq_refl.

Example monotone_base_change_hom (x y : @eobj _ MP X) :
  @ehom _ MQ (monotone_base_change f X) x y = f (@ehom _ MP X x y) := eq_refl.

(* The two conditions of the book, read off the general construction. *)
Corollary monotone_base_change_unit (x : @eobj _ MP X) :
  RB (weak_unit WQ) (f (@ehom _ MP X x x)).
Proof. exact (@eid _ MQ (monotone_base_change f X) x). Qed.

Corollary monotone_base_change_comp (x y z : @eobj _ MP X) :
  RB (weak_tensor WQ (f (@ehom _ MP X x y)) (f (@ehom _ MP X y z)))
     (f (@ehom _ MP X x z)).
Proof.
  transitivity (weak_tensor WQ (f (@ehom _ MP X y z)) (f (@ehom _ MP X x y))).
  - exact (proj1 (weak_comm WQ _ _)).
  - exact (@ecompose _ MQ (monotone_base_change f X) x y z).
Qed.
End Preorder.
