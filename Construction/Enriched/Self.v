Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Instance.Proset.
Require Import Category.Instance.Proset.Order.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Cartesian.Closed.
Require Import Category.Structure.Monoidal.Preorder.
Require Import Category.Structure.Monoidal.Preorder.Closed.
Require Import Category.Structure.Monoidal.Preorder.Closed.Calculus.
Require Import Category.Structure.Monoidal.Closed.Composition.
Require Import Category.Structure.Cartesian.
Require Import Category.Structure.Cartesian.Closed.
Require Import Category.Structure.Cartesian.Closed.Composition.
Require Import Category.Structure.Terminal.
Require Import Category.Construction.Enriched.
Require Import Stdlib.Classes.RelationClasses.
Require Import Stdlib.Relations.Relation_Definitions.

(** * Self-enrichment of a closed symmetric monoidal preorder

    Seven Sketches, Remark 2.89 (printed p. 71, PDF p. 83).  Hom-objects
    are the chosen residuals; the unit is the transpose of the unitor,
    and composition is Proposition 2.87(e) with the factors exchanged
    to match [Enriched]'s convention.  Both enriched unit laws and
    associativity are equalities of parallel arrows in a thin category.

    This is not the first self-enrichment in the library: #391's
    [CCC_Enriched] treats all cartesian closed categories, and
    [Enriched_Ab_itself] supplies a noncartesian example.  The comparison
    below relates the preorder construction to #391 when the chosen
    tensor, unit and hom-objects agree with the cartesian choices; it
    transports endpoints rather than equating monoidal records.  The
    separate Sets comparison relates #391's self-enrichment to the
    ordinary-category/Set-enrichment dictionary on objects, hom-objects,
    identity and composition, at the recorded strengths.

    An arbitrary [SymMonClosed] has a composition morphism from the
    UMP, but its pointwise [exp_iso] has no naturality field and its UMP
    is not wired to that isomorphism.  Lifting this construction to a
    general self-enrichment needs the appropriate naturality and
    coherence laws; thinness supplies their equations here. *)
Section Self.
  Context {A : Type} {R : relation A} {P : PreOrder R}
          (D : SymmetricMonoidalPreorder P) (H : ClosedMonoidalPreorder P D).

  Definition closed_preorder_self_enriched : @Enriched (Proset P) (smp_monoidal D).
  Proof using H.
    unshelve refine (@Build_Enriched (Proset P) (smp_monoidal D)
      A (fun x y => cmp_hom x y) _ _ _ _ _).
    - intros x. cbn. apply (proj1 (cmp_resid smp_unit x x)).
      rewrite smp_unit_left. exact (@PreOrder_Reflexive A R P x).
    - intros x y z. cbn. rewrite smp_comm. exact (residual_compose D H x y z).
    - intros. apply (proset_thin P).
    - intros. apply (proset_thin P).
    - intros. apply (proset_thin P).
  Defined.

  Lemma preorder_book_compose_agrees (u v w : A) :
    @monoidal_internal_compose_book (Proset P) (closed_preorder_SymMonClosed D H) u v w ≈
    residual_compose D H u v w.
  Proof. apply (proset_thin P). Qed.

  Lemma preorder_monoidal_compose_agrees (u v w : A) :
    @monoidal_internal_compose (Proset P) (closed_preorder_SymMonClosed D H) u v w ≈
    @ecompose (Proset P) (smp_monoidal D) closed_preorder_self_enriched u v w.
  Proof. apply (proset_thin P). Qed.
End Self.

Section CompareCartesian.
  Context {A : Type} {R : relation A} {P : PreOrder R}
          (D : SymmetricMonoidalPreorder P) (H : ClosedMonoidalPreorder P D)
          (C : @Cartesian (Proset P)) (E : @Closed (Proset P) C)
          (T : @Terminal (Proset P)).

  Hypothesis tensor_product : forall x y : A,
    @smp_tensor A R P D x y = @product_obj (Proset P) C x y.
  Hypothesis unit_terminal : @smp_unit A R P D = @terminal_obj (Proset P) T.
  Hypothesis hom_exponent : forall x y : A,
    @cmp_hom A R P D H x y = @exponent_obj (Proset P) C E x y.

  Let strict_self := @closed_preorder_self_enriched A R P D H.
  Let cartesian_self := @CCC_Enriched (Proset P) C E T.

  Lemma cartesian_compare_hom (x y : A) :
    @ehom _ _ strict_self x y = @ehom _ _ cartesian_self x y.
  Proof using hom_exponent. exact (hom_exponent x y). Qed.

  Lemma cartesian_compare_source (x y z : A) :
    @smp_tensor A R P D (@ehom _ _ strict_self y z) (@ehom _ _ strict_self x y) =
    @product_obj (Proset P) C (@ehom _ _ cartesian_self y z) (@ehom _ _ cartesian_self x y).
  Proof using tensor_product hom_exponent.
    now rewrite tensor_product, !cartesian_compare_hom.
  Qed.

  Definition transport_proset_arrow {s t s' t' : A} (src : s = s') (tgt : t = t')
      (f : s ~{Proset P}~> t) : s' ~{Proset P}~> t'.
  Proof. destruct src, tgt. exact f. Defined.

  Theorem cartesian_compare_id (x : A) :
    transport_proset_arrow unit_terminal (cartesian_compare_hom x x)
      (@eid _ _ strict_self x) ≈[Proset P]
    @eid _ _ cartesian_self x.
  Proof. apply (proset_thin P). Qed.

  Theorem cartesian_compare_compose (x y z : A) :
    transport_proset_arrow (cartesian_compare_source x y z) (cartesian_compare_hom x z)
      (@ecompose _ _ strict_self x y z) ≈[Proset P]
    @ecompose _ _ cartesian_self x y z.
  Proof.
    change (@ecompose _ _ cartesian_self x y z) with (@internal_compose (Proset P) C E x y z).
    apply (proset_thin P).
  Qed.
End CompareCartesian.

(** The two monoidal records on Sets are not definitionally the same, so
    compare their hom-objects and operations rather than their records. *)
Definition sets_hom_enriched := snd Category_is_Enriched_over_Set Sets.

Example sets_compare_objects :
  @eobj Sets _ Sets_Enriched = @eobj Sets _ sets_hom_enriched := eq_refl.
Example sets_compare_hom (a b : Sets) :
  @ehom Sets _ Sets_Enriched a b = @ehom Sets _ sets_hom_enriched a b := eq_refl.
Example sets_compare_ecompose (a b c : Sets)
    (g : b ~{Sets}~> c) (f : a ~{Sets}~> b) :
  @ecompose Sets _ Sets_Enriched a b c (g, f) ≈[Sets]
  @ecompose Sets _ sets_hom_enriched a b c (g, f).
Proof. exact (sets_internal_compose_morphism a b c g f). Qed.
Example sets_compare_id (a : Sets) (t : a) :
  @eid Sets _ Sets_Enriched a ttt t = @eid Sets _ sets_hom_enriched a ttt t.
Proof. reflexivity. Qed.
