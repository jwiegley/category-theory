Require Import Category.Lib.
Require Import Category.Structure.Monoidal.Preorder.
Require Import Category.Structure.Monoidal.Preorder.Closed.Calculus.
Require Import Category.Structure.Quantale.
Require Import Category.Structure.Lattice.Complete.
Require Import Category.Construction.Enriched.
Require Import Category.Instance.Proset.
Require Import Category.Instance.Proset.Order.
Require Import Stdlib.Classes.RelationClasses.
Require Import Stdlib.Relations.Relation_Definitions.

(** * Hausdorff distance between subsets of a V-category

    Seven Sketches Remark 2.97 (printed p. 73).  For a quantale V, a
    V-category X and subsets U and V of its objects, [hausdorff_hom U V] is
    the meet over u in U of the join over v in V of X(u,v).  The joins are
    those of the quantale and the meets are derived from them by
    [all_meets_of_joins] (Structure/Lattice/Complete.v).

    It reverses inclusion in U and preserves it in V
    ([hausdorff_monotone]).  On singletons it agrees with X(u,v) up to
    mutual precedence ([hausdorff_singleton]); equality needs a skeletal
    quantale.  The subsets form a V-category again ([hausdorff_enriched]).

    A subset is a [Type]-valued predicate on objects.  The index universe of
    the chosen joins must accommodate the subsets and, for the derived meets,
    the lower bounds of a family in the carrier of the quantale.  The Boolean
    reading, over [Prop]-valued predicates, is
    Instance/Quantale/BoolHausdorff.v, and the regions of Exercise 2.52 are
    Instance/Cost/Regions.v. *)
Section Subsets.
Context {A : Type} {R : relation A} {P : PreOrder R} (Q : Quantale P).

Local Abbreviation D := (@q_monoidal _ _ P Q).
Local Abbreviation M := (smp_monoidal D).

Definition quantale_meet {Ix : Type} (d : Ix → A) : A :=
  projT1 (all_meets_of_joins (@q_joins _ _ P Q) Ix d).
Definition quantale_meet_glb {Ix : Type} (d : Ix → A) :
  IsGLB R d (quantale_meet d) :=
  projT2 (all_meets_of_joins (@q_joins _ _ P Q) Ix d).

Context (X : @Enriched (Proset P) M).
Local Abbreviation pt := (@eobj _ M X).
Local Abbreviation d := (@ehom _ M X).

Definition hausdorff_to (u : pt) (V : pt → Type) : A :=
  quantale_join Q (fun v : { v : pt & V v } => d u (projT1 v)).

Definition hausdorff_hom (U V : pt → Type) : A :=
  quantale_meet (fun u : { u : pt & U u } => hausdorff_to (projT1 u) V).

Lemma hausdorff_to_upper (u v : pt) (V : pt → Type) :
  V v → R (d u v) (hausdorff_to u V).
Proof. intro h; exact (fst (quantale_join_lub Q _) (existT _ v h)). Qed.

Lemma hausdorff_lower (u : pt) (U V : pt → Type) :
  U u → R (hausdorff_hom U V) (hausdorff_to u V).
Proof. intro h; exact (fst (quantale_meet_glb _) (existT _ u h)). Qed.

Lemma hausdorff_greatest (a : A) (U V : pt → Type) :
  (∀ u, U u → R a (hausdorff_to u V)) → R a (hausdorff_hom U V).
Proof. intro h; apply (snd (quantale_meet_glb _)); intros [u hu]; exact (h u hu). Qed.

Lemma hausdorff_to_least (a : A) (u : pt) (V : pt → Type) :
  (∀ v, V v → R (d u v) a) → R (hausdorff_to u V) a.
Proof. intro h; apply (snd (quantale_join_lub Q _)); intros [v hv]; exact (h v hv). Qed.

Lemma hausdorff_monotone (U U' V V' : pt → Type) :
  (∀ x, U' x → U x) → (∀ x, V x → V' x) →
  R (hausdorff_hom U V) (hausdorff_hom U' V').
Proof.
  intros hU hV; apply hausdorff_greatest; intros u hu.
  transitivity (hausdorff_to u V); [ exact (hausdorff_lower u U V (hU u hu)) | ].
  apply hausdorff_to_least; intros v hv; exact (hausdorff_to_upper u v V' (hV v hv)).
Qed.

Theorem hausdorff_singleton (u v : pt) :
  R (hausdorff_hom (fun x => x = u) (fun y => y = v)) (d u v) *
  R (d u v) (hausdorff_hom (fun x => x = u) (fun y => y = v)).
Proof.
  split.
  - transitivity (hausdorff_to u (fun y => y = v)).
    + exact (hausdorff_lower u (fun x => x = u) _ eq_refl).
    + apply hausdorff_to_least; intros y ->; reflexivity.
  - apply hausdorff_greatest; intros x ->; exact (hausdorff_to_upper u v _ eq_refl).
Qed.

Lemma hausdorff_refl (U : pt → Type) :
  R (@smp_unit _ _ _ D) (hausdorff_hom U U).
Proof.
  apply hausdorff_greatest; intros u hu.
  transitivity (d u u); [ exact (@eid _ M X u) | exact (hausdorff_to_upper u u U hu) ].
Qed.

Lemma hausdorff_trans (U V W : pt → Type) :
  R (@smp_tensor _ _ _ D (hausdorff_hom V W) (hausdorff_hom U V)) (hausdorff_hom U W).
Proof.
  apply hausdorff_greatest; intros u hu.
  transitivity (@smp_tensor _ _ _ D (hausdorff_hom V W) (hausdorff_to u V)).
  - apply (quantale_tensor_monotone Q); [ reflexivity | exact (hausdorff_lower u U V hu) ].
  - apply (snd (tensor_left_preserves_join D (@q_closed _ _ P Q) (hausdorff_hom V W)
                  _ _ (quantale_join_lub Q _))).
    intros [v hv]; unfold op_rel; cbn.
    transitivity (@smp_tensor _ _ _ D (hausdorff_to v W) (d u v)).
    + apply (quantale_tensor_monotone Q); [ exact (hausdorff_lower v V W hv) | reflexivity ].
    + unfold op_rel; rewrite smp_comm.
      apply (snd (tensor_left_preserves_join D (@q_closed _ _ P Q) (d u v)
                    _ _ (quantale_join_lub Q _))).
      intros [w hw]; unfold op_rel; cbn; rewrite smp_comm.
      transitivity (d u w); [ exact (@ecompose _ M X u v w) | exact (hausdorff_to_upper u w W hw) ].
Qed.

Definition hausdorff_enriched : @Enriched (Proset P) M.
Proof using Q X.
  unshelve refine (@Build_Enriched (Proset P) M (pt → Type) hausdorff_hom
    hausdorff_refl hausdorff_trans _ _ _); intros; apply (proset_thin P).
Defined.
End Subsets.
