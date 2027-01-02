Require Import Category.Lib.
Require Import Category.Construction.Enriched.
Require Import Category.Construction.Enriched.BaseChange.
Require Import Category.Structure.Monoidal.Preorder.Weak.
Require Import Category.Functor.Structure.Monoidal.Preorder.
Require Import Category.Instance.Proset.
Require Import Category.Instance.Proset.Order.
Require Import Category.Instance.Quantale.Cost.
Require Import Category.Instance.Cost.Metric.
Require Import Category.Instance.Cost.Bool.
Require Import Category.Instance.Cost.Regions.
Require Import Category.Structure.Quantale.Hausdorff.
Require Import Stdlib.Classes.RelationClasses.
Require Import Stdlib.Reals.Reals.
Require Import Stdlib.micromega.Lra.
Open Scope R_scope.

(** * Change of base from Cost to Bool

    Seven Sketches Example 2.65 and Exercises 2.67 and 2.68 (printed p. 65).

    The change of base of Construction/Enriched/BaseChange.v along the
    monotone "is the cost zero?" turns a Lawvere metric space into a
    Bool-category whose relation is d(x,y) = 0
    ([basechange_zero_preorder]).  Along "is the cost finite?" the relation
    is that d(x,y) is not infinite ([basechange_finite_preorder]).

    The two differ already on the real line, at the points 0 and 1
    ([basechange_zero_vs_finite_differ]).  So "the preorder underlying a
    metric space" is not determined until a monotone is named.

    For the three regions of Exercise 2.52 the first relation is worked out
    at all nine pairs ([regions_preorder]): besides each region with itself,
    only [Boston] is below [US].  It is containment of the regions
    ([regions_preorder_containment]). *)

Definition zero_monotone : MonoidalMonotone cost_weak bool_weak :=
  strong_is_lax _ _ (strict_is_strong _ _ cost_to_bool_zero_strict).
Definition finite_monotone : MonoidalMonotone cost_weak bool_weak :=
  strong_is_lax _ _ (strict_is_strong _ _ cost_to_bool_finite_strict).

Definition basechange_zero (X : LawvereMetricSpace) :=
  monotone_base_change zero_monotone X.
Definition basechange_finite (X : LawvereMetricSpace) :=
  monotone_base_change finite_monotone X.

(* The relation presented by a Bool-category. *)
Definition bool_related
  (E : @Enriched (Proset bool_PreOrder) (weak_preorder_monoidal bool_weak))
  (x y : @eobj _ _ E) : Prop := @ehom _ _ E x y = true.

Lemma bool_related_preorder E : PreOrder (bool_related E).
Proof.
  split.
  - intro x; exact (@eid _ _ E x eq_refl).
  - intros x y z h k.
    apply (@ecompose _ _ E x y z); cbn; unfold bool_related in *.
    rewrite h, k; reflexivity.
Qed.

Theorem basechange_zero_preorder (X : LawvereMetricSpace) (x y : @eobj _ _ X) :
  bool_related (basechange_zero X) x y <-> lawvere_dist X x y = cost_zero.
Proof. exact (cost_to_bool_zero_spec (lawvere_dist X x y)). Qed.

Theorem basechange_finite_preorder (X : LawvereMetricSpace)
  (x y : @eobj _ _ X) :
  bool_related (basechange_finite X) x y <->
    (lawvere_dist X x y = cost_infinity -> False).
Proof. exact (cost_to_bool_finite_spec (lawvere_dist X x y)). Qed.

(* On the real line the points 0 and 1 are at finite nonzero distance. *)
Theorem basechange_zero_vs_finite_differ :
  (bool_related (basechange_zero R_LawvereMetricSpace) 0 1 -> False) *
  bool_related (basechange_finite R_LawvereMetricSpace) 0 1.
Proof.
  split.
  - intro h.
    apply (proj1 (basechange_zero_preorder R_LawvereMetricSpace 0 1)) in h.
    apply (f_equal (@proj1_sig _ _)) in h; cbn in h; injection h as h.
    rewrite Rabs_right in h; lra.
  - apply (proj2 (basechange_finite_preorder R_LawvereMetricSpace 0 1)).
    intro e; apply (f_equal (@proj1_sig _ _)) in e; discriminate e.
Qed.

(** ** Exercise 2.67: the three regions *)

(* The three regions of Exercise 2.52, as a space of their own. *)
Inductive Region := US | Spain | Boston.

Definition region_points (r : Region) : R -> Prop :=
  match r with US => us | Spain => spain | Boston => boston end.

Definition ThreeRegions : LawvereMetricSpace.
Proof.
  refine (lawvere_of_dist Region
    (fun a b => region_dist (region_points a) (region_points b)) _ _).
  - intro a; exact (lawvere_dist_refl Regions (region_points a)).
  - intros a b c; exact (lawvere_triangle Regions _ (region_points b) _).
Defined.

(* A point of U at nonzero distance from its nearest point of V keeps the
   distance from U to V away from zero. *)
Lemma region_dist_nonzero (U V : R -> Prop) (u v : R) :
  U u -> V v -> (forall w, V w -> Rabs (v - u) <= Rabs (w - u)) ->
  v <> u -> region_dist U V = cost_zero -> False.
Proof.
  intros hu hv hmin ne e.
  pose proof (hausdorff_lower cost_quantale R_LawvereMetricSpace u U V hu) as h.
  rewrite (region_to_nearest u v V hv hmin) in h.
  change (cost_order (region_dist U V)
            (Category.Instance.Cost.Metric.R_dist u v)) in h.
  rewrite e in h; unfold cost_order in h; cbn in h.
  pose proof (Rabs_pos_lt (v - u)) as p; assert (v - u <> 0) by lra.
  specialize (p H); lra.
Qed.

(* Every pair decided: below exactly when equal, or Boston below US. *)
Definition region_below (a b : Region) : Prop :=
  match a, b with
  | US, US | Spain, Spain | Boston, Boston | Boston, US => True
  | _, _ => False
  end.

Theorem regions_preorder (a b : Region) :
  bool_related (basechange_zero ThreeRegions) a b <-> region_below a b.
Proof.
  etransitivity; [ exact (basechange_zero_preorder ThreeRegions a b) | ].
  change (region_dist (region_points a) (region_points b) = cost_zero
            <-> region_below a b).
  destruct a, b; cbn [region_points region_below]; split; intro h;
    try exact Logic.I; try (exfalso; exact h).
  - exact (lawvere_dist_refl Regions us).
  - refine (region_dist_nonzero us spain 1 0 (or_introl eq_refl) eq_refl _ _ h);
      [ intros w ->; apply Rle_refl | lra ].
  - refine (region_dist_nonzero us boston 2 1
              (or_intror eq_refl) eq_refl _ _ h);
      [ intros w ->; apply Rle_refl | lra ].
  - refine (region_dist_nonzero spain us 0 1 eq_refl (or_introl eq_refl) _ _ h);
      [ intros w [-> | ->]; rewrite !Rabs_right; lra | lra ].
  - exact (lawvere_dist_refl Regions spain).
  - refine (region_dist_nonzero spain boston 0 1 eq_refl eq_refl _ _ h);
      [ intros w ->; apply Rle_refl | lra ].
  - exact (fst regions_hausdorff_not_separated).
  - refine (region_dist_nonzero boston spain 1 0 eq_refl eq_refl _ _ h);
      [ intros w ->; apply Rle_refl | lra ].
  - exact (lawvere_dist_refl Regions boston).
Qed.

(* The reading of the relation: containment. *)
Corollary regions_preorder_containment (a b : Region) :
  bool_related (basechange_zero ThreeRegions) a b <->
  (forall x, region_points a x -> region_points b x).
Proof.
  rewrite regions_preorder; split.
  - destruct a, b; cbn; intros h x hx; try destruct h; try exact hx.
    left; exact hx.
  - intro h; destruct a, b; cbn in *; try exact Logic.I;
      unfold us, spain, boston in h.
    + specialize (h 1 (or_introl eq_refl)); lra.
    + specialize (h 2 (or_intror eq_refl)); lra.
    + destruct (h 0 eq_refl); lra.
    + specialize (h 0 eq_refl); lra.
    + specialize (h 1 eq_refl); lra.
Qed.
