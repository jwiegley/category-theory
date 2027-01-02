Require Import Category.Lib.
Require Import Category.Instance.Quantale.Cost.
Require Import Category.Instance.Cost.
Require Import Category.Instance.Cost.Metric.
Require Import Stdlib.Reals.Reals.
Require Import Stdlib.micromega.Lra.
Require Import Category.Structure.Quantale.Hausdorff.
Open Scope R_scope.

(** * Regions and their worst-case distance

    Seven Sketches Exercise 2.52 (printed p. 60).  The regions are subsets
    of the real line, standing for the places on the map of the book:
    [spain] is {0}, [boston] is {1} and [us] is {1,2}.  The distance from A
    to B is the supremum over starting points in A of the infimum of the
    distances to points of B, the value of Structure/Quantale/Hausdorff.v at
    Cost.  A nearest point of B need not exist in general; for the three
    finite regions here both extrema are attained.

    Two axioms of Definition 2.51 do not hold for it.  The distance from
    [spain] to [us] is 1 and back it is 2 ([regions_hausdorff_asymmetric]);
    from [boston] to [us] it is 0, though the two are different
    ([regions_hausdorff_not_separated]).  The assumptions are those of
    [cost_quantale], recorded in doc/AXIOMS.md. *)

Definition region_dist : (R -> Type) -> (R -> Type) -> Cost :=
  hausdorff_hom cost_quantale R_LawvereMetricSpace.
Definition Regions : LawvereMetricSpace :=
  hausdorff_enriched cost_quantale R_LawvereMetricSpace.

Definition spain (x : R) : Prop := x = 0.
Definition boston (x : R) : Prop := x = 1.
Definition us (x : R) : Prop := x = 1 \/ x = 2.

(* d(u,V) for a nearest point v of V. *)
Lemma region_to_nearest (u v : R) (V : R -> Prop) :
  V v -> (forall w, V w -> Rabs (v - u) <= Rabs (w - u)) ->
  hausdorff_to cost_quantale R_LawvereMetricSpace u V = Category.Instance.Cost.Metric.R_dist u v.
Proof.
  intros hv hmin; apply cost_antisymmetric.
  - apply (hausdorff_to_least cost_quantale R_LawvereMetricSpace).
    intros w hw; exact (hmin w hw).
  - exact (hausdorff_to_upper cost_quantale R_LawvereMetricSpace u v V hv).
Qed.

Lemma region_dist_spain_us : region_dist spain us = Category.Instance.Cost.Metric.R_dist 0 1.
Proof.
  rewrite <- (region_to_nearest 0 1 us).
  - apply cost_antisymmetric.
    + exact (hausdorff_lower cost_quantale R_LawvereMetricSpace 0 spain us eq_refl).
    + apply (hausdorff_greatest cost_quantale R_LawvereMetricSpace).
      intros u ->; apply cost_preorder.
  - left; reflexivity.
  - intros w [-> | ->]; rewrite !Rabs_right; lra.
Qed.

Lemma region_dist_us_spain : region_dist us spain = Category.Instance.Cost.Metric.R_dist 2 0.
Proof.
  apply cost_antisymmetric.
  - rewrite <- (region_to_nearest 2 0 spain eq_refl).
    + exact (hausdorff_lower cost_quantale R_LawvereMetricSpace 2 us spain (or_intror eq_refl)).
    + intros w ->; apply Rle_refl.
  - apply (hausdorff_greatest cost_quantale R_LawvereMetricSpace).
    intros u hu; rewrite (region_to_nearest u 0 spain eq_refl).
    + destruct hu as [-> | ->];
        unfold cost_order; cbn; rewrite !Rabs_left; lra.
    + intros w ->; apply Rle_refl.
Qed.

Theorem regions_hausdorff_asymmetric :
  region_dist spain us = region_dist us spain -> False.
Proof.
  rewrite region_dist_spain_us, region_dist_us_spain; intro e.
  apply (f_equal (@proj1_sig _ _)) in e; cbn in e; injection e as e.
  rewrite Rabs_right, Rabs_left in e; lra.
Qed.

Theorem regions_hausdorff_not_separated :
  (region_dist boston us = cost_zero) * (boston = us -> False).
Proof.
  split.
  - apply cost_antisymmetric; [ apply cost_zero_top | ].
    apply (hausdorff_greatest cost_quantale R_LawvereMetricSpace).
    intros u ->.
    rewrite (region_to_nearest 1 1 us (or_introl eq_refl)).
    + unfold cost_order; cbn; replace (1 - 1) with 0 by ring; rewrite Rabs_R0; lra.
    + intros w _; replace (1 - 1) with 0 by ring; rewrite Rabs_R0; apply Rabs_pos.
  - intro e; assert (h : boston 2) by (rewrite e; right; reflexivity).
    unfold boston in h; lra.
Qed.
