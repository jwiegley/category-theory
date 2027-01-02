Require Import Category.Lib.
Require Import Category.Construction.Enriched.
Require Import Category.Construction.Enriched.BaseChange.
Require Import Category.Instance.Cost.Metric.
Require Import Category.Instance.Cost.Bool.
Require Import Category.Instance.Cost.Regions.
Require Import Category.Instance.Cost.BaseChange.

(** Boundaries of #793: Seven Sketches Example 2.65, Exercises 2.67 and 2.68. *)

(* Both preorders come from the general change of base. *)
Example p793_zero_general (X : LawvereMetricSpace) :
  basechange_zero X = monotone_base_change zero_monotone X := eq_refl.
Example p793_finite_general (X : LawvereMetricSpace) :
  basechange_finite X = monotone_base_change finite_monotone X := eq_refl.

Example p793_zero_hom (X : LawvereMetricSpace) (x y : @eobj _ _ X) :
  @ehom _ _ (basechange_zero X) x y = cost_to_bool_zero (lawvere_dist X x y)
  := eq_refl.

(* The distances of the three regions are those of Exercise 2.52. *)
Example p793_region_dist (a b : Region) :
  lawvere_dist ThreeRegions a b
    = region_dist (region_points a) (region_points b) := eq_refl.

(* The preorder on the regions is not symmetric. *)
Example p793_boston_us :
  bool_related (basechange_zero ThreeRegions) Boston US *
  (bool_related (basechange_zero ThreeRegions) US Boston -> False).
Proof.
  split.
  - exact (proj2 (regions_preorder Boston US) Logic.I).
  - exact (proj1 (regions_preorder US Boston)).
Qed.

(* Spain is comparable with neither of the other two. *)
Example p793_spain_isolated (r : Region) :
  (bool_related (basechange_zero ThreeRegions) Spain r -> r = Spain) *
  (bool_related (basechange_zero ThreeRegions) r Spain -> r = Spain).
Proof.
  split; intro h; apply (proj1 (regions_preorder _ _)) in h;
    destruct r; solve [ reflexivity | destruct h ].
Qed.
