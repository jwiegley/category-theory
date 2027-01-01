Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Construction.Enriched.
Require Import Category.Instance.Met.Extended.
Require Import Category.Instance.Quantale.Cost.
Require Import Category.Instance.Cost.
Require Import Category.Instance.Cost.Metric.
Require Import Stdlib.Reals.Reals.
Require Import Stdlib.micromega.Lra.

(** Boundaries of #787: Seven Sketches §2.3.3 and Example 2.72. *)

Example p787_is_enriched :
  LawvereMetricSpace = @Enriched Cost_Category Cost_Monoidal := eq_refl.

Example p787_real_distance (x y : R) :
  proj1_sig (lawvere_dist R_LawvereMetricSpace x y) = RFin (Rabs (y - x))
  := eq_refl.

(* One-way: free from false to true, impossible back. *)
Definition p787_oneway_dist (a b : bool) : Cost :=
  if a then (if b then cost_zero else cost_infinity) else cost_zero.
Definition p787_oneway : LawvereMetricSpace.
Proof.
  refine (lawvere_of_dist bool p787_oneway_dist _ _).
  - intros []; reflexivity.
  - intros [] [] []; unfold cost_le; cbn; try exact Logic.I; lra.
Defined.

Example p787_not_symmetric :
  lawvere_dist p787_oneway false true = lawvere_dist p787_oneway true false ->
  False.
Proof. intro e; apply (f_equal (@proj1_sig _ _)) in e; discriminate e. Qed.

Example p787_not_separated :
  (forall x y, lawvere_dist p787_oneway x y = cost_zero -> x = y) -> False.
Proof. intro h; discriminate (h false true eq_refl). Qed.

(* Exercise 2.55 excludes it. *)
Example p787_not_finite
  (f : bool -> bool -> FinCost)
  (h : forall x y, cost_of_fin (f x y) = lawvere_dist p787_oneway x y)
  (H : fin_enriched_on bool f) : False.
Proof.
  exact (fst (finite_cost_enrichment_iff p787_oneway) (f; (h, H))
           true false eq_refl).
Qed.

(* Doubling on the reals is no Cost-functor. *)
Example p787_doubling
  (G : EnrichedFunctor Cost_Category R_LawvereMetricSpace R_LawvereMetricSpace)
  (e : @efobj _ _ _ _ G = (fun x : R => (2 * x)%R)) : False.
Proof.
  pose proof (fst (cost_functor_iff_short _ _ _) (G; e) 0%R 1%R) as h.
  change (Rabs (2 * 1 - 2 * 0) <= Rabs (1 - 0))%R in h.
  rewrite !Rabs_right in h by lra; lra.
Qed.
