Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Structure.Monoidal.
Require Import Category.Structure.Monoidal.Symmetric.
Require Import Category.Structure.Monoidal.Preorder.
Require Import Category.Structure.Monoidal.Preorder.OrderedMonoid.
Require Import Category.Construction.Enriched.
Require Import Category.Instance.Proset.
Require Import Category.Instance.Proset.Order.
Require Import Category.Instance.Met.Extended.
Require Import Category.Instance.Quantale.Cost.
Require Import Category.Instance.Cost.
Require Import Stdlib.Classes.RelationClasses.
Require Import Stdlib.Reals.Reals.
Require Import Stdlib.micromega.Lra.
Require Import Stdlib.Logic.ProofIrrelevance.

(** * Lawvere metric spaces as categories enriched in Cost

    Seven Sketches Definition 2.53, Example 2.54 and Exercise 2.55
    (printed p. 61) and Example 2.72 (printed p. 66).

    A Lawvere metric space is the library's [Enriched] at Cost. The order
    of Cost is reversed, so [eid] says 0 >= d(x,x), which forces
    d(x,x) = 0 ([lawvere_dist_refl]), and [ecompose] is the triangle
    inequality ([lawvere_triangle]). [lawvere_of_dist] goes back from a
    distance with those two properties.

    SYMMETRY AND SEPARATION ARE DELIBERATELY ABSENT, and distances may be
    infinite. Seven Sketches Exercise 2.73 restores the first two as
    dagger and skeletality; that is issue #795 and is not done here. The spaces of
    Instance/Met/Extended.v have both as fields, and no comparison with
    them is made here.

    [cost_functor_iff_short]: a function underlies a Cost-functor exactly
    when it does not increase distances. [finite_cost_enrichment_iff]
    answers Exercise 2.55: removing infinity from the base leaves exactly
    the spaces all of whose distances are finite.

    AXIOMS. This file declares none. Most are inherited from the Cost
    carrier and the classical real line; [fincost_ext] also applies
    [proof_irrelevance] directly, to identify nonnegativity proofs.
    doc/AXIOMS.md lists the assumptions by constant. *)

(** ** Definition 2.53 *)

Definition Cost_Category : Category := Proset cost_preorder.
Definition Cost_Monoidal : @Monoidal Cost_Category :=
  @braided_is_monoidal _ (@symmetric_is_braided _ Cost_SymmetricMonoidal).

Definition LawvereMetricSpace := @Enriched Cost_Category Cost_Monoidal.

Definition lawvere_dist (X : LawvereMetricSpace) (x y : @eobj _ _ X) : Cost :=
  @ehom _ _ X x y.

Lemma lawvere_dist_refl (X : LawvereMetricSpace) (x : @eobj _ _ X) :
  lawvere_dist X x x = cost_zero.
Proof.
  apply cost_antisymmetric; [apply cost_zero_top | exact (@eid _ _ X x)].
Qed.

Lemma lawvere_triangle (X : LawvereMetricSpace) (x y z : @eobj _ _ X) :
  cost_le (lawvere_dist X x z)
    (cost_plus (lawvere_dist X x y) (lawvere_dist X y z)).
Proof. rewrite cost_plus_comm; exact (@ecompose _ _ X x y z). Qed.

Definition lawvere_of_dist (A : Type) (d : A -> A -> Cost)
  (r : forall x, d x x = cost_zero)
  (t : forall x y z, cost_le (d x z) (cost_plus (d x y) (d y z))) :
  LawvereMetricSpace.
Proof.
  unshelve refine (@Build_Enriched Cost_Category Cost_Monoidal A d _ _ _ _ _).
  - intro x; cbn; rewrite r; exact (Rinf_le_refl _).
  - intros x y z; change (cost_le (d x z) (cost_plus (d y z) (d x y))).
    rewrite cost_plus_comm; apply t.
  - intros; apply (proset_thin cost_preorder).
  - intros; apply (proset_thin cost_preorder).
  - intros; apply (proset_thin cost_preorder).
Defined.

(** ** Example 2.54: the reals *)

Definition R_dist (x y : R) : Cost := exist _ (RFin (Rabs (y - x))) (Rabs_pos _).
Definition R_LawvereMetricSpace : LawvereMetricSpace.
Proof.
  refine (lawvere_of_dist R R_dist _ _).
  - intro x; apply cost_ext; change (RFin (Rabs (x - x)) = RFin 0).
    replace (x - x)%R with 0%R by ring; now rewrite Rabs_R0.
  - intros x y z; change (Rabs (z - x) <= Rabs (y - x) + Rabs (z - y))%R.
    replace (z - x)%R with ((y - x) + (z - y))%R by ring; apply Rabs_triang.
Defined.

(** ** Example 2.72: Cost-functors are the short maps *)

Definition short_map (X Y : LawvereMetricSpace)
  (F : @eobj _ _ X -> @eobj _ _ Y) : Prop :=
  forall x y, cost_le (lawvere_dist Y (F x) (F y)) (lawvere_dist X x y).

Definition cost_functor_iff_short (X Y : LawvereMetricSpace)
  (F : @eobj _ _ X -> @eobj _ _ Y) :
  { G : EnrichedFunctor Cost_Category X Y & @efobj _ _ _ _ G = F }
    ↔ short_map X Y F.
Proof.
  split.
  - intros [G <-] x y; exact (@efmap _ _ _ _ G x y).
  - intro h; unshelve eexists.
    + unshelve refine (@Build_EnrichedFunctor Cost_Category Cost_Monoidal X Y F _ _ _).
      * intros x y; exact (h x y).
      * intros; apply (proset_thin cost_preorder).
      * intros; apply (proset_thin cost_preorder).
    + reflexivity.
Defined.

(** ** Exercise 2.55: the base without infinity *)

Definition FinCost := {r : R | (0 <= r)%R}.
Definition fincost_order (a b : FinCost) : Prop := (proj1_sig b <= proj1_sig a)%R.
Definition fincost_preorder : PreOrder fincost_order.
Proof.
  split; [intro a; apply Rle_refl|].
  intros a b c h k; exact (Rle_trans _ _ _ k h).
Defined.
Lemma fincost_ext (a b : FinCost) : proj1_sig a = proj1_sig b -> a = b.
Proof.
  destruct a as [x hx], b as [y hy]; cbn; intros ->; f_equal.
  apply proof_irrelevance.
Qed.
Definition FinCost_OrderedMonoid : OrderedCommutativeMonoid fincost_preorder.
Proof.
  refine {| ocm_unit := exist _ 0%R (Rle_refl 0);
            ocm_op := fun a b => exist _ (proj1_sig a + proj1_sig b)%R
              (Rplus_le_le_0_compat _ _ (proj2_sig a) (proj2_sig b)) |}.
  - intros a b c h; exact (Rplus_le_compat_r (proj1_sig c) _ _ h).
  - intro a; apply fincost_ext; exact (Rplus_0_l _).
  - intros a b c; apply fincost_ext; exact (Rplus_assoc _ _ _).
  - intros a b; apply fincost_ext; exact (Rplus_comm _ _).
Defined.
Definition FinCost_Category : Category := Proset fincost_preorder.
Definition FinCost_Monoidal : @Monoidal FinCost_Category :=
  @braided_is_monoidal _ (@symmetric_is_braided _
    (OrderedMonoid_SymmetricMonoidal FinCost_OrderedMonoid)).
Definition cost_of_fin (a : FinCost) : Cost :=
  exist _ (RFin (proj1_sig a)) (proj2_sig a).

Definition fin_of_cost (a : Cost) : (a = cost_infinity -> False) ->
  { r : FinCost | cost_of_fin r = a }.
Proof.
  destruct a as [[x|] hx]; intro n.
  - exists (exist _ x hx); reflexivity.
  - exfalso; apply n; apply cost_ext; reflexivity.
Defined.

(** An enrichment in the finite base on a given carrier and distance. The
    enrichment laws hold because the base is thin. *)
Definition fin_enriched_on (A : Type) (f : A -> A -> FinCost) : Type :=
  ((forall x, @I _ FinCost_Monoidal ~{FinCost_Category}~> f x x) *
   (forall x y z,
      (f y z ⨂[FinCost_Monoidal] f x y)%object ~{FinCost_Category}~> f x z))%type.

Definition fin_enriched (A : Type) (f : A -> A -> FinCost)
  (H : fin_enriched_on A f) : @Enriched FinCost_Category FinCost_Monoidal.
Proof.
  unshelve refine (@Build_Enriched FinCost_Category FinCost_Monoidal A f
    (fst H) (snd H) _ _ _); intros; apply (proset_thin fincost_preorder).
Defined.

Definition fin_enriched_on_of (E : @Enriched FinCost_Category FinCost_Monoidal) :
  fin_enriched_on (@eobj _ _ E) (@ehom _ _ E) :=
  (@eid _ _ E, @ecompose _ _ E).

Definition finite_cost_enrichment_iff (X : LawvereMetricSpace) :
  { f : @eobj _ _ X -> @eobj _ _ X -> FinCost &
    ((forall x y, cost_of_fin (f x y) = lawvere_dist X x y) *
     fin_enriched_on (@eobj _ _ X) f)%type } ↔
  (forall x y, lawvere_dist X x y = cost_infinity -> False).
Proof.
  split.
  - intros [f [h _]] x y e; rewrite <- h in e.
    apply (f_equal (@proj1_sig _ _)) in e; discriminate e.
  - intro n.
    pose (f := fun x y => proj1_sig (fin_of_cost _ (n x y))).
    assert (h : forall x y, cost_of_fin (f x y) = lawvere_dist X x y)
      by (intros; exact (proj2_sig (fin_of_cost _ (n x y)))).
    exists f; split; [exact h|split].
    + intro x; change (cost_le (cost_of_fin (f x x)) cost_zero).
      rewrite h, lawvere_dist_refl; exact (Rinf_le_refl _).
    + intros x y z; pose proof (@ecompose _ _ X x y z) as k.
      change (cost_le (lawvere_dist X x z)
        (cost_plus (lawvere_dist X y z) (lawvere_dist X x y))) in k.
      rewrite <- (h x z), <- (h y z), <- (h x y) in k; exact k.
Defined.

(** Conversely, every enrichment in the finite base is a Lawvere metric
    space on the same carrier. *)
Definition lawvere_of_fin (E : @Enriched FinCost_Category FinCost_Monoidal) :
  LawvereMetricSpace.
Proof.
  refine (lawvere_of_dist (@eobj _ _ E)
    (fun x y => cost_of_fin (@ehom _ _ E x y)) _ _).
  - intro x; apply cost_antisymmetric; [apply cost_zero_top|].
    exact (@eid _ _ E x).
  - intros x y z; rewrite cost_plus_comm; exact (@ecompose _ _ E x y z).
Defined.

Lemma lawvere_of_fin_finite (E : @Enriched FinCost_Category FinCost_Monoidal)
  (x y : @eobj _ _ E) :
  lawvere_dist (lawvere_of_fin E) x y = cost_infinity -> False.
Proof. intro e; apply (f_equal (@proj1_sig _ _)) in e; discriminate e. Qed.
