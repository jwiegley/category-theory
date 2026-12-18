Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Theory.Equivalence.
Require Import Category.Theory.Equivalence.FullFaithful.
Require Import Category.Structure.Groupoid.Connected.
Require Import Category.Structure.Cartesian.
Require Import Category.Structure.Limit.Product.
Require Import Category.Construction.Product.
Require Import Category.Instance.Grpd.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Top.
Require Import Category.Instance.Top.Interval.
Require Import Category.Instance.Top.FundamentalGroupoid.
Require Import Category.Instance.Top.Homotopy.
Require Import Category.Instance.Top.Monadicity.TypeValued.
Require Import Category.Instance.Top.FundamentalGroupoid.Functor.
Require Import Category.Instance.Top.FundamentalGroupoid.Product.
Require Import Category.Instance.Top.FundamentalGroupoid.Homotopy.

(** #2058. Evaluate representatives, not just homotopy classes: all paths
    between fixed points in the interval give the same class. *)
Local Definition segment : Path I_Top I_zero I_one :=
  @Build_Path I_Top I_zero I_one (@id Top I_Top) eq_refl eq_refl.

Example push_reverse (t : Ipt) :
  path_map (fmap[fmap[Pi1_Cat] I_rev] segment) t ≈ I_rev t.
Proof. reflexivity. Qed.

Example track_component (t : Ipt) :
  path_map (transform[to (Pi1_homotopy_iso interval_contraction)] I_one) t ≈
    I_straight (sq_pt I_one t).
Proof. reflexivity. Qed.

Example track_respects_points {X Y : TopSpace} {f g : X ~{Top}~> Y}
  (H : Homotopy f g) (x y : X) (e : x ≈ y) :
  htpy_track_map H x ≈[Top] htpy_track_map H y.
Proof.
  assert (P : Proper (equiv ==> equiv) (htpy_track_map H)) by typeclasses eauto.
  exact (P x y e).
Qed.

Example contraction_naturality :
  PathHomotopy
    (path_concat (path_push (@id Top I_Top) segment) (htpy_track interval_contraction I_one))
    (path_concat (htpy_track interval_contraction I_zero) (path_push I_const_zero segment)).
Proof. exact (htpy_track_natural interval_contraction segment). Qed.

(** The set map underlying [top_bool_to_indisc] is the identity,
    but the image has a path between the two distinct points. *)
Theorem Pi1_bool_not_equivalence : EquivalenceOfCategories (Pi1_map top_bool_to_indisc) → False.
Proof.
  intro E.
  apply no_path_true_false.
  exact (@prefmap _ _ (Pi1_map top_bool_to_indisc) (Equivalence_Full E) true false
    (connected_arrow (fundamental_groupoid_is_groupoid TwoPoint_Indiscrete)
      TwoPoint_Indiscrete_pi_connected true false)).
Qed.

Example separates_topologies : EquivalenceOfCategories (Pi1_map top_bool_to_indisc) → False.
Proof. exact Pi1_bool_not_equivalence. Qed.

Example interval_to_point : EquivalenceOfCategories (Pi1_map (top_one I_Top)).
Proof. exact Pi1_interval_equivalence. Qed.

(** The inverse pairs two different paths. Test both coordinates of the
    actual representative after applying the forward comparison. *)
Local Abbreviation G := (FundamentalGroupoid I_Top).
Local Definition opposite_edges : (I_zero, I_one) ~{G ∏ G}~> (I_one, I_zero) :=
  (segment, path_rev segment).

Example square_round_trip (t : Ipt) :
  let r := fmap[to Pi1_square_iso] (fmap[from Pi1_square_iso] opposite_edges) in
  (path_map (fst r) t ≈ t) ∧ (path_map (snd r) t ≈ I_rev t).
Proof. split; reflexivity. Qed.

Example square_product : @IsCartesianProduct Grpd (Pi1 I_Top) (Pi1 I_Top) (Pi1 Sq_Top) :=
  Pi1_product Sq_Top_product.

Section Indexed.
Context {I : Type} {X : I → TopSpace} {Z : TopSpace} {pr : ∀ i, Z ~{Top}~> X i}
  (P : @IsIndexedProduct Top I X Z pr).

Example indexed_forward {a b : Z} (p : Path Z a b) (i : I) (t : Ipt) :
  path_map (fmap[to (Pi1_indexed_iso P)] p i) t ≈ pr i (path_map p t).
Proof. reflexivity. Qed.

Example indexed_image :
  @IsIndexedProduct Grpd I (fun i => Pi1 (X i)) (Pi1 Z) (fun i => fmap[Pi1] (pr i)) :=
  Pi1_indexed_product P.
End Indexed.
