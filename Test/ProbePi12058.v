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
Require Import Category.Instance.Cat.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Top.
Require Import Category.Instance.Top.Interval.
Require Import Category.Instance.Top.FundamentalGroupoid.
Require Import Category.Instance.Top.Homotopy.
Require Import Category.Instance.Top.Monadicity.TypeValued.
Require Import Category.Instance.Top.FundamentalGroupoid.Functor.
Require Import Category.Instance.Top.FundamentalGroupoid.Homotopy.
Require Import Category.Instance.Top.FundamentalGroupoid.Product.
Require Import Category.Instance.Top.FundamentalGroupoid.Product.Large.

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

(** The direct product tests pin the index above the point, hom and ambient
    category object universes. The lifted comparison uses a larger Cat, with
    lifted levels at least the index. The point product makes both inhabited. *)
Section LargerIndex.
Universes o h c i.
Constraint o < h.
Constraint h < c.
Constraint c < i.
Context {I : Type@{i}} {X : I → TopSpace@{o}} {Z : TopSpace@{o}}
  {pr : ∀ i, Z ~{Top@{h o}}~> X i} (P : @IsIndexedProduct Top I X Z pr).

Definition pi1_large_point_product : @IsIndexedProduct Top@{h o} I (fun _ => Point_Top@{o}) Point_Top@{o}
  (fun _ => @id Top@{h o} Point_Top@{o}).
Proof.
  constructor; intros W R.
  exists (top_one W).
  - intro j; apply top_one_unique.
  - intros f _; apply top_one_unique.
Defined.

Example pi1_large_forward {a b : Z} (p : Path Z a b) (j : I) (t : Ipt) :
  path_map (fmap[to (Pi1_lifted_indexed_iso P)] p j) t ≈ pr j (path_map p t).
Proof. reflexivity. Qed.

Example pi1_large_forward_respects (f g : ∀ j, Z ~{Top@{h o}}~> X j)
  (e : ∀ j, f j ≈[Top] g j) : Pi1_lifted_forward f ≈ Pi1_lifted_forward g.
Proof.
  assert (Q : Proper (forall_relation (fun j => @equiv _ (@homset Top@{h o} Z (X j))) ==> equiv)
    (@Pi1_lifted_forward I X Z)) by typeclasses eauto.
  exact (Q f g e).
Qed.

Example pi1_large_inverse (x y : ∀ j, X j)
  (p : ∀ j, Path (X j) (x j) (y j)) (j : I) (t : Ipt) :
  pr j (path_map (@fmap _ _ (from (Pi1_lifted_indexed_iso P)) x y p) t) ≈ path_map (p j) t.
Proof. apply Pi1_family_path_proj. Qed.

Example pi1_large_pair_projection (x y : ∀ j, X j)
  (p : ∀ j, Path (X j) (x j) (y j)) (j : I) (t : Ipt) :
  pr j (path_map (Pi1_family_path P x y p) t) ≈ path_map (p j) t.
Proof. exact (Pi1_family_path_proj P x y p j t). Qed.

Example pi1_large_extend_projection (a : Z) (y : ∀ j, X j)
  (u : ∀ j, Path (X j) (pr j a) (y j)) (j : I) (t : Ipt) :
  pr j (path_map (Pi1_family_extend P a y u) t) ≈ path_map (u j) t.
Proof. exact (Pi1_family_extend_proj P a y u j t). Qed.

Example pi1_large_extend_respects (a : Z) (y : ∀ j, X j)
  (u v : ∀ j, Path (X j) (pr j a) (y j)) (e : ∀ j, PathHomotopy (u j) (v j)) :
  PathHomotopy (Pi1_family_extend P a y u) (Pi1_family_extend P a y v).
Proof.
  assert (Q : Proper (forall_relation (fun j => @equiv _ (Path_Setoid (pr j a) (y j))) ==>
    @equiv _ (Path_Setoid a (ipoint P y))) (Pi1_family_extend P a y)) by typeclasses eauto.
  exact (Q u v e).
Qed.

Definition pi1_strict_large_product :
  @IsIndexedProduct Grpd@{c h c h h c c o h} I
    (fun j => Pi1@{h c h o h} (X j)) (Pi1@{h c h o h} Z)
    (fun j => fmap[Pi1@{h c h o h}] (pr j)) := Pi1_indexed_product P.
Definition pi1_strict_large_product_cat :
  @IsIndexedProduct Cat@{c h c o h} I
    (fun j => FundamentalGroupoid@{h o} (X j)) (FundamentalGroupoid@{h o} Z)
    (fun j => Pi1_map@{h o} (pr j)) := Pi1_indexed_product_cat P.
Definition pi1_strict_large_iso := Pi1_lifted_indexed_iso P.
Definition pi1_large_inhabited :
  @IsIndexedProduct Grpd@{c h c h h c c o h} I
    (fun _ => Pi1@{h c h o h} Point_Top@{o}) (Pi1@{h c h o h} Point_Top@{o})
    (fun _ => fmap[Pi1@{h c h o h}] (@id Top@{h o} Point_Top@{o})) :=
  Pi1_indexed_product pi1_large_point_product.
Definition pi1_large_inhabited_cat :
  @IsIndexedProduct Cat@{c h c o h} I
    (fun _ => FundamentalGroupoid@{h o} Point_Top@{o}) (FundamentalGroupoid@{h o} Point_Top@{o})
    (fun _ => Pi1_map@{h o} (@id Top@{h o} Point_Top@{o})) :=
  Pi1_indexed_product_cat pi1_large_point_product.
Definition pi1_large_inhabited_iso := Pi1_lifted_indexed_iso pi1_large_point_product.
End LargerIndex.
