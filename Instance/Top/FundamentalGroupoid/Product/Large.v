(** The indexed comparison at arbitrary index universes (#2058).

    [Pi1_indexed_product] needs no bound on the index. Its comparison with
    [PiCat] must be made in one instance of [Cat], whose objects have a
    common object and hom universe. If the index exceeds either universe,
    the generic [PiCat] representation is not formable in the original instance. Rebuild each groupoid
    through [LiftCat], raising both universes enough to hold the family.
    The result is [Pi1_lifted_indexed_iso]. When the index fits already,
    Product.v's [Pi1_indexed_iso] states the unlifted comparison directly.

    [Lift_after] cannot lift the SOURCE hom level, so [projections] builds
    the same postcomposition action with the lifted source and target.
    [Pi1_lifted_pair] reuses the family-path and detection constructions
    from Product.v; its functor wrapper must likewise use the lifted levels.
    This is a universe change, not a quotient or a new equality of paths. *)

Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Structure.Groupoid.
Require Import Category.Structure.Limit.Product.
Require Import Category.Construction.Lift.
Require Import Category.Construction.Product.Indexed.
Require Import Category.Instance.Cat.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Top.
Require Import Category.Instance.Top.Interval.
Require Import Category.Instance.Top.FundamentalGroupoid.
Require Import Category.Instance.Top.FundamentalGroupoid.Functor.
Require Import Category.Instance.Top.FundamentalGroupoid.Product.

Section Lifted.
Universes i o h lo lh.
Constraint o < h.
Constraint o <= lo.
Constraint h <= lh.
Constraint i <= lo.
Constraint i <= lh.
Context {I : Type@{i}} {X : I → TopSpace@{o}} {Z : TopSpace@{o}}
  {pr : ∀ i, Z ~{Top@{h o}}~> X i} (P : @IsIndexedProduct Top I X Z pr).
Local Abbreviation D := (LiftCat@{o h lo lh} (FundamentalGroupoid@{h o} Z)).
Local Abbreviation F := (fun i : I => LiftCat@{o h lo lh} (FundamentalGroupoid@{h o} (X i))).
Local Abbreviation C := (@PiCat@{i lo lh lo lh} I F).

Local Definition projection_map (i : I) (f : Z ~{Top@{h o}}~> X i) : D ⟶ F i :=
  @Build_Functor D (F i) (fun z => f z) (@path_push Z (X i) f)
    (path_push_respects f) (path_push_const f)
    (fun _ _ _ q p => path_push_concat f p q).

Local Definition projections (i : I) : D ⟶ F i := projection_map i (pr i).

Definition Pi1_lifted_pair {W : Category@{lo lh lh}} (R : ∀ i, W ⟶ F i) : W ⟶ D.
Proof using P.
  refine (@Build_Functor W D
    (fun w => ipoint P (fun i => R i w))
    (fun a b p => Pi1_family_path P (fun i => R i a) (fun i => R i b) (fun i => fmap[R i] p)) _ _ _).
  - intros a b p q e; apply Pi1_family_path_respects; intro i; exact (@fmap_respects W _ (R i) a b p q e).
  - intro x.
    change (@equiv _ (Path_Setoid (ipoint P (fun i => R i x)) (ipoint P (fun i => R i x)))
      (Pi1_family_path P _ _ (fun i => fmap[R i] (@id W x))) (const_path (ipoint P (fun i => R i x)))).
    transitivity (Pi1_family_path P (fun i => R i x) (fun i => R i x) (fun i => const_path (R i x))).
    + apply Pi1_family_path_respects; intro i; exact (@fmap_id W _ (R i) x).
    + apply pointwise_homotopic; intro t; apply (ipoint_ext P); intro i.
      transitivity (R i x); [exact (Pi1_family_path_proj P _ _ _ i t)|symmetry; exact (ipoint_proj P (fun j => R j x) i)].
  - intros x y z q p.
    change (@equiv _ (Path_Setoid (ipoint P (fun i => R i x)) (ipoint P (fun i => R i z)))
      (Pi1_family_path P _ _ (fun i => fmap[R i] (q ∘[W] p)))
      (path_concat (Pi1_family_path P _ _ (fun i => fmap[R i] p)) (Pi1_family_path P _ _ (fun i => fmap[R i] q)))).
    transitivity (Pi1_family_path P (fun i => R i x) (fun i => R i z)
      (fun i => path_concat (fmap[R i] p) (fmap[R i] q))).
    + apply Pi1_family_path_respects; intro i; exact (@fmap_comp W _ (R i) _ _ _ q p).
    + apply pointwise_homotopic; intro t; apply (ipoint_ext P); intro i.
      transitivity (path_map (path_concat (fmap[R i] p) (fmap[R i] q)) t);
        [exact (Pi1_family_path_proj P _ _ _ i t)|].
      symmetry; exact (concat_compare_pt (pr i) _ _ _ _
        (Pi1_family_path_proj P _ _ _ i) (Pi1_family_path_proj P _ _ _ i) t).
Defined.

Definition Pi1_lifted_forward (q : ∀ i, Z ~{Top@{h o}}~> X i) : D ⟶ C :=
  PiCat_Pair (fun i => projection_map i (q i)).
Definition Pi1_lifted_proj (i : I) : C ⟶ F i.
Proof.
  refine (@Build_Functor C (F i) (fun x => x i) (fun x y f => f i) _ _ _).
  - intros x y f g e; exact (e i).
  - intro x; reflexivity.
  - intros x y z f g; reflexivity.
Defined.

Definition Pi1_lifted_backward : C ⟶ D := Pi1_lifted_pair (fun i => Pi1_lifted_proj i).


Local Definition point_iso (i : I) {a b : X i} (e : a ≈ b) : a ≅[F i] b :=
  let j := equal_points_iso e in
  @Build_Isomorphism (F i) a b (to j) (from j) (iso_to_from j) (iso_from_to j).

Local Lemma projection_map_respects (i : I) (f g : Z ~{Top@{h o}}~> X i)
  (e : f ≈ g) : projection_map i f ≈ projection_map i g.
Proof.
  exists (fun x => point_iso i (e x)); intros a b p; symmetry.
  pose (j := point_iso i (e b)).
  pose (k := point_iso i (e a)).
  pose (u := path_push f p).
  assert (nat : to j ∘[F i] u ≈[F i] path_push g p ∘[F i] to k).
  { apply point_tracks_natural; intro t; exact (e (path_map p t)). }
  change ((from j ∘[F i] path_push g p) ∘[F i] to k ≈[F i] u).
  etransitivity; [apply comp_assoc_sym|].
  etransitivity; [apply compose_respects; [reflexivity|symmetry; exact nat]|].
  etransitivity; [apply comp_assoc|].
  etransitivity; [apply compose_respects; [apply iso_from_to|reflexivity]|apply id_left].
Qed.

Local Lemma lifted_family_equiv {W : Category@{lo lh lh}}
  (R S : ∀ i, W ⟶ F i) (e : ∀ i, R i ≈ S i) : PiCat_Pair R ≈ PiCat_Pair S.
Proof.
  unshelve eexists.
  - intro x; refine (@Build_Isomorphism C _ _
      (fun i => to (`1 (e i) x)) (fun i => from (`1 (e i) x)) _ _).
    + intro i; exact (iso_to_from (`1 (e i) x)).
    + intro i; exact (iso_from_to (`1 (e i) x)).
  - intros x y p i; exact (`2 (e i) x y p).
Qed.

#[export] Instance Pi1_lifted_forward_Proper :
  Proper (forall_relation (fun i => @equiv _ (@homset Top@{h o} Z (X i))) ==> equiv)
    Pi1_lifted_forward.
Proof.
  intros f g e; apply lifted_family_equiv; intro i; apply projection_map_respects, e.
Qed.

Local Definition path_iso {a b : Z} (p : Path Z a b) : a ≅[D] b :=
  let j := giso (fundamental_groupoid_is_groupoid Z) p in
  @Build_Isomorphism D a b (to j) (from j) (iso_to_from j) (iso_from_to j).

Local Definition lifted_path_equiv {W : Category@{lo lh lh}} (A B : W ⟶ D)
  (v : ∀ x : W, Path Z (A x) (B x))
  (comm : ∀ x y (f : x ~{W}~> y),
    PathHomotopy (path_concat (fmap[A] f) (v y)) (path_concat (v x) (fmap[B] f))) : A ≈ B.
Proof.
  exists (fun x => path_iso (v x)); intros x y f; symmetry.
  pose (j := path_iso (v y)).
  pose (k := path_iso (v x)).
  assert (nat : to j ∘[D] fmap[A] f ≈[D] fmap[B] f ∘[D] to k) by exact (comm x y f).
  etransitivity; [apply comp_assoc_sym|].
  etransitivity; [apply compose_respects; [reflexivity|symmetry; exact nat]|].
  etransitivity; [apply comp_assoc|].
  etransitivity; [apply compose_respects; [apply iso_from_to|reflexivity]|apply id_left].
Defined.

Section Unique.
Context {W : Category@{lo lh lh}} (R : ∀ i, W ⟶ F i)
  (H : W ⟶ D)
  (e : ∀ i, projections i ◯ H ≈ R i).

Local Definition comp_iso (i : I) (w : W) : pr i (H w) ≅[F i] R i w := `1 (e i) w.

Local Definition compare_component (w : W) : Path Z (H w) (ipoint P (fun i => R i w)).
Proof using P e.
  pose (q := Pi1_family_path P (fun i => pr i (H w)) (fun i => R i w) (fun i => to (comp_iso i w))).
  refine (@Build_Path Z _ _ (path_map q) _ (path_tgt q)).
  transitivity (ipoint P (fun i => pr i (H w))); [apply path_src|].
  apply (ipoint_ext P); intro i; exact (ipoint_proj P (fun j => pr j (H w)) i).
Defined.

Local Lemma compare_component_proj (w : W) (i : I) (t : Ipt) :
  pr i (path_map (compare_component w) t) ≈ path_map (to (comp_iso i w)) t.
Proof using P e. apply (Pi1_family_path_proj P). Qed.

Local Lemma compare_component_natural {x y : W} (f : x ~{W}~> y) :
  PathHomotopy (path_concat (fmap[H] f) (compare_component y))
    (path_concat (compare_component x) (fmap[Pi1_lifted_pair R] f)).
Proof using P e.
  apply (Pi1_path_detect P); intro i.
  pose (a := path_push (pr i) (fmap[H] f)).
  pose (b := to (comp_iso i y)).
  pose (c := to (comp_iso i x)).
  pose (d := fmap[R i] f).
  pose (S := fun_equiv_to_fmap (e i) x y f).
  refine (@Build_ArrowHomotopy (X i) _ _ _ _ (ah_map S) _ _ _ _).
  - intro t; transitivity (path_map (path_concat a b) t); [exact (ah_bot S t)|].
    symmetry; apply (concat_compare_pt (pr i) (fmap[H] f) (compare_component y) a b).
    + intro z; reflexivity.
    + apply compare_component_proj.
  - intro t; transitivity (path_map (path_concat c d) t); [exact (ah_top S t)|].
    symmetry; apply (concat_compare_pt (pr i) (compare_component x) (fmap[Pi1_lifted_pair R] f) c d).
    + apply compare_component_proj.
    + apply (Pi1_family_path_proj P).
  - exact (ah_left S).
  - intro t; transitivity (R i y); [exact (ah_right S t)|symmetry; exact (ipoint_proj P (fun j => R j y) i)].
Qed.

Definition Pi1_lifted_pair_unique : H ≈ Pi1_lifted_pair R :=
  lifted_path_equiv H (Pi1_lifted_pair R) compare_component (fun _ _ f => compare_component_natural f).
End Unique.

Local Lemma lifted_component_equiv {W : Category@{lo lh lh}}
  (R : ∀ i, W ⟶ F i) (i : I) : projections i ◯ Pi1_lifted_pair R ≈ R i.
Proof using P.
  exists (fun w => point_iso i (ipoint_proj P (fun j => R j w) i)).
  intros x y f; symmetry.
  pose (j := point_iso i (ipoint_proj P (fun k => R k y) i)).
  pose (k := point_iso i (ipoint_proj P (fun k => R k x) i)).
  pose (u := path_push (pr i) (fmap[Pi1_lifted_pair R] f)).
  assert (nat : to j ∘[F i] u ≈[F i] fmap[R i] f ∘[F i] to k).
  { apply point_tracks_natural; apply (Pi1_family_path_proj P). }
  change ((from j ∘[F i] fmap[R i] f) ∘[F i] to k ≈[F i] u).
  etransitivity; [apply comp_assoc_sym|].
  etransitivity; [apply compose_respects; [reflexivity|symmetry; exact nat]|].
  etransitivity; [apply comp_assoc|].
  etransitivity; [apply compose_respects; [apply iso_from_to|reflexivity]|apply id_left].
Qed.

#[export] Instance Pi1_lifted_pair_Proper {W : Category@{lo lh lh}} :
  Proper (forall_relation (fun i => @equiv _ (@Functor_Setoid W (F i))) ==> equiv)
    (@Pi1_lifted_pair W).
Proof.
  intros R S e; apply (Pi1_lifted_pair_unique S (Pi1_lifted_pair R)); intro i.
  transitivity (R i); [apply lifted_component_equiv|apply e].
Qed.

Definition Pi1_lifted_indexed_iso : D ≅[Cat] C.
Proof using P.
  refine (@Build_Isomorphism Cat D C (Pi1_lifted_forward pr) Pi1_lifted_backward _ _).
  - change ((Pi1_lifted_forward pr) ◯ Pi1_lifted_backward ≈ Id[C]).
    unshelve eexists.
    + intro x; refine (@Build_Isomorphism C _ _
        (fun i => to (point_iso i (ipoint_proj P x i)))
        (fun i => from (point_iso i (ipoint_proj P x i))) _ _).
      * intro i; exact (iso_to_from (point_iso i (ipoint_proj P x i))).
      * intro i; exact (iso_from_to (point_iso i (ipoint_proj P x i))).
    + intros x y p i.
      pose (j := point_iso i (ipoint_proj P y i)).
      pose (k := point_iso i (ipoint_proj P x i)).
      pose (u := path_push (pr i) (Pi1_family_path P x y p)).
      assert (nat : to j ∘[F i] u ≈[F i] p i ∘[F i] to k).
      { exact (point_tracks_natural u (p i) _ _ (Pi1_family_path_proj P x y p i)). }
      change (u ≈[F i] (from j ∘[F i] p i) ∘[F i] to k).
      symmetry; etransitivity; [apply comp_assoc_sym|].
      etransitivity; [apply compose_respects; [reflexivity|symmetry; exact nat]|].
      etransitivity; [apply comp_assoc|].
      etransitivity; [apply compose_respects; [apply iso_from_to|reflexivity]|apply id_left].
  - assert (e : ∀ x : Z, ipoint P (fun i => pr i x) ≈ x).
    { intro x; apply (ipoint_ext P); intro i; exact (ipoint_proj P (fun j => pr j x) i). }
    refine (lifted_path_equiv (Pi1_lifted_backward ◯ Pi1_lifted_forward pr) Id[D]
      (fun x => equal_points_path (e x)) _).
    intros x y p; apply point_tracks_natural; intro t; apply (ipoint_ext P); intro i.
    exact (Pi1_family_path_proj P _ _ _ i t).
Defined.

End Lifted.
