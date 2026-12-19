(** Products of fundamental groupoids (#2058; Mathlib, FundamentalGroupoid/Product).

    Work over designated products, not a [Cartesian Top] instance. Pair
    points, paths and homotopies by mediating from [Point_Top], [I_Top]
    and [Sq_Top]. The projection equations hold up to point equivalence,
    so the inverse laws in [Cat] use [equal_points_iso], not strict equality.
    The binary case specializes the indexed proof to two legs. Its forward
    map is the fork of [Cat_Cartesian]; the inverse pairs paths by [fork'].
    The sup-metric square gives an unconditional example in [Top]. *)

Require Import Stdlib.Reals.Rdefinitions.
Require Import Stdlib.Reals.Raxioms.
Require Import Stdlib.Reals.RIneq.
Require Import Stdlib.Reals.Rbasic_fun.
Require Import Stdlib.micromega.Lra.
Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Construction.Product.
Require Import Category.Construction.Product.Indexed.
Require Import Category.Structure.Cartesian.
Require Import Category.Structure.Limit.Product.
Require Import Category.Structure.Limit.FromProducts.
Require Import Category.Instance.Cat.
Require Import Category.Instance.Cat.Cartesian.
Require Import Category.Instance.Grpd.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Top.
Require Import Category.Instance.Top.Interval.
Require Import Category.Instance.Top.FundamentalGroupoid.
Require Import Category.Instance.Top.FundamentalGroupoid.Functor.
Require Import Category.Instance.Top.Homotopy.

Open Scope R_scope.

(** The sup-metric product of two ball spaces is a designated product
    in [Top]. Its pairing continuity uses a union indexed by points of
    the inverse image, not by the potentially larger type of all opens. *)
Section BallProducts.
Context (A B : BallSpace).
Local Abbreviation P := (BallTop (BS_prod A B)).

Definition ball_prod_left : P ~{Top}~> BallTop A.
Proof.
  unshelve refine (@Build_ContinuousMorphism P (BallTop A)
    (@Build_SetoidMorphism (top_carrier P) _ (top_carrier (BallTop A)) _ (@bs_fst A B) _) _).
  - intros x y e; exact (fst e).
  - apply (lipschitz_continuous (BS_prod A B) A _ 1 Rlt_0_1).
    intros x y. change (bdist (bs_fst x) (bs_fst y) <= 1 * BSprod_dist A B x y).
    rewrite Rmult_1_l; apply Rmax_l.
Defined.

Definition ball_prod_right : P ~{Top}~> BallTop B.
Proof.
  unshelve refine (@Build_ContinuousMorphism P (BallTop B)
    (@Build_SetoidMorphism (top_carrier P) _ (top_carrier (BallTop B)) _ (@bs_snd A B) _) _).
  - intros x y e; exact (snd e).
  - apply (lipschitz_continuous (BS_prod A B) B _ 1 Rlt_0_1).
    intros x y. change (bdist (bs_snd x) (bs_snd y) <= 1 * BSprod_dist A B x y).
    rewrite Rmult_1_l; apply Rmax_r.
Defined.

Definition ball_prod_pair {X : TopSpace} (f : X ~{Top}~> BallTop A)
  (g : X ~{Top}~> BallTop B) : X ~{Top}~> P.
Proof.
  unshelve refine (@Build_ContinuousMorphism X P
    (@Build_SetoidMorphism (top_carrier X) _ (top_carrier P) _ (fun x => mkP (f x) (g x)) _) _).
  - intros x y e; exact (proper_morphism f x y e, proper_morphism g x y e).
  - intros U HU; change (ball_open (BS_prod A B) U) in HU.
    pose (I := {x : X & U (mkP (f x) (g x))}).
    pose (d := fun i : I => HU (mkP (f (`1 i)) (g (`1 i))) (`2 i)).
    pose (B1 := fun (i : I) a => bdist (f (`1 i)) a < `1 (d i)).
    pose (B2 := fun (i : I) b => bdist (g (`1 i)) b < `1 (d i)).
    refine (open_respects X (fun x => { i : I & (B1 i (f x) ∧ B2 i (g x))%type }) _ _ _).
    + intro x; split.
      * intros [i [h1 h2]]. apply (snd (`2 (d i))).
        change (Rmax (bdist (f (`1 i)) (f x)) (bdist (g (`1 i)) (g x)) < `1 (d i)).
        apply Rmax_lub_lt; assumption.
      * intro hx; exists (existT _ x hx); split; unfold B1, B2; cbn [projT1];
          rewrite bdist_zero by reflexivity; apply (fst (`2 (d (existT _ x hx)))).
    + apply open_union; intro i.
      apply open_inter; [apply continuity, ball_open_ball | apply continuity, ball_open_ball].
Defined.

#[export] Instance ball_prod_pair_respects {X : TopSpace} :
  Proper (equiv ==> equiv ==> equiv) (@ball_prod_pair X).
Proof. intros f f' e g g' e' x; exact (e x, e' x). Qed.

Definition BallTop_product : @IsCartesianProduct Top (BallTop A) (BallTop B) P.
Proof.
  refine (@Build_IsCartesianProduct Top (BallTop A) (BallTop B) P (@ball_prod_pair) ball_prod_left ball_prod_right (@ball_prod_pair_respects) _).
  intros X f g h; split.
    + intro e; split; intro x; [exact (fst (e x))|exact (snd (e x))].
    + intros [e1 e2] x; exact (e1 x, e2 x).
Defined.
End BallProducts.

#[export] Instance Sq_Top_product : @IsCartesianProduct Top I_Top I_Top Sq_Top := BallTop_product BS_I BS_I.

Close Scope R_scope.

Section Indexed.
Context {I : Type} {X : I → TopSpace} {Z : TopSpace}
  {pr : ∀ i, Z ~{Top}~> X i} (P : @IsIndexedProduct Top I X Z pr).

(** The legs detect point equality by testing the universal property on
    arrows from the one-point space. No underlying-set product is assumed. *)
Lemma ipoint_ext (a b : Z) : (∀ i, pr i a ≈ pr i b) → a ≈ b.
Proof using P.
  intro e.
  exact (pe_iprod_ext P (top_point Z a) (top_point Z b) (fun i _ => e i) ttt).
Qed.

Definition ipoint (x : ∀ i, X i) : Z :=
  unique_obj (iprod_desc P (c:=Point_Top) (fun i => top_point (X i) (x i))) ttt.

Lemma ipoint_proj (x : ∀ i, X i) (i : I) : pr i (ipoint x) ≈ x i.
Proof using P.
  exact (unique_property (iprod_desc P (c:=Point_Top) (fun j => top_point (X j) (x j))) i ttt).
Qed.

#[export] Instance ipoint_respects :
  Proper (forall_relation (fun i => @equiv _ (is_setoid (top_carrier (X i)))) ==> equiv) ipoint.
Proof using P.
  intros x y e; apply ipoint_ext; intro i.
  transitivity (x i); [apply ipoint_proj|].
  transitivity (y i); [exact (e i)|symmetry; apply ipoint_proj].
Qed.

End Indexed.

Section Families.
Context {I : Type} {X : I → TopSpace} {Z : TopSpace}
  {pr : ∀ i, Z ~{Top}~> X i} (P : @IsIndexedProduct Top I X Z pr).

(** Pair a family of paths directly in Top. No size bound on the family
    is imposed by the designated product. *)
Definition Pi1_family_path (x y : ∀ i, X i) (p : ∀ i, Path (X i) (x i) (y i)) :
  Path Z (ipoint P x) (ipoint P y).
Proof using P.
  pose (d := iprod_desc P (c:=I_Top) (fun i => path_map (p i))).
  refine (@Build_Path Z _ _ (unique_obj d) _ _).
  - apply (ipoint_ext P); intro i.
    transitivity (path_map (p i) I_zero); [exact (unique_property d i I_zero)|].
    transitivity (x i); [apply path_src|symmetry; apply ipoint_proj].
  - apply (ipoint_ext P); intro i.
    transitivity (path_map (p i) I_one); [exact (unique_property d i I_one)|].
    transitivity (y i); [apply path_tgt|symmetry; apply ipoint_proj].
Defined.

Lemma Pi1_family_path_proj (x y : ∀ i, X i) (p : ∀ i, Path (X i) (x i) (y i)) (i : I) (t : Ipt) :
  pr i (path_map (Pi1_family_path x y p) t) ≈ path_map (p i) t.
Proof using P.
  exact (unique_property (iprod_desc P (c:=I_Top) (fun j => path_map (p j))) i t).
Qed.

Lemma Pi1_family_path_respects (x y : ∀ i, X i) (p q : ∀ i, Path (X i) (x i) (y i))
  (e : ∀ i, PathHomotopy (p i) (q i)) : PathHomotopy (Pi1_family_path x y p) (Pi1_family_path x y q).
Proof using P.
  pose (d := iprod_desc P (c:=Sq_Top) (fun i => ah_map (e i))).
  refine (@Build_ArrowHomotopy Z _ _ _ _ (unique_obj d) _ _ _ _).
  - intro t; apply (ipoint_ext P); intro i.
    transitivity (ah_map (e i) (sq_pt t I_zero)); [exact (unique_property d i _)|].
    transitivity (path_map (p i) t); [apply ah_bot|symmetry; apply Pi1_family_path_proj].
  - intro t; apply (ipoint_ext P); intro i.
    transitivity (ah_map (e i) (sq_pt t I_one)); [exact (unique_property d i _)|].
    transitivity (path_map (q i) t); [apply ah_top|symmetry; apply Pi1_family_path_proj].
  - intro s; apply (ipoint_ext P); intro i.
    transitivity (ah_map (e i) (sq_pt I_zero s)); [exact (unique_property d i _)|].
    transitivity (x i); [apply ah_left|symmetry; apply ipoint_proj].
  - intro s; apply (ipoint_ext P); intro i.
    transitivity (ah_map (e i) (sq_pt I_one s)); [exact (unique_property d i _)|].
    transitivity (y i); [apply ah_right|symmetry; apply ipoint_proj].
Qed.

#[export] Instance Pi1_family_path_Proper (x y : ∀ i, X i) :
  Proper (forall_relation (fun i => @equiv _ (Path_Setoid (x i) (y i))) ==>
    @equiv _ (Path_Setoid (ipoint P x) (ipoint P y))) (Pi1_family_path x y) :=
  Pi1_family_path_respects x y.

(** Identity and composition for the family pairing, at the path level.
    Functor wrappers at different universe levels reuse these proofs. *)
Lemma Pi1_family_path_id (x : ∀ i, X i) :
  PathHomotopy (Pi1_family_path x x (fun i => const_path (x i))) (const_path (ipoint P x)).
Proof using P.
  apply pointwise_homotopic; intro t; apply (ipoint_ext P); intro i.
  transitivity (x i); [exact (Pi1_family_path_proj x x _ i t)|symmetry; exact (ipoint_proj P x i)].
Qed.

Lemma Pi1_family_path_comp (x y z : ∀ i, X i)
  (p : ∀ i, Path (X i) (x i) (y i)) (q : ∀ i, Path (X i) (y i) (z i)) :
  PathHomotopy (Pi1_family_path x z (fun i => path_concat (p i) (q i)))
    (path_concat (Pi1_family_path x y p) (Pi1_family_path y z q)).
Proof using P.
  apply pointwise_homotopic; intro t; apply (ipoint_ext P); intro i.
  transitivity (path_map (path_concat (p i) (q i)) t);
    [exact (Pi1_family_path_proj x z _ i t)|].
  symmetry; exact (concat_compare_pt (pr i) _ _ _ _
    (Pi1_family_path_proj x y p i) (Pi1_family_path_proj y z q i) t).
Qed.

End Families.

Section IndexedPair.
Context {I : Type} {X : I → TopSpace} {Z : TopSpace}
  {pr : ∀ i, Z ~{Top}~> X i} (P : @IsIndexedProduct Top I X Z pr).

Local Abbreviation F := (fun i => FundamentalGroupoid (X i)).
Local Abbreviation C := (PiCat F).
Local Abbreviation D := (FundamentalGroupoid Z).

Definition ipath {x y : C} (p : x ~{C}~> y) : Path Z (ipoint P x) (ipoint P y) :=
  Pi1_family_path P x y p.

Definition ipath_proj {x y : C} (p : x ~{C}~> y) (i : I) (t : Ipt) :
  pr i (path_map (ipath p) t) ≈ path_map (p i) t := Pi1_family_path_proj P x y p i t.

#[export] Instance ipath_respects {x y : C} :
  Proper (equiv ==> @equiv _ (Path_Setoid (ipoint P x) (ipoint P y))) (@ipath x y) :=
  fun p q e => Pi1_family_path_respects P x y p q e.

Definition Pi1_indexed_pair : C ⟶ D.
Proof using P.
  refine (@Build_Functor C D (ipoint P) (@ipath) (fun x y => @ipath_respects x y) _ _).
  - intro x; exact (Pi1_family_path_id P x).
  - intros x y z q p; exact (Pi1_family_path_comp P x y z p q).
Defined.

Definition Pi1_indexed_comparison : D ⟶ C := PiCat_Pair (fun i => Pi1_map (pr i)).

Definition Pi1_indexed_iso : D ≅[Cat] C.
Proof using P.
  refine (@Build_Isomorphism Cat D C Pi1_indexed_comparison Pi1_indexed_pair _ _).
  - change (Pi1_indexed_comparison ◯ Pi1_indexed_pair ≈ Id[C]).
    unshelve eexists.
    + intro x; refine (@Build_Isomorphism C _ _
        (fun i => to (equal_points_iso (ipoint_proj P x i)))
        (fun i => from (equal_points_iso (ipoint_proj P x i))) _ _).
      * intro i; exact (iso_to_from (equal_points_iso (ipoint_proj P x i))).
      * intro i; exact (iso_from_to (equal_points_iso (ipoint_proj P x i))).
    + intros x y p i.
      pose (j := equal_points_iso (ipoint_proj P y i)).
      pose (k := equal_points_iso (ipoint_proj P x i)).
      pose (u := path_push (pr i) (ipath p)).
      assert (nat : to j ∘[F i] u ≈[F i] p i ∘[F i] to k).
      { exact (point_tracks_natural u (p i) _ _ (ipath_proj p i)). }
      change (u ≈[F i] (from j ∘[F i] p i) ∘[F i] to k).
      symmetry; etransitivity; [apply comp_assoc_sym|].
      etransitivity; [apply compose_respects; [reflexivity|symmetry; exact nat]|].
      etransitivity; [apply comp_assoc|].
      etransitivity; [apply compose_respects; [apply iso_from_to|reflexivity]|apply id_left].
  - assert (e : ∀ x : Z, ipoint P (fun i => pr i x) ≈ x).
    { intro x; apply (ipoint_ext P); intro i; apply (ipoint_proj P). }
    refine (path_natural_equiv (Pi1_indexed_pair ◯ Pi1_indexed_comparison) Id[D]
      (fun x => equal_points_path (e x)) _).
    intros a b p; apply point_tracks_natural; intro t; apply (ipoint_ext P); intro i.
    exact (ipath_proj (fmap[Pi1_indexed_comparison] p) i t).
Defined.
End IndexedPair.

Section Unbounded.
Context {I : Type} {X : I → TopSpace} {Z : TopSpace}
  {pr : ∀ i, Z ~{Top}~> X i} (P : @IsIndexedProduct Top I X Z pr).

Definition Pi1_family_pair {W : Category} (R : ∀ i, W ⟶ FundamentalGroupoid (X i)) :
  W ⟶ FundamentalGroupoid Z.
Proof using P.
  refine (@Build_Functor W (FundamentalGroupoid Z)
    (fun w => ipoint P (fun i => R i w))
    (fun a b p => Pi1_family_path P (fun i => R i a) (fun i => R i b) (fun i => fmap[R i] p)) _ _ _).
  - intros a b p q e; apply (Pi1_family_path_respects P); intro i; exact (@fmap_respects W _ (R i) a b p q e).
  - intro x.
    change (@equiv _ (Path_Setoid (ipoint P (fun i => R i x)) (ipoint P (fun i => R i x)))
      (Pi1_family_path P _ _ (fun i => fmap[R i] (@id W x))) (const_path (ipoint P (fun i => R i x)))).
    transitivity (Pi1_family_path P (fun i => R i x) (fun i => R i x) (fun i => const_path (R i x))).
    + apply (Pi1_family_path_respects P); intro i; exact (@fmap_id W _ (R i) x).
    + apply Pi1_family_path_id.
  - intros x y z q p.
    change (@equiv _ (Path_Setoid (ipoint P (fun i => R i x)) (ipoint P (fun i => R i z)))
      (Pi1_family_path P _ _ (fun i => fmap[R i] (q ∘[W] p)))
      (path_concat (Pi1_family_path P _ _ (fun i => fmap[R i] p)) (Pi1_family_path P _ _ (fun i => fmap[R i] q)))).
    transitivity (Pi1_family_path P (fun i => R i x) (fun i => R i z)
      (fun i => path_concat (fmap[R i] p) (fmap[R i] q))).
    + apply (Pi1_family_path_respects P); intro i; exact (@fmap_comp W _ (R i) _ _ _ q p).
    + apply Pi1_family_path_comp.
Defined.

Lemma Pi1_path_detect {a b : Z} (p q : Path Z a b)
  (e : ∀ i, PathHomotopy (path_push (pr i) p) (path_push (pr i) q)) :
  PathHomotopy p q.
Proof using P.
  pose (d := iprod_desc P (c:=Sq_Top) (fun i => ah_map (e i))).
  refine (@Build_ArrowHomotopy Z a b _ _ (unique_obj d) _ _ _ _).
  - intro t; apply (ipoint_ext P); intro i.
    transitivity (ah_map (e i) (sq_pt t I_zero)); [exact (unique_property d i _)|exact (ah_bot (e i) t)].
  - intro t; apply (ipoint_ext P); intro i.
    transitivity (ah_map (e i) (sq_pt t I_one)); [exact (unique_property d i _)|exact (ah_top (e i) t)].
  - intro t; apply (ipoint_ext P); intro i.
    transitivity (ah_map (e i) (sq_pt I_zero t)); [exact (unique_property d i _)|exact (ah_left (e i) t)].
  - intro t; apply (ipoint_ext P); intro i.
    transitivity (ah_map (e i) (sq_pt I_one t)); [exact (unique_property d i _)|exact (ah_right (e i) t)].
Qed.

(** A family of naturality squares descends through jointly monic product
    projections. The endpoints of component paths need only be equivalent
    to projections of the paired endpoints. *)
Lemma Pi1_path_natural {a b c d : Z} (p : Path Z a b) (q : Path Z c d)
  (v : Path Z a c) (w : Path Z b d) (x y : ∀ i, X i)
  (u : ∀ i, Path (X i) (pr i a) (x i))
  (z : ∀ i, Path (X i) (pr i b) (y i))
  (r : ∀ i, Path (X i) (x i) (y i))
  (ev : ∀ i t, pr i (path_map v t) ≈ path_map (u i) t)
  (ew : ∀ i t, pr i (path_map w t) ≈ path_map (z i) t)
  (eq : ∀ i t, pr i (path_map q t) ≈ path_map (r i) t)
  (ey : ∀ i, pr i d ≈ y i)
  (S : ∀ i, PathHomotopy (path_concat (path_push (pr i) p) (z i))
                         (path_concat (u i) (r i))) :
  PathHomotopy (path_concat p w) (path_concat v q).
Proof using P.
  apply Pi1_path_detect; intro i.
  refine (@Build_ArrowHomotopy (X i) _ _ _ _ (ah_map (S i)) _ _ _ _).
  - intro t; transitivity (path_map (path_concat (path_push (pr i) p) (z i)) t);
      [exact (ah_bot (S i) t)|].
    symmetry; apply (concat_compare_pt (pr i) p w (path_push (pr i) p) (z i)).
    + intro t0; reflexivity.
    + exact (ew i).
  - intro t; transitivity (path_map (path_concat (u i) (r i)) t);
      [exact (ah_top (S i) t)|].
    symmetry; apply (concat_compare_pt (pr i) v q (u i) (r i)).
    + exact (ev i).
    + exact (eq i).
  - exact (ah_left (S i)).
  - intro t; transitivity (y i); [exact (ah_right (S i) t)|symmetry; apply ey].
Qed.

Lemma Pi1_family_pair_proj {W : Category} (R : ∀ i, W ⟶ FundamentalGroupoid (X i)) (i : I) :
  Pi1_map (pr i) ◯ Pi1_family_pair R ≈ R i.
Proof using P.
  refine (path_natural_equiv (Pi1_map (pr i) ◯ Pi1_family_pair R) (R i) (fun w => equal_points_path (ipoint_proj P (fun j => R j w) i)) _).
  intros x y f; apply point_tracks_natural.
  exact (Pi1_family_path_proj P _ _ _ i).
Qed.


(** Turn a family of paths out of the product projections into a path
    from the original point. This shares the endpoint adjustment between
    ordinary and universe-lifted functor uniqueness. *)
Definition Pi1_family_extend (a : Z) (y : ∀ i, X i)
  (u : ∀ i, Path (X i) (pr i a) (y i)) : Path Z a (ipoint P y).
Proof using P.
  pose (q := Pi1_family_path P (fun i => pr i a) y u).
  refine (@Build_Path Z _ _ (path_map q) _ (path_tgt q)).
  transitivity (ipoint P (fun i => pr i a)); [apply path_src|].
  apply (ipoint_ext P); intro i; exact (ipoint_proj P (fun j => pr j a) i).
Defined.

Lemma Pi1_family_extend_proj (a : Z) (y : ∀ i, X i)
  (u : ∀ i, Path (X i) (pr i a) (y i)) (i : I) (t : Ipt) :
  pr i (path_map (Pi1_family_extend a y u) t) ≈ path_map (u i) t.
Proof using P. apply (Pi1_family_path_proj P). Qed.

#[export] Instance Pi1_family_extend_Proper (a : Z) (y : ∀ i, X i) :
  Proper (forall_relation (fun i => @equiv _ (Path_Setoid (pr i a) (y i))) ==>
    @equiv _ (Path_Setoid a (ipoint P y))) (Pi1_family_extend a y).
Proof using P.
  intros u v e.
  pose (H := Pi1_family_path_respects P (fun i => pr i a) y u v e).
  refine (@Build_ArrowHomotopy Z a (ipoint P y) _ _ (ah_map H) _ _ _ _).
  - exact (ah_bot H).
  - exact (ah_top H).
  - intro t; transitivity (ipoint P (fun i => pr i a)); [exact (ah_left H t)|].
    apply (ipoint_ext P); intro i; exact (ipoint_proj P (fun j => pr j a) i).
  - exact (ah_right H).
Qed.

Section Unique.
Context {W : Category} (R : ∀ i, W ⟶ FundamentalGroupoid (X i))
  (H : W ⟶ FundamentalGroupoid Z)
  (e : ∀ i, Pi1_map (pr i) ◯ H ≈ R i).

Local Definition comp_iso (i : I) (w : W) : pr i (H w) ≅[FundamentalGroupoid (X i)] R i w := `1 (e i) w.

Local Definition compare_component (w : W) : Path Z (H w) (ipoint P (fun i => R i w)) :=
  Pi1_family_extend (H w) (fun i => R i w) (fun i => to (comp_iso i w)).

Local Lemma compare_component_proj (w : W) (i : I) (t : Ipt) :
  pr i (path_map (compare_component w) t) ≈ path_map (to (comp_iso i w)) t.
Proof using P e. apply Pi1_family_extend_proj. Qed.

Local Lemma compare_component_natural {x y : W} (f : x ~{W}~> y) :
  PathHomotopy (path_concat (fmap[H] f) (compare_component y))
    (path_concat (compare_component x) (fmap[Pi1_family_pair R] f)).
Proof using P e.
  refine (Pi1_path_natural (fmap[H] f) (fmap[Pi1_family_pair R] f)
    (compare_component x) (compare_component y) (fun i => R i x) (fun i => R i y)
    (fun i => to (comp_iso i x)) (fun i => to (comp_iso i y))
    (fun i => fmap[R i] f) _ _ _ _ _).
  - exact (fun i => compare_component_proj x i).
  - exact (fun i => compare_component_proj y i).
  - exact (fun i => Pi1_family_path_proj P _ _ _ i).
  - intro i; exact (ipoint_proj P (fun j => R j y) i).
  - intro i; exact (fun_equiv_to_fmap (e i) x y f).
Qed.

Definition Pi1_family_pair_unique : H ≈ Pi1_family_pair R :=
  path_natural_equiv H (Pi1_family_pair R) compare_component (fun _ _ f => compare_component_natural f).
End Unique.

#[export] Instance Pi1_family_pair_Proper {W : Category} :
  Proper (forall_relation (fun i => @equiv _ (@Functor_Setoid W (FundamentalGroupoid (X i)))) ==> equiv)
    (@Pi1_family_pair W).
Proof.
  intros R S e; apply (Pi1_family_pair_unique S (Pi1_family_pair R)); intro i.
  transitivity (R i); [apply Pi1_family_pair_proj|apply e].
Qed.

(** Unlike the unlifted [Pi1_indexed_iso], this universal property does
    not constrain the index universe: pair each family of points, paths and
    endpoint-relative homotopies directly through the Top product. *)
Definition Pi1_indexed_product :
  @IsIndexedProduct Grpd I (fun i => Pi1 (X i)) (Pi1 Z) (fun i => fmap[Pi1] (pr i)).
Proof using P.
  constructor; intros W R.
  exists (Pi1_family_pair (fun i => `1 (R i)); Logic.I).
  - intro i; exact (Pi1_family_pair_proj (fun j => `1 (R j)) i).
  - intros H e.
    symmetry; exact (Pi1_family_pair_unique (fun i => `1 (R i)) (`1 H) e).
Defined.
End Unbounded.

(** The index must fit the product's object and hom universes. For this
    helper the factor hom-level bound is [i <= h]. The unlifted caller
    uses the path hom level; the large-index caller uses the raised one. *)
Lemma Pi1_pair_equiv@{i o h +} {I : Type@{i}} {F : I → Category@{o h h}} {W : Category@{o h h}}
  (R S : ∀ i, W ⟶ F i) (e : ∀ i, R i ≈ S i) : PiCat_Pair R ≈ PiCat_Pair S.
Proof.
  unshelve eexists.
  - intro x; refine (@Build_Isomorphism (PiCat F) _ _
      (fun i => to (`1 (e i) x)) (fun i => from (`1 (e i) x)) _ _).
    + intro i; exact (iso_to_from (`1 (e i) x)).
    + intro i; exact (iso_from_to (`1 (e i) x)).
  - intros x y p i; exact (`2 (e i) x y p).
Qed.

#[export] Instance Pi1_indexed_comparison_respects {I : Type} {X : I → TopSpace} {Z : TopSpace} :
  Proper (forall_relation (fun i => @equiv _ (@homset Top Z (X i))) ==> equiv)
    (@Pi1_indexed_comparison I X Z).
Proof. intros f g e; apply Pi1_pair_equiv; intro i; exact (Pi1_map_respects _ _ (e i)). Qed.

Section Universal.
Context {I : Type} {X : I → TopSpace} {Z : TopSpace}
  {pr : ∀ i, Z ~{Top}~> X i} (P : @IsIndexedProduct Top I X Z pr).
Local Abbreviation F := (fun i => FundamentalGroupoid (X i)).
Local Abbreviation D := (FundamentalGroupoid Z).

(** The same direct construction gives the indexed universal property in
    Cat without requiring the family to fit in the object universe of PiCat. *)
Definition Pi1_indexed_product_cat :
  @IsIndexedProduct Cat I F D (fun i => Pi1_map (pr i)).
Proof using P.
  constructor; intros W R.
  exists (Pi1_family_pair P R).
  - intro i; exact (Pi1_family_pair_proj P R i).
  - intros H e; symmetry; exact (Pi1_family_pair_unique P R H e).
Defined.
End Universal.

(** A designated binary product has the same data as a product over
    [bool]. No chosen products for the ambient category are needed. *)
Section Binary.
Context {C : Category} {X Y Z : C} (P : @IsCartesianProduct C X Y Z).
Local Abbreviation l := (@exl' C X Y Z P).
Local Abbreviation r := (@exr' C X Y Z P).
Local Abbreviation pair := (@fork' C X Y Z P).

Local Definition two_spaces (b : bool) : C := if b then X else Y.
Local Definition two_legs (b : bool) : Z ~> two_spaces b :=
  match b return Z ~> two_spaces b with true => l | false => r end.

Local Definition binary_indexed : IsIndexedProduct two_spaces Z two_legs.
Proof using P.
  constructor; intros W R.
  exists (pair (R true) (R false)).
  - pose (e := fst (@ump_product C X Y Z P W (R true) (R false) _)
                  (reflexivity (pair (R true) (R false)))).
    intros [|]; [exact (fst e)|exact (snd e)].
  - intros H e; symmetry; exact (snd (@ump_product C X Y Z P W _ _ H) (e true, e false)).
Defined.

Context (K : @Cartesian C).
Local Definition binary_comparison : Z ≅ (@product_obj C K X Y).
Proof using P K.
  pose (f := @fork C K Z X Y l r).
  pose (g := pair (@exl C K X Y) (@exr C K X Y)).
  refine (@Build_Isomorphism C _ _ f g _ _).
  - pose (e := fst (@ump_product C X Y Z P _ _ _ g) (reflexivity g)).
    transitivity (@fork C K _ _ _ (@exl C K X Y) (@exr C K X Y)).
    + apply (snd (ump_products _ _ _)); split; rewrite comp_assoc; unfold f.
      * rewrite exl_fork; exact (fst e).
      * rewrite exr_fork; exact (snd e).
    + symmetry; apply (snd (ump_products _ _ _)); split; apply id_right.
  - pose (e := fst (@ump_product C X Y Z P _ _ _ g) (reflexivity g)).
    transitivity (pair l r).
    + apply (snd (@ump_product C X Y Z P Z _ _ _)); split; rewrite comp_assoc.
      * etransitivity; [apply compose_respects; [exact (fst e)|reflexivity]|apply exl_fork].
      * etransitivity; [apply compose_respects; [exact (snd e)|reflexivity]|apply exr_fork].
    + symmetry; apply (snd (@ump_product C X Y Z P Z _ _ _)); split; apply id_right.
Defined.
End Binary.

Local Definition indexed_binary {C : Category} {X : bool → C} {Z : C}
  {p : ∀ i, Z ~> X i} (P : IsIndexedProduct X Z p) :
  @IsCartesianProduct C (X true) (X false) Z.
Proof.
  pose (legs := fun (W : C) (f : W ~> X true) (g : W ~> X false) (b : bool) =>
    match b return W ~> X b with true => f | false => g end).
  pose (d := fun W f g => iprod_desc P (legs W f g)).
  refine (@Build_IsCartesianProduct C _ _ _ (fun W f g => unique_obj (d W f g))
    (p true) (p false) _ _).
  - intros W f f' ef g g' eg; apply uniqueness; intros [|].
    + transitivity f'; [exact (unique_property (d W f' g') true)|symmetry; exact ef].
    + transitivity g'; [exact (unique_property (d W f' g') false)|symmetry; exact eg].
  - intros W f g H; split.
    + intro e; split; etransitivity; try (apply compose_respects; [reflexivity|exact e]).
      * exact (unique_property (d W f g) true).
      * exact (unique_property (d W f g) false).
    + intros [ef eg]; symmetry; apply uniqueness; intros [|]; [exact ef|exact eg].
Defined.

Section BinaryPi1.
Context {X Y Z : TopSpace} (P : @IsCartesianProduct Top X Y Z).

Definition Pi1_product : @IsCartesianProduct Grpd (Pi1 X) (Pi1 Y) (Pi1 Z) :=
  indexed_binary (Pi1_indexed_product (binary_indexed P)).

Definition Pi1_product_iso : FundamentalGroupoid Z ≅[Cat]
  (FundamentalGroupoid X ∏ FundamentalGroupoid Y) :=
  binary_comparison (indexed_binary (Pi1_indexed_product_cat (binary_indexed P))) Cat_Cartesian.
End BinaryPi1.

Definition Pi1_square_iso : FundamentalGroupoid Sq_Top ≅[Cat]
  (FundamentalGroupoid I_Top ∏ FundamentalGroupoid I_Top) :=
  Pi1_product_iso Sq_Top_product.
