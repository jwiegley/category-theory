(** The fundamental groupoid functor (#2058; Mathlib, FundamentalGroupoid/Basic).

    [Top] compares maps pointwise in the target setoid. Such maps need not
    send a point to literally the same object. The constant paths between
    equivalent points are the components of a natural isomorphism, precisely
    the equality required by [Grpd] as a full subcategory of [Cat].
    [Pi1_point] computes the point; [Pi1_bool_not_equivalence] distinguishes
    two topologies on the same underlying setoid. See doc/AXIOMS.md for the
    extra classical assumption in this last test of connectedness. *)

Require Import Stdlib.Reals.Rdefinitions.
Require Import Stdlib.Reals.Raxioms.
Require Import Stdlib.Reals.RIneq.
Require Import Stdlib.Reals.Rbasic_fun.
Require Import Stdlib.micromega.Lra.
Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Structure.Groupoid.
Require Import Category.Instance.Grpd.
Require Import Category.Instance.Cat.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Top.
Require Import Category.Instance.Top.Interval.
Require Import Category.Instance.Top.FundamentalGroupoid.

Require Import Category.Structure.Terminal.
Require Import Category.Instance.One.
Require Import Category.Functor.Diagonal.
Require Import Category.Theory.Equivalence.
Require Import Category.Theory.Equivalence.FullFaithful.
Require Import Category.Structure.Groupoid.Connected.
Require Import Category.Instance.Top.Monadicity.TypeValued.

Open Scope R_scope.

(** Postcompose the paths and their endpoint-relative homotopies. *)
Definition path_push {X Y : TopSpace} (f : X ~{Top}~> Y)
  {a b : X} (p : Path X a b) : Path Y (f a) (f b) :=
  {| path_map := f ∘[Top] path_map p;
     path_src := proper_morphism f _ _ (path_src p);
     path_tgt := proper_morphism f _ _ (path_tgt p) |}.

Definition ah_push {X Y : TopSpace} (f : X ~{Top}~> Y)
  {a b : X} {p q : I_Top ~{Top}~> X} (H : ArrowHomotopy a b p q) :
  ArrowHomotopy (f a) (f b) (f ∘[Top] p) (f ∘[Top] q) :=
  @Build_ArrowHomotopy Y (f a) (f b) (f ∘[Top] p) (f ∘[Top] q)
    (f ∘[Top] ah_map H)
    (fun t => proper_morphism f _ _ (ah_bot H t))
    (fun t => proper_morphism f _ _ (ah_top H t))
    (fun s => proper_morphism f _ _ (ah_left H s))
    (fun s => proper_morphism f _ _ (ah_right H s)).

Lemma path_push_const {X Y : TopSpace} (f : X ~{Top}~> Y) (a : X) :
  PathHomotopy (path_push f (const_path a)) (const_path (f a)).
Proof. apply pointwise_homotopic; intro t; reflexivity. Qed.

Lemma path_push_rev {X Y : TopSpace} (f : X ~{Top}~> Y)
  {a b : X} (p : Path X a b) :
  PathHomotopy (path_push f (path_rev p)) (path_rev (path_push f p)).
Proof. apply pointwise_homotopic; intro t; reflexivity. Qed.

(** Comparing two concatenations pointwise does not require their midpoint
    to be literally the same object. This matters in [Pi1_map_respects]. *)
Lemma concat_compare_pt {X Y : TopSpace} (f : X ~{Top}~> Y)
  {a b c : X} {a' b' c' : Y}
  (p : Path X a b) (q : Path X b c) (p' : Path Y a' b') (q' : Path Y b' c')
  (ep : ∀ t, f (path_map p t) ≈ path_map p' t)
  (eq : ∀ t, f (path_map q t) ≈ path_map q' t) :
  ∀ t, f (path_map (path_concat p q) t) ≈ path_map (path_concat p' q') t.
Proof.
  intro t.
  destruct (Rle_dec (ival t) (1/2)) as [le|gt].
  - assert (e : ival (I_dbl t) = 2 * ival t) by (rewrite I_dbl_eval, Rmin_left; lra).
    transitivity (f (path_map p (I_dbl t))); [apply proper_morphism, path_concat_first; assumption|].
    transitivity (path_map p' (I_dbl t)); [apply ep|].
    symmetry; apply path_concat_first; assumption.
  - assert (ge : 1/2 <= ival t) by lra.
    assert (e : ival (I_dbl' t) = 2 * ival t - 1) by (rewrite I_dbl'_eval, Rmax_left; lra).
    transitivity (f (path_map q (I_dbl' t))); [apply proper_morphism, path_concat_second; assumption|].
    transitivity (path_map q' (I_dbl' t)); [apply eq|].
    symmetry; apply path_concat_second; assumption.
Qed.

Lemma path_push_concat {X Y : TopSpace} (f : X ~{Top}~> Y)
  {a b c : X} (p : Path X a b) (q : Path X b c) :
  PathHomotopy (path_push f (path_concat p q)) (path_concat (path_push f p) (path_push f q)).
Proof. apply pointwise_homotopic; apply (concat_compare_pt f p q); intro t; reflexivity. Qed.

#[export] Instance path_push_respects {X Y : TopSpace} (f : X ~{Top}~> Y) (a b : X) :
  Proper (@equiv _ (Path_Setoid a b) ==> @equiv _ (Path_Setoid (f a) (f b)))
    (@path_push X Y f a b) := fun _ _ H => ah_push f H.

Definition Pi1_map {X Y : TopSpace} (f : X ~{Top}~> Y) :
  FundamentalGroupoid X ⟶ FundamentalGroupoid Y :=
  @Build_Functor (FundamentalGroupoid X) (FundamentalGroupoid Y)
    (fun x => f x) (@path_push X Y f) (path_push_respects f)
    (path_push_const f) (fun _ _ _ q p => path_push_concat f p q).

Lemma point_tracks_natural {Y : TopSpace} {a b a' b' : Y}
  (p : Path Y a b) (q : Path Y a' b') (ea : a ≈ a') (eb : b ≈ b')
  (e : ∀ t, path_map p t ≈ path_map q t) :
  PathHomotopy (path_concat p (equal_points_path eb)) (path_concat (equal_points_path ea) q).
Proof.
  assert (endp : path_map p I_one ≈ b').
  { transitivity b; [apply path_tgt|exact eb]. }
  pose (u := @Build_Path Y a b' (path_map p) (path_src p) endp).
  change (@equiv _ (@Path_Setoid Y a b')
    (path_concat p (equal_points_path eb))
    (path_concat (equal_points_path ea) q)).
  transitivity (path_concat u (const_path b')).
  - apply pointwise_homotopic; apply (concat_compare_pt (@id Top Y) _ _ _ _); intro t.
    + reflexivity.
    + exact eb.
  - transitivity u; [exact (unit_right_homotopy u)|].
    symmetry; transitivity (path_concat (const_path a) u).
    + apply pointwise_homotopic; apply (concat_compare_pt (@id Top Y) _ _ _ _); intro t.
      * reflexivity.
      * symmetry; exact (e t).
    + exact (unit_left_homotopy u).
Qed.

(** A family of paths with commuting squares exhibits an equivalence of
    functors. Keep the family transparent for evaluation of components. *)
Definition path_natural_equiv {C : Category} {Y : TopSpace}
  (F G : C ⟶ FundamentalGroupoid Y) (h : ∀ x : C, Path Y (F x) (G x))
  (comm : ∀ a b (p : a ~{C}~> b),
    PathHomotopy (path_concat (fmap[F] p) (h b)) (path_concat (h a) (fmap[G] p))) :
  F ≈ G.
Proof.
  exists (fun x => giso (fundamental_groupoid_is_groupoid Y) (h x)).
  intros a b p; symmetry.
  pose (j := giso (fundamental_groupoid_is_groupoid Y) (h b)).
  pose (i := giso (fundamental_groupoid_is_groupoid Y) (h a)).
  assert (nat : to j ∘ fmap[F] p ≈ fmap[G] p ∘ to i) by exact (comm a b p).
  etransitivity; [apply comp_assoc_sym|].
  etransitivity.
  - apply compose_respects; [reflexivity|symmetry; exact nat].
  - etransitivity; [apply comp_assoc|].
    etransitivity; [apply compose_respects; [apply iso_from_to|reflexivity]|apply id_left].
Defined.

Definition Pi1_map_respects {X Y : TopSpace} (f g : X ~{Top}~> Y) (e : f ≈ g) :
  Pi1_map f ≈ Pi1_map g :=
  path_natural_equiv (Pi1_map f) (Pi1_map g) (fun x => equal_points_path (e x))
    (fun a b p => point_tracks_natural (path_push f p) (path_push g p) (e a) (e b)
      (fun t => e (path_map p t))).

Lemma Pi1_map_id (X : TopSpace) : Pi1_map (@id Top X) ≈ Id[FundamentalGroupoid X].
Proof.
  exists (fun x => @iso_id (FundamentalGroupoid X) x).
  intros a b p.
  change (@path_push X X (@id Top X) a b p ≈[FundamentalGroupoid X]
    ((@id (FundamentalGroupoid X) b ∘[FundamentalGroupoid X] p) ∘[FundamentalGroupoid X]
      @id (FundamentalGroupoid X) a)).
  rewrite id_left, id_right; apply pointwise_homotopic; intro t; reflexivity.
Qed.

Lemma Pi1_map_comp {X Y Z : TopSpace} (g : Y ~{Top}~> Z) (f : X ~{Top}~> Y) :
  Pi1_map (g ∘[Top] f) ≈ Pi1_map g ◯ Pi1_map f.
Proof.
  exists (fun x => @iso_id (FundamentalGroupoid Z) (g (f x))).
  intros a b p.
  pose (C := FundamentalGroupoid Z).
  change (path_push (g ∘[Top] f) p ≈[C]
    ((@id C (g (f b)) ∘[C] path_push g (path_push f p)) ∘[C] @id C (g (f a)))).
  rewrite id_left, id_right; apply pointwise_homotopic; intro t; reflexivity.
Qed.

#[export] Instance Pi1_map_Proper {X Y : TopSpace} :
  Proper (equiv ==> equiv) (@Pi1_map X Y) := Pi1_map_respects.

Definition Pi1 : Top ⟶ Grpd :=
  @Build_Functor Top Grpd
    (fun X => (FundamentalGroupoid X; fundamental_groupoid_is_groupoid X))
    (fun _ _ f => (Pi1_map f; I)) (fun _ _ => Pi1_map_respects)
    Pi1_map_id (fun _ _ _ g f => Pi1_map_comp g f).

Definition Pi1_Cat : Top ⟶ Cat := Grpd_Incl ◯ Pi1.

(** [Point] from Theory/Shapes.v fixes the source hom universe to Set;
    [Diagonal] supplies the constant functor at the common hom level of [Cat]. *)
Definition Pi1_point : FundamentalGroupoid Point_Top ≅[Cat] _1.
Proof.
  pose (C := FundamentalGroupoid Point_Top).
  refine (@Build_Isomorphism Cat C _1 (Erase C) (@Diagonal C _1 ttt) _ _).
  - apply (@one_unique Cat Cat_Terminal).
  - assert (e : ∀ x : Point_Top, @equiv _ (is_setoid (top_carrier Point_Top)) ttt x).
    { intros []; reflexivity. }
    refine (@path_natural_equiv C Point_Top (@Diagonal C _1 ttt ◯ Erase C) Id[C]
      (fun x => equal_points_path (e x)) _).
    intros a b p; apply pointwise_homotopic; intro t; apply top_one_unique.
Defined.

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
