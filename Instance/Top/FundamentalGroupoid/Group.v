(** Fundamental groups as functors (#2059).

    Hatcher, Algebraic Topology §1.1, pp. 34–37: postcomposition gives the
    induced homomorphism; based homotopic maps induce the same homomorphism,
    and a homotopy equivalence induces an isomorphism. May, Concise Course,
    Chapter 1 §4: a free homotopy changes basepoint by conjugation along its
    track. Brown, Topology and Groupoids, 6.5.12 Corollary 1 derives the
    equivalence result from the corresponding groupoid equivalence.

    [pi1_map], [pi1_pmap], the homotopy results and the chosen-path
    isomorphism retain Type-valued endpoint-relative homotopies as data.
    [Grp] instead requires a proposition-valued carrier equivalence. Only
    [pi1_Grp] truncates this relation, using [inhabited]; the comparison from
    the untruncated vertex group goes forward, not backwards. No choice of
    a homotopy out of an inhabited proposition is made.

    The interval contraction and the map from discrete to indiscrete bool
    witness the constructions; they do not exhibit a nontrivial fundamental
    group. The interval substrate uses the classical real-number axioms,
    recorded in doc/AXIOMS.md. *)

Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Equivalence.FullFaithful.
Require Import Category.Structure.Groupoid.
Require Import Category.Construction.Quotient.
Require Import Category.Construction.Deloop.
Require Import Category.Construction.Deloop.Transform.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Grp.
Require Import Category.Instance.Grp.Free.
Require Import Category.Lib.Setoid.Propositional.
Require Import Category.Instance.Top.
Require Import Category.Instance.Top.Interval.
Require Import Category.Instance.Top.FundamentalGroupoid.
Require Import Category.Instance.Top.Homotopy.
Require Import Category.Instance.Top.Monadicity.TypeValued.
Require Import Category.Instance.Top.FundamentalGroupoid.Functor.
Require Import Category.Instance.Top.FundamentalGroupoid.Homotopy.
Require Import Category.Construction.Deloop.Functors.

Definition pi1_map {X Y : TopSpace} (f : X ~{Top}~> Y) (a : X) :
  MonHom (fundamental_group X a) (fundamental_group Y (f a)) :=
  fmap_MonHom (Pi1_map f) a.

Definition path_retarget {X : TopSpace} {a b a' b' : X}
  (p : Path X a b) (ea : a ≈ a') (eb : b ≈ b') : Path X a' b'.
Proof.
  refine {| path_map := path_map p |}.
  - transitivity a; [apply path_src|exact ea].
  - transitivity b; [apply path_tgt|exact eb].
Defined.

Definition path_homotopy_retarget {X : TopSpace} {a b a' b' : X}
  {p q : Path X a b} (ea : a ≈ a') (eb : b ≈ b')
  (H : PathHomotopy p q) :
  PathHomotopy (path_retarget p ea eb) (path_retarget q ea eb).
Proof.
  refine (@Build_ArrowHomotopy X a' b' _ _ (ah_map H) (ah_bot H) (ah_top H) _ _).
  - intro s; transitivity a; [apply ah_left|exact ea].
  - intro s; transitivity b; [apply ah_right|exact eb].
Defined.

Definition pi1_pmap {X Y : PointedTop} (f : X ~{Top_pointed}~> Y) :
  MonHom (fundamental_group X (ptop_pt X)) (fundamental_group Y (ptop_pt Y)).
Proof.
  refine (@Build_MonHom (fundamental_group X (ptop_pt X)) (fundamental_group Y (ptop_pt Y))
    (fun p => path_retarget (path_push f p) (ptop_preserves f) (ptop_preserves f)) _ _ _).
  - intros p q H; apply path_homotopy_retarget; apply ah_push; exact H.
  - apply pointwise_homotopic; intro t.
    change (ptop_map f (ptop_pt X) ≈ ptop_pt Y); apply ptop_preserves.
  - intros p q; apply pointwise_homotopic.
    apply (concat_compare_pt (ptop_map f) q p); intro t; reflexivity.
Defined.

(* Retargeting changes only the endpoint proofs, not the underlying path. *)
Lemma pi1_pmap_from_map {X Y : PointedTop} (f : X ~{Top_pointed}~> Y)
  (p : Path X (ptop_pt X) (ptop_pt X)) :
  pi1_pmap f p ≈ path_retarget (pi1_map (ptop_map f) (ptop_pt X) p)
    (ptop_preserves f) (ptop_preserves f).
Proof. apply pointwise_homotopic; intro t; reflexivity. Qed.

Lemma pi1_pmap_id (X : PointedTop) (p : Path X (ptop_pt X) (ptop_pt X)) :
  pi1_pmap (@id Top_pointed X) p ≈ p.
Proof. apply pointwise_homotopic; intro t; reflexivity. Qed.

Lemma pi1_pmap_comp {X Y Z : PointedTop} (g : Y ~{Top_pointed}~> Z)
  (f : X ~{Top_pointed}~> Y) (p : Path X (ptop_pt X) (ptop_pt X)) :
  pi1_pmap (g ∘ f) p ≈ pi1_pmap g (pi1_pmap f p).
Proof. apply pointwise_homotopic; intro t; reflexivity. Qed.

Definition pi1_pmap_based_homotopy {X Y : PointedTop}
  {f g : X ~{Top_pointed}~> Y} (H : BasedHomotopy f g)
  (p : Path X (ptop_pt X) (ptop_pt X)) : pi1_pmap f p ≈ pi1_pmap g p.
Proof.
  refine (@Build_ArrowHomotopy Y (ptop_pt Y) (ptop_pt Y) _ _ (htpy_path_square (bhtpy H) p) _ _ _ _).
  - intro t; exact (htpy_zero (bhtpy H) (path_map p t)).
  - intro t; exact (htpy_one (bhtpy H) (path_map p t)).
  - intro s; transitivity (bhtpy H (ptop_pt X) s).
    + apply htpy_proper; [apply path_src|reflexivity].
    + apply bhtpy_base.
  - intro s; transitivity (bhtpy H (ptop_pt X) s).
    + apply htpy_proper; [apply path_tgt|reflexivity].
    + apply bhtpy_base.
Defined.

Definition pi1_pmap_respects {X Y : PointedTop}
  (f g : X ~{Top_pointed}~> Y) (e : f ≈ g)
  (p : Path X (ptop_pt X) (ptop_pt X)) : pi1_pmap f p ≈ pi1_pmap g p :=
  pi1_pmap_based_homotopy (based_const e) p.

Lemma pi1_map_id {X : TopSpace} (a : X) (p : Path X a a) :
  pi1_map (@id Top X) a p ≈ p.
Proof. apply fmap_MonHom_id. Qed.

Lemma pi1_map_comp {X Y Z : TopSpace} (g : Y ~{Top}~> Z) (f : X ~{Top}~> Y)
  (a : X) (p : Path X a a) :
  pi1_map (g ∘ f) a p ≈ pi1_map g (f a) (pi1_map f a p).
Proof. apply pointwise_homotopic; intro t; reflexivity. Qed.

Definition pi1_map_homotopy {X Y : TopSpace} {f g : X ~{Top}~> Y}
  (H : Homotopy f g) (a : X) (p : Path X a a) :
  conjugation (fundamental_groupoid_is_groupoid Y) (htpy_track H a) (pi1_map f a p) ≈ pi1_map g a p :=
  fmap_MonHom_natural (fundamental_groupoid_is_groupoid Y) (Pi1_map f) (Pi1_map g) (Pi1_homotopy H) a p.

Definition pi1_map_equivalence {X Y : TopSpace} {f : X ~{Top}~> Y}
  (E : HomotopyEquivalence f) (a : X) : MonIso (fundamental_group X a) (fundamental_group Y (f a)) :=
  fmap_MonIso (Pi1_map f) (Equivalence_Full (Pi1_homotopy_equivalence E))
    (Equivalence_Faithful (Pi1_homotopy_equivalence E)) a.

Definition fundamental_group_path_iso {X : TopSpace} {a b : X} (p : Path X a b) :
  MonIso (fundamental_group X a) (fundamental_group X b) :=
  conjugation_iso (fundamental_groupoid_is_groupoid X) p.

Lemma fundamental_group_path_iso_natural {X Y : TopSpace} (f : X ~{Top}~> Y)
  {a b : X} (p : Path X a b) (q : Path X a a) :
  pi1_map f b (moniso_to (fundamental_group_path_iso p) q) ≈
  moniso_to (fundamental_group_path_iso (path_push f p)) (pi1_map f a q).
Proof. exact (fmap_conjugation (Pi1_map f) (fundamental_groupoid_is_groupoid X)
  (fundamental_groupoid_is_groupoid Y) p q). Qed.

Lemma fundamental_group_inclusion_natural {X Y : TopSpace} (f : X ~{Top}~> Y) (a : X) :
  Pi1_map f ◯ fundamental_group_inclusion a ≈
  fundamental_group_inclusion (f a) ◯ Deloop_map (pi1_map f a).
Proof.
  exists (fun _ => iso_id).
  intros [] [] p.
  change (path_push f p ≈[FundamentalGroupoid Y] ((@id (FundamentalGroupoid Y) (f a)) ∘[FundamentalGroupoid Y] path_push f p) ∘[FundamentalGroupoid Y] (@id (FundamentalGroupoid Y) (f a))).
  rewrite id_left, id_right; reflexivity.
Qed.

Definition pi1_rel (X : PointedTop) (p q : Path X (ptop_pt X) (ptop_pt X)) : Prop :=
  inhabited (PathHomotopy p q).

Definition pi1_setoid (X : PointedTop) : Setoid (Path X (ptop_pt X) (ptop_pt X)).
Proof.
  refine {| equiv := pi1_rel X |}.
  constructor.
  - intro p; constructor; exact (ah_refl (ptop_pt X) (ptop_pt X) (path_map p) (path_src p) (path_tgt p)).
  - intros p q [h]; constructor; exact (ah_sym h).
  - intros p q r [h] [h']; constructor; exact (ah_trans h h').
Defined.

Definition pi1_carrier (X : PointedTop) : SetoidObject :=
  {| carrier := Path X (ptop_pt X) (ptop_pt X); is_setoid := pi1_setoid X |}.

Definition pi1_Grp (X : PointedTop) : Category.Instance.Grp.GrpObject.
Proof.
  refine {| grp_setoid := pi1_carrier X;
            grp_unit := const_path (ptop_pt X);
            grp_mul := fun p q => path_concat q p;
            Category.Instance.Grp.grp_inv := @path_rev X (ptop_pt X) (ptop_pt X) |}.
  - intros p p' hp q q' hq.
    change (pi1_rel X p p') in hp; change (pi1_rel X q q') in hq.
    change (pi1_rel X (path_concat q p) (path_concat q' p')).
    destruct hp as [h]; destruct hq as [h']; constructor; apply path_concat_respects; assumption.
  - intros p q r; constructor; exact (@comp_assoc_sym (FundamentalGroupoid X) (ptop_pt X) (ptop_pt X) (ptop_pt X) (ptop_pt X) p q r).
  - intro p; constructor; exact (@id_left (FundamentalGroupoid X) (ptop_pt X) (ptop_pt X) p).
  - intro p; constructor; exact (ginv_left (fundamental_groupoid_is_groupoid X) p).
  - refine (PropEquiv_of_relation (pi1_rel X) _ _); intros p q h; exact h.
Defined.

Definition pi1_Grp_map {X Y : PointedTop} (f : X ~{Top_pointed}~> Y) :
  GrpHom (pi1_Grp X) (pi1_Grp Y).
Proof.
  unshelve refine (@Build_GrpHom (pi1_Grp X) (pi1_Grp Y)
    (@Build_SetoidMorphism (pi1_carrier X) (pi1_setoid X) (pi1_carrier Y) (pi1_setoid Y) (pi1_pmap f) _) _ _).
  - intros p q h; change (pi1_rel X p q) in h; change (pi1_rel Y (pi1_pmap f p) (pi1_pmap f q)).
    destruct h as [h]; constructor; exact (mon_map_respects (pi1_pmap f) _ _ h).
  - constructor; exact (mon_map_unit (pi1_pmap f)).
  - intros p q; constructor; exact (mon_map_op (pi1_pmap f) p q).
Defined.

Definition Pi1_pointed : Top_pointed ⟶ Grp.
Proof.
  refine (@Build_Functor Top_pointed Grp pi1_Grp (fun X Y f => pi1_Grp_map f) _ _ _).
  - intros X Y f g e p; constructor; exact (pi1_pmap_respects f g e p).
  - intros X p; constructor; exact (pi1_pmap_id X p).
  - intros X Y Z g f p; constructor; exact (pi1_pmap_comp g f p).
Defined.

Definition Pi1_hpointed : Toph_pointed ⟶ Grp :=
  @QuotientLift Top_pointed based_homotopic based_homotopy_congruence Grp Pi1_pointed
    (fun _ _ _ _ H p => inhabits (pi1_pmap_based_homotopy H p)).

Definition pi1_trunc_comparison (X : PointedTop) :
  MonHom (fundamental_group X (ptop_pt X)) (grp_deloop_monoid (pi1_Grp X)).
Proof.
  refine (@Build_MonHom (fundamental_group X (ptop_pt X)) (grp_deloop_monoid (pi1_Grp X)) (fun p => p) _ _ _).
  - intros p q H; constructor; exact H.
  - constructor; exact (ah_refl _ _ _ (path_src (const_path (ptop_pt X))) (path_tgt (const_path (ptop_pt X)))).
  - intros p q; constructor; exact (ah_refl _ _ _ (path_src (path_concat q p)) (path_tgt (path_concat q p))).
Defined.

Lemma Pi1_hpointed_factors : Pi1_hpointed ◯ Toph_pointed_Proj ≈ Pi1_pointed.
Proof.
  exists (fun X => @iso_id Grp (pi1_Grp X)).
  intros X Y f.
  change (fmap[Pi1_hpointed] (fmap[Toph_pointed_Proj] f) ≈[Grp]
    ((@id Grp (pi1_Grp Y) ∘[Grp] fmap[Pi1_pointed] f) ∘[Grp] @id Grp (pi1_Grp X))).
  rewrite id_left, id_right; unfold Pi1_hpointed, Toph_pointed_Proj; rewrite QuotientLift_proj; reflexivity.
Qed.

Example interval_induced_agree (p : Path I_pointed (ptop_pt I_pointed) (ptop_pt I_pointed)) :
  pi1_pmap I_pt_id p ≈ pi1_pmap I_pt_const p :=
  pi1_pmap_based_homotopy interval_based_contraction p.

Example interval_based_maps_differ : (I_pt_id ≈ I_pt_const) → False := I_pt_id_not_const.

Definition bool_true_pi1_map : MonHom (fundamental_group Bool_Discrete true)
  (fundamental_group TwoPoint_Indiscrete true) := pi1_map top_bool_to_indisc true.
Definition bool_false_pi1_map : MonHom (fundamental_group Bool_Discrete false)
  (fundamental_group TwoPoint_Indiscrete false) := pi1_map top_bool_to_indisc false.

Definition interval_pi1_equivalence (a : I_Top) :
  MonIso (fundamental_group I_Top a) (fundamental_group Point_Top (top_one I_Top a)) :=
  pi1_map_equivalence interval_contractible a.

#[export] Instance path_retarget_respects {X : TopSpace} {a b a' b' : X}
  (ea : a ≈ a') (eb : b ≈ b') :
  Proper (@equiv _ (Path_Setoid a b) ==> @equiv _ (Path_Setoid a' b'))
    (fun p => path_retarget p ea eb) :=
  fun _ _ H => path_homotopy_retarget ea eb H.

#[export] Instance pi1_map_respects_loop {X Y : TopSpace} (f : X ~{Top}~> Y) (a : X) :
  Proper (@equiv _ (Path_Setoid a a) ==> @equiv _ (Path_Setoid (f a) (f a)))
    (pi1_map f a) := mon_map_respects (pi1_map f a).

#[export] Instance pi1_pmap_respects_loop {X Y : PointedTop} (f : X ~{Top_pointed}~> Y) :
  Proper (@equiv _ (Path_Setoid (ptop_pt X) (ptop_pt X)) ==>
          @equiv _ (Path_Setoid (ptop_pt Y) (ptop_pt Y)))
    (pi1_pmap f) := mon_map_respects (pi1_pmap f).

#[export] Instance pi1_pmap_respects_map {X Y : PointedTop}
  (p : Path X (ptop_pt X) (ptop_pt X)) :
  Proper (@equiv _ (@PointedMap_Setoid X Y) ==> @equiv _ (Path_Setoid (ptop_pt Y) (ptop_pt Y)))
    (fun f => pi1_pmap f p) := fun f g e => pi1_pmap_respects f g e p.
