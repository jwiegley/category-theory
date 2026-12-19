(** Regression probes for the fundamental-group functor (#2059). *)
Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Structure.Groupoid.
Require Import Category.Construction.Deloop.
Require Import Category.Construction.Deloop.Functors.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Grp.
Require Import Category.Instance.Fun.
Require Import Category.Instance.Top.
Require Import Category.Instance.Top.Interval.
Require Import Category.Instance.Top.Homotopy.
Require Import Category.Instance.Top.FundamentalGroupoid.
Require Import Category.Instance.Top.FundamentalGroupoid.Functor.
Require Import Category.Instance.Top.FundamentalGroupoid.Homotopy.
Require Import Category.Instance.Top.FundamentalGroupoid.Group.

Section Induced.
Context {X Y : PointedTop} (f g : X ~{Top_pointed}~> Y).
Context (p q : Path X (ptop_pt X) (ptop_pt X)).

Example loop_map_proper : p ≈[FundamentalGroupoid X] q →
  pi1_pmap f p ≈[FundamentalGroupoid Y] pi1_pmap f q.
Proof. intro H; exact (mon_map_respects (pi1_pmap f) p q H). Qed.

Example map_proper : f ≈ g → pi1_pmap f p ≈[FundamentalGroupoid Y] pi1_pmap g p.
Proof. intro H; exact (pi1_pmap_respects f g H p). Qed.

Example based_invariant (H : BasedHomotopy f g) :
  pi1_pmap f p ≈[FundamentalGroupoid Y] pi1_pmap g p :=
  pi1_pmap_based_homotopy H p.

Example functor_action (H : f ≈ g) :
  fmap[Pi1_pointed] f ≈[Grp] fmap[Pi1_pointed] g.
Proof. apply fmap_respects; exact H. Qed.

(* Read back the actual functor action and forward comparison at their
   truncated setoids, rather than only checking their types. *)
Example functor_action_readback :
  @equiv _ (pi1_setoid Y) (fmap[Pi1_pointed] f p) (pi1_pmap f p).
Proof. reflexivity. Qed.

Example comparison_readback :
  @equiv _ (pi1_setoid X) (pi1_trunc_comparison X p) p.
Proof. reflexivity. Qed.

Example forward_truncation (h : PathHomotopy p q) :
  @equiv _ (pi1_setoid X) (pi1_trunc_comparison X p) (pi1_trunc_comparison X q).
Proof. exact (mon_map_respects (pi1_trunc_comparison X) p q h). Qed.
End Induced.

Section GeneralNaturalIso.
Context {C D : Category} (F G : C ⟶ D) (e : F ≅[Fun] G) (x : C) (a : x ~{C}~> x).
(* No groupoid assumption on D. *)
Example natural_iso_any_target :
  (to (`1 (iso_equiv e) x) ∘ fmap_MonHom F x a) ∘
    from (`1 (iso_equiv e) x) ≈ fmap_MonHom G x a := fmap_MonHom_nat_iso F G e x a.
End GeneralNaturalIso.

Section NonGroupoidTarget.
Context {C : Category} (F G : C ⟶ Deloop Nat_Plus)
        (e : F ≅[Fun] G) (x : C) (a : x ~{C}~> x).
Example natural_iso_non_groupoid_target :
  (to (`1 (iso_equiv e) x) ∘ fmap_MonHom F x a) ∘
    from (`1 (iso_equiv e) x) ≈ fmap_MonHom G x a := fmap_MonHom_nat_iso F G e x a.
End NonGroupoidTarget.
Example target_not_a_groupoid : IsGroupoid (Deloop Nat_Plus) → False := deloop_nat_not_groupoid.

Section Unbased.
Context {X Y : TopSpace} (f g : X ~{Top}~> Y) (H : Homotopy f g) (a b : X).
Context (p : Path X a a) (r : Path X a b).

Example track_conjugates :
  conjugation (fundamental_groupoid_is_groupoid Y) (htpy_track H a) (pi1_map f a p)
  ≈[FundamentalGroupoid Y] pi1_map g a p := pi1_map_homotopy H a p.

Example chosen_path_natural :
  pi1_map f b (moniso_to (fundamental_group_path_iso r) p) ≈[FundamentalGroupoid Y]
  moniso_to (fundamental_group_path_iso (path_push f r)) (pi1_map f a p) :=
  fundamental_group_path_iso_natural f r p.

Example isomorphism_has_induced_forward (E : HomotopyEquivalence f) :
  moniso_to (pi1_map_equivalence E a) p ≈[FundamentalGroupoid Y] pi1_map f a p.
Proof. reflexivity. Qed.
End Unbased.

Example interval_witness (p : Path I_pointed (ptop_pt I_pointed) (ptop_pt I_pointed)) :
  pi1_pmap I_pt_id p ≈[FundamentalGroupoid I_pointed] pi1_pmap I_pt_const p :=
  interval_induced_agree p.

Definition indiscrete_chosen_path_iso :
  MonIso (fundamental_group TwoPoint_Indiscrete true)
         (fundamental_group TwoPoint_Indiscrete false) :=
  fundamental_group_path_iso (indiscrete_path true false).

Check bool_true_pi1_map.
Check bool_false_pi1_map.
Check interval_pi1_equivalence.
Check Pi1_hpointed_factors.

(* These ascriptions keep Top's point universe below its hom universe and
   Grp's object universe strictly above that hom universe. *)
Section Universes.
  Universes o h c d.
  Constraint o < h.
  Constraint h < c.
  Constraint h < d.
  Check (Pi1_pointed : Top_pointed@{h o} ⟶ Grp@{c h}).
  Check (Pi1_hpointed : Toph_pointed@{h d o o h} ⟶ Grp@{c h}).
End Universes.

(* Basepoint preservation is setoid equality, not Leibniz equality. *)
Definition coarse_bool : SetoidObject.
Proof.
  refine {| carrier := bool; is_setoid := {| equiv := fun _ _ => unit |} |}.
  constructor; red; intros; exact tt.
Defined.
Definition coarse_top := Indiscrete_Top coarse_bool.
Definition coarse_false : PointedTop := {| ptop_space := coarse_top; ptop_pt := false |}.
Definition coarse_true : PointedTop := {| ptop_space := coarse_top; ptop_pt := true |}.
Definition coarse_repoint : coarse_false ~{Top_pointed}~> coarse_true.
Proof.
  exact (@Build_PointedMap coarse_false coarse_true (@id Top coarse_top) tt).
Defined.
Example coarse_points_distinct : false = true → False.
Proof. discriminate. Qed.
Example retargets_equivalent_distinct_points
  (p : Path coarse_false (ptop_pt coarse_false) (ptop_pt coarse_false)) :
  Path coarse_true (ptop_pt coarse_true) (ptop_pt coarse_true) := pi1_pmap coarse_repoint p.

Example coarse_retarget_map_readback
  (p : Path coarse_false (ptop_pt coarse_false) (ptop_pt coarse_false)) :
  path_map (pi1_pmap coarse_repoint p) ≈[Top] path_map p.
Proof. reflexivity. Qed.
