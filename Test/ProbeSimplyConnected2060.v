(** Regression probes for simply connected spaces and subsets (#2060). *)
Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Equivalence.
Require Import Category.Structure.Thin.
Require Import Category.Construction.Deloop.
Require Import Category.Structure.Groupoid.
Require Import Category.Structure.Groupoid.Connected.
Require Import Category.Instance.One.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Top.
Require Import Category.Instance.Top.Interval.
Require Import Category.Instance.Top.FundamentalGroupoid.
Require Import Category.Instance.Top.Homotopy.
Require Import Category.Structure.Groupoid.SimplyConnected.
Require Import Category.Instance.Top.SimplyConnected.

Section CategoryUniverse.
  Universes o h so.
  Variable C : Category@{o h h}.
  Check (point_equivalence_iff C :
    EquivalenceOfCategories (Erase C : C ⟶ _1@{so h h}) ↔
    (C * (∀ x y : C, x ~> y) * Thin C)%type).
End CategoryUniverse.

Section CategoryUniverseObjectsHigh.
  Universes o h so.
  Constraint h < o.
  Constraint h < so.
  Variable C : Category@{o h h}.
  Check (point_equivalence_iff C :
    EquivalenceOfCategories (Erase C : C ⟶ _1@{so h h}) ↔
    (C * (∀ x y : C, x ~> y) * Thin C)%type).
End CategoryUniverseObjectsHigh.

Section CategoryUniverseHomsHigh.
  Universes o h so.
  Constraint o < h.
  Constraint so < h.
  Variable C : Category@{o h h}.
  Check (point_equivalence_iff C :
    EquivalenceOfCategories (Erase C : C ⟶ _1@{so h h}) ↔
    (C * (∀ x y : C, x ~> y) * Thin C)%type).
End CategoryUniverseHomsHigh.

Section TransportUniverses.
  Universes oc od h so.
  Variables C : Category@{oc h h}.
  Variables D : Category@{od h h}.
  Variable F : C ⟶ D.
  Variable E : EquivalenceOfCategories F.
  Check (point_equivalence_pullback F E :
    EquivalenceOfCategories (Erase D : D ⟶ _1@{so h h}) →
    EquivalenceOfCategories (Erase C : C ⟶ _1@{so h h})).
  Check (point_equivalence_pushforward F E :
    EquivalenceOfCategories (Erase C : C ⟶ _1@{so h h}) →
    EquivalenceOfCategories (Erase D : D ⟶ _1@{so h h})).
End TransportUniverses.

(* Distinct source and terminal-object levels in both orders: these expose
   an accidental [oc = so] identification in the transport construction. *)
Section TransportTargetHigh.
  Universes oc od h so.
  Constraint oc < so.
  Variables C : Category@{oc h h}.
  Variables D : Category@{od h h}.
  Variable F : C ⟶ D.
  Variable E : EquivalenceOfCategories F.
  Check (point_equivalence_pullback F E :
    EquivalenceOfCategories (Erase D : D ⟶ _1@{so h h}) →
    EquivalenceOfCategories (Erase C : C ⟶ _1@{so h h})).
End TransportTargetHigh.

Section TransportTargetLow.
  Universes oc od h so.
  Constraint so < oc.
  Variables C : Category@{oc h h}.
  Variables D : Category@{od h h}.
  Variable F : C ⟶ D.
  Variable E : EquivalenceOfCategories F.
  Check (point_equivalence_pullback F E :
    EquivalenceOfCategories (Erase D : D ⟶ _1@{so h h}) →
    EquivalenceOfCategories (Erase C : C ⟶ _1@{so h h})).
End TransportTargetLow.

Definition singleton_true (b : TwoPoint_Indiscrete) : Type := b = true.
Definition singleton_true_simply_connected : IsSimplyConnected TwoPoint_Indiscrete singleton_true.
Proof.
  refine (@Build_IsSimplyConnected TwoPoint_Indiscrete singleton_true _ (true; eq_refl) _ _).
  - unfold SubsetRespects, singleton_true; intros x y e H; rewrite <- e; exact H.
  - unfold SubsetPathConnected, singleton_true; intros a b Ha Hb; subst a b.
    refine (@const_path TwoPoint_Indiscrete true; _); intro t; reflexivity.
  - intros a b p q Hp Hq.
    assert (E : ∀ t : Ipt, path_map p t ≈ path_map q t).
    { intro t; unfold singleton_true in Hp, Hq; rewrite (Hp t), (Hq t); reflexivity. }
    refine (pointwise_homotopic p q E; _).
    intro z; exact (Hp (Sq_first z)).
Defined.

Example singleton_excludes_false : singleton_true false → False.
Proof. discriminate. Qed.

Example singleton_square_stays_inside (a b : TwoPoint_Indiscrete)
  (p q : Path TwoPoint_Indiscrete a b)
  (hp : ∀ t : Ipt, singleton_true (path_map p t))
  (hq : ∀ t : Ipt, singleton_true (path_map q t)) :
  ∀ z : BS_Sq, singleton_true (ah_map (`1 (isc_homotopies singleton_true_simply_connected a b p q hp hq)) z) :=
  `2 (isc_homotopies singleton_true_simply_connected a b p q hp hq).

Section SpaceUniverses.
  Universes o h so.
  Constraint o < h.
  Variables X Y : TopSpace@{o}.
  Variable f : X ~{Top@{h o}}~> Y.
  Variable E : HomotopyEquivalence f.
  Check (simply_connected_homotopy_equiv f E :
    SimplyConnected@{o h so _ _ _} X ↔ SimplyConnected@{o h so _ _ _} Y).
  Check (Point_Top_simply_connected : SimplyConnected@{o h so _ _ _} Point_Top@{o}).
  Check (contractible_simply_connected :
    HomotopyEquivalence (@top_one@{h o} X) → SimplyConnected@{o h so _ _ _} X).
End SpaceUniverses.

Section SpaceUniverseLargeTarget.
  Universes o h so.
  Constraint o < h.
  Constraint h < so.
  Variables X Y : TopSpace@{o}.
  Variable f : X ~{Top@{h o}}~> Y.
  Variable E : HomotopyEquivalence f.
  Check (simply_connected_homotopy_equiv f E :
    SimplyConnected@{o h so _ _ _} X ↔ SimplyConnected@{o h so _ _ _} Y).
End SpaceUniverseLargeTarget.

Section SpaceUniverseSmallTarget.
  Universes o h so.
  Constraint o < h.
  Constraint so < h.
  Variables X Y : TopSpace@{o}.
  Variable f : X ~{Top@{h o}}~> Y.
  Variable E : HomotopyEquivalence f.
  Check (simply_connected_homotopy_equiv f E :
    SimplyConnected@{o h so _ _ _} X ↔ SimplyConnected@{o h so _ _ _} Y).
End SpaceUniverseSmallTarget.

Example empty_weak_clauses_and_refutation :
  PathConnected Empty_Top * Thin (FundamentalGroupoid Empty_Top) * (SimplyConnected Empty_Top → False) :=
  ((Empty_Top_pathconnected, Empty_Top_thin), Empty_Top_not_simply_connected).
Example bool_loops_do_not_imply_connected :
  (∀ a (p : Path Bool_Discrete a a), p ≈[FundamentalGroupoid Bool_Discrete] id) *
  (SimplyConnected Bool_Discrete → False) :=
  (Bool_Discrete_loops_trivial, Bool_Discrete_not_simply_connected).
Example wide_connected_not_thin : Connected Bool_Wide * (Thin Bool_Wide → False) :=
  (Bool_Wide_Connected, Bool_Wide_not_thin).

Example wide_connected_but_not_point_equivalent :
  Connected Bool_Wide * (EquivalenceOfCategories (Erase Bool_Wide) → False) :=
  (Bool_Wide_Connected, Bool_Wide_not_point_equivalent).

Definition whole_indiscrete_subset : IsSimplyConnected TwoPoint_Indiscrete (fun _ => True) :=
  snd (whole_simply_connected_iff TwoPoint_Indiscrete) TwoPoint_Indiscrete_simply_connected.
Definition whole_indiscrete_round : SimplyConnected TwoPoint_Indiscrete :=
  fst (whole_simply_connected_iff TwoPoint_Indiscrete) whole_indiscrete_subset.

Example arbitrary_paths_agree (a b : TwoPoint_Indiscrete)
  (p q : Path TwoPoint_Indiscrete a b) : PathHomotopy p q :=
  simply_connected_paths_homotopic TwoPoint_Indiscrete_simply_connected a b p q.

Example vertex_group_is_trivial (a : TwoPoint_Indiscrete)
  (p : carrier (fundamental_group TwoPoint_Indiscrete a)) :
  p ≈ @mon_unit (fundamental_group TwoPoint_Indiscrete a) :=
  simply_connected_vertex_trivial TwoPoint_Indiscrete_simply_connected a p.

Definition interval_from_contractibility : SimplyConnected I_Top :=
  contractible_simply_connected interval_contractible.
