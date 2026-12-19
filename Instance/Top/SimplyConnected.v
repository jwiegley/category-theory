(** Simply connected spaces and subsets (#2060).

    Hatcher, Algebraic Topology §1.1, Proposition 1.6, characterizes a
    simply connected space by a unique homotopy class of paths between every
    pair of points. Following Mathlib's SimplyConnectedSpace, the definition
    here is an equivalence of the fundamental groupoid with the terminal
    category. Both the equivalence and path homotopies are Type-valued data.
    Since [PathConnected] in this library does not require a point, every
    characterization supplies one separately; [Empty_Top] tests the boundary.

    [IsSimplyConnected] takes a setoid-respecting predicate and requires a
    member, paths wholly in it, and endpoint-relative homotopies whose entire
    square lies in it. This is the elementary subset formulation, not a
    general induced-subspace construction for arbitrary predicates. The
    existing [OpenSub] in Instance/Top/Presheaf.v handles open subsets; no
    comparison to an induced subspace is claimed here. The probe constructs
    the proper singleton subset of the indiscrete two-point space, including
    the square-containment witness.

    Homotopy equivalence invariance composes the induced fundamental-groupoid
    equivalence with the equivalence to 1, and gives the interval witness from
    its contraction. The two-point indiscrete space and the point are positive
    examples; the discrete two-point and empty spaces supply independent
    negative boundaries. No path-connected inhabited in-tree space is known
    here to have a nontrivial fundamental group, so the examples do not show
    thinness to be a genuine restriction at such a space.

    The classical real-number dependency of the interval is transitive.
    The Boolean-discrete refutation additionally inherits [sig_not_dec];
    doc/AXIOMS.md records the measured per-declaration assumptions.
*)

Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Equivalence.
Require Import Category.Structure.Groupoid.
Require Import Category.Structure.Thin.
Require Import Category.Construction.Deloop.
Require Import Category.Instance.One.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Top.
Require Import Category.Instance.Top.Interval.
Require Import Category.Instance.Top.FundamentalGroupoid.
Require Import Category.Instance.Top.FundamentalGroupoid.Functor.
Require Import Category.Instance.Top.FundamentalGroupoid.Homotopy.
Require Import Category.Instance.Top.Homotopy.
Require Import Category.Structure.Groupoid.SimplyConnected.

Definition SimplyConnected@{o h so +} (X : TopSpace@{o}) : Type :=
  EquivalenceOfCategories (Erase (FundamentalGroupoid@{h o} X) : FundamentalGroupoid@{h o} X ⟶ _1@{so h h}).

Theorem simply_connected_iff_unique_path@{o h so +} (X : TopSpace@{o}) :
  SimplyConnected@{o h so _ _ _} X ↔
  (X * (∀ a b : X, Path X a b) * (∀ a b (p q : Path X a b), PathHomotopy p q))%type.
Proof. apply point_equivalence_iff. Defined.

Theorem simply_connected_iff_paths_homotopic@{o h so +} (X : TopSpace@{o}) :
  SimplyConnected@{o h so _ _ _} X ↔ (X * PathConnected X * Thin (FundamentalGroupoid@{h o} X))%type.
Proof. apply point_equivalence_iff. Defined.

Theorem simply_connected_iff_loops_trivial@{o h so +} (X : TopSpace@{o}) :
  SimplyConnected@{o h so _ _ _} X ↔
  (X * PathConnected X * (∀ a (f : a ~{FundamentalGroupoid@{h o} X}~> a), f ≈ id))%type.
Proof.
  split.
  - intro H; destruct (point_equivalence_data H) as [[a ar] T].
    exact ((a, ar), fst (groupoid_thin_iff_loops (fundamental_groupoid_is_groupoid X)) T).
  - intros [[a ar] T]; apply point_equivalence_of_thin with (c:=a) (ar:=ar).
    exact (snd (groupoid_thin_iff_loops (fundamental_groupoid_is_groupoid X)) T).
Defined.

Definition simply_connected_point {X : TopSpace} (H : SimplyConnected X) : X :=
  fst (fst (point_equivalence_data H)).
Definition simply_connected_pathconnected {X : TopSpace} (H : SimplyConnected X) : PathConnected X :=
  snd (fst (point_equivalence_data H)).
Definition simply_connected_paths_homotopic {X : TopSpace} (H : SimplyConnected X)
  (a b : X) (p q : Path X a b) : PathHomotopy p q :=
  snd (point_equivalence_data H) a b p q.
Definition simply_connected_loops_trivial {X : TopSpace} (H : SimplyConnected X)
  (a : X) (p : Path X a a) : p ≈[FundamentalGroupoid X] id :=
  snd (point_equivalence_data H) a a p id.

Definition simply_connected_vertex_trivial {X : TopSpace} (H : SimplyConnected X)
  (a : X) (p : carrier (fundamental_group X a)) :
  p ≈ @mon_unit (fundamental_group X a) := simply_connected_loops_trivial H a p.

Definition SubsetRespects (X : TopSpace) (s : X → Type) : Type :=
  ∀ x y, x ≈ y → s x → s y.
Definition SubsetPathConnected (X : TopSpace) (s : X → Type) : Type :=
  ∀ a b, s a → s b → { p : Path X a b & ∀ t : Ipt, s (path_map p t) }.

Record IsSimplyConnected (X : TopSpace) (s : X → Type) : Type := {
  isc_respects : SubsetRespects X s;
  isc_nonempty : { a : X & s a };
  isc_paths : SubsetPathConnected X s;
  isc_homotopies : ∀ a b (p q : Path X a b),
    (∀ t : Ipt, s (path_map p t)) → (∀ t : Ipt, s (path_map q t)) →
    { H : PathHomotopy p q & ∀ z : BS_Sq, s (ah_map H z) }
}.
Arguments isc_respects {X s} _.
Arguments isc_nonempty {X s} _.
Arguments isc_paths {X s} _.
Arguments isc_homotopies {X s} _.

Definition IsSimplyConnected_nonempty {X : TopSpace} {s : X → Type} (H : IsSimplyConnected X s) := isc_nonempty H.
Definition IsSimplyConnected_isPathConnected {X : TopSpace} {s : X → Type} (H : IsSimplyConnected X s) := isc_paths H.

Theorem whole_simply_connected_iff (X : TopSpace) :
  IsSimplyConnected X (fun _ => True) ↔ SimplyConnected X.
Proof.
  split.
  - intro H; destruct (isc_nonempty H) as [a _].
    apply point_equivalence_of_thin with (c:=a).
    + intros x y; exact (`1 (isc_paths H x y I I)).
    + intros x y p q; exact (`1 (isc_homotopies H x y p q (fun _ => I) (fun _ => I))).
  - intro H; refine {| isc_respects := _; isc_nonempty := _; isc_paths := _; isc_homotopies := _ |}.
    + unfold SubsetRespects; intros; exact I.
    + exact (simply_connected_point H; I).
    + unfold SubsetPathConnected; intros a b _ _; exact (simply_connected_pathconnected H a b; fun _ => I).
    + intros a b p q _ _; exact (simply_connected_paths_homotopic H a b p q; fun _ => I).
Defined.

Theorem simply_connected_homotopy_equiv@{o h so +} {X Y : TopSpace@{o}}
  (f : X ~{Top@{h o}}~> Y) (E : HomotopyEquivalence f) :
  SimplyConnected@{o h so _ _ _} X ↔ SimplyConnected@{o h so _ _ _} Y.
Proof.
  split.
  - intro H; exact (@point_equivalence_pushforward@{o o h so _ _ _ _ _ _ _ _ _ _ _}
      (FundamentalGroupoid@{h o} X) (FundamentalGroupoid@{h o} Y)
      (Pi1_map f) (Pi1_homotopy_equivalence E) H).
  - intro H; exact (@point_equivalence_pullback@{o o h so _ _ _ _ _ _ _ _ _ _ _}
      (FundamentalGroupoid@{h o} X) (FundamentalGroupoid@{h o} Y)
      (Pi1_map f) (Pi1_homotopy_equivalence E) H).
Defined.

Definition Point_Top_simply_connected@{o h so +} :
  SimplyConnected@{o h so _ _ _} Point_Top@{o}.
Proof.
  apply (@point_equivalence_of_thin (FundamentalGroupoid@{h o} Point_Top@{o}) ttt@{o}).
  - intros [] []; exact (@const_path Point_Top@{o} ttt@{o}).
  - intros a b p q; apply pointwise_homotopic; intro t.
    destruct (path_map p t), (path_map q t); reflexivity.
Defined.

Definition contractible_simply_connected@{o h so +} {X : TopSpace@{o}}
  (E : HomotopyEquivalence (@top_one@{h o} X)) : SimplyConnected@{o h so _ _ _} X :=
  snd (simply_connected_homotopy_equiv (top_one X) E) Point_Top_simply_connected.
Definition interval_simply_connected : SimplyConnected I_Top :=
  contractible_simply_connected interval_contractible.

Definition TwoPoint_Indiscrete_simply_connected : SimplyConnected TwoPoint_Indiscrete :=
  @point_equivalence_of_thin (FundamentalGroupoid TwoPoint_Indiscrete) true TwoPoint_Indiscrete_pathconnected
    (fun a b p q => indiscrete_homotopy p q).

Theorem Bool_Discrete_not_simply_connected : SimplyConnected Bool_Discrete → False.
Proof. intro H; exact (Bool_Discrete_not_pathconnected (simply_connected_pathconnected H)). Qed.

Definition Empty_Top_pathconnected : PathConnected Empty_Top := fun x => match x with end.
Definition Empty_Top_thin : Thin (FundamentalGroupoid Empty_Top) := fun x => match x with end.
Theorem Empty_Top_not_simply_connected : SimplyConnected Empty_Top → False.
Proof. intro H; exact (simply_connected_point H). Qed.
