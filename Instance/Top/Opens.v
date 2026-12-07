Require Import Category.Lib.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Classifier.
Require Import Category.Instance.Sets.Powerset.
Require Import Category.Instance.Sets.Powerset.Universal.
Require Import Category.Instance.Proset.Limit.
Require Import Category.Instance.Powerset.
Require Import Category.Instance.Powerset.BooleanAlgebra.
Require Import Category.Instance.Powerset.Heyting.
Require Import Category.Instance.Top.Prop.
Require Import Category.Instance.Top.Interior.
Require Import Category.Structure.Lattice.
Require Import Category.Structure.HeytingAlgebra.
Require Import Category.Structure.Frame.

(** * The frame of opens

    Awodey, §6.3, Example 6.10; Fong–Spivak, (7.56)–(7.57) and
    Exercise 7.60. An open of a [PTop] is a subset with an openness
    proof. Binary meets and all joins are computed in the powerset;
    an infinite meet need not be the intersection, but is its interior.
    The frame implication is the union of all admissible opens. In
    particular negation takes the interior of the complement, not the
    complement itself. No decidability of membership is used here.

    The native powerset [Powerset_Prop_obj] needs room for [Prop] at
    the points' universe. To use a space with smaller points (including
    [Set]), [opens_space_lift] re-reads the same points, equality and
    opens at a larger level. This is the propositional topology, not
    the Type-valued category [Opens] of [Instance/Top/Closed.v]. *)
Definition opens_space_lift@{o u} (X : PTop@{o}) : PTop@{u} :=
  {| pt_carrier := Setoid_Lift@{o u} (pt_carrier X); POpen := POpen X;
     popen_respects := popen_respects X; popen_proper := popen_proper X;
     popen_union := popen_union X; popen_whole := popen_whole X;
     popen_inter := popen_inter X |}.

Section OpenSubsets.
Universe o.
Context {X : PTop@{o}}.
Local Abbreviation Subset := (carrier (Powerset_Prop_obj (pt_carrier X))).
Local Abbreviation L := (@powerset_lattice (pt_carrier X)).

Definition is_open_subset : carrier (Powerset_Prop_obj (Powerset_Prop_obj (pt_carrier X))).
Proof.
  refine (@Build_SetoidMorphism _ (is_setoid (Powerset_Prop_obj (pt_carrier X)))
    Prop (is_setoid Powerset_Prop_truth) (fun U : Subset => POpen X U) _).
  intros U V h. split; apply popen_respects; [exact h|intro x; exact (iff_sym (h x))].
Defined.

Definition POpenSets := Powerset_subset_setoid is_open_subset.
Local Abbreviation Open := (carrier POpenSets).
Definition open_members (U : Open) : Subset := projT1 U.
Definition open_is_open (U : Open) : POpen X (open_members U) := projT2 U.

(** Package a raw open predicate: its respect for equality is already a
    topology axiom, not a second obligation for each example. *)
Definition open_of_predicate (P : pt_carrier X → Prop) (h : POpen X P) : Open.
Proof.
  refine (existT _ (@Build_SetoidMorphism _ (is_setoid (pt_carrier X))
    Prop (is_setoid Powerset_Prop_truth) P _) h).
  intros x y e. split; apply (popen_proper X P h); [exact e|symmetry; exact e].
Defined.

Definition open_meet (U V : Open) : Open.
Proof.
  refine (existT _ (subset_meet (open_members U) (open_members V)) _).
  apply (popen_respects X (fun x => open_members U x /\ open_members V x)).
  - intro x. symmetry. apply subset_meet_at.
  - exact (popen_inter X _ _ (open_is_open U) (open_is_open V)).
Defined.

Definition open_union {I : Type} (f : I → Open) : Open :=
  existT _ (subset_union (fun i => open_members (f i)))
    (popen_union_indexed X I (fun i => open_members (f i)) (fun i => open_is_open (f i))).

Definition open_join (U V : Open) : Open.
Proof.
  refine (existT _ (subset_join (open_members U) (open_members V)) _).
  apply (popen_union_indexed X bool (pair_family (open_members U) (open_members V))).
  intros []; apply open_is_open.
Defined.

Definition open_top : Open.
Proof.
  refine (existT _ (@subset_top (pt_carrier X)) _).
  apply (popen_respects X (fun _ => True)); [intro x; symmetry; apply subset_top_at|apply popen_whole].
Defined.

Definition open_bot : Open.
Proof.
  refine (existT _ (@subset_bot (pt_carrier X)) _).
  apply (popen_respects X (fun _ => False)); [intro x; symmetry; apply subset_bot_at|apply popen_empty].
Defined.

Lemma open_meet_at (U V : Open) (x : pt_carrier X) :
  open_members (open_meet U V) x <-> open_members U x /\ open_members V x.
Proof. apply subset_meet_at. Qed.

Lemma open_join_at (U V : Open) (x : pt_carrier X) :
  open_members (open_join U V) x <-> open_members U x \/ open_members V x.
Proof. apply subset_join_at. Qed.

Lemma open_bot_at (x : pt_carrier X) : open_members open_bot x <-> False.
Proof. apply subset_bot_at. Qed.

Lemma open_top_at (x : pt_carrier X) : open_members open_top x <-> True.
Proof. apply subset_top_at. Qed.

Definition opens_lattice : SetoidLattice.
Proof using X.
  refine {| sl_setoid := POpenSets; sl_bot := open_bot; sl_join := open_join;
            sl_top := open_top; sl_meet := open_meet |}.
  - intros U U' h V V' k. exact (sl_join_respects L _ _ h _ _ k).
  - intros U U' h V V' k. exact (sl_meet_respects L _ _ h _ _ k).
  - intros U V W; apply (sl_join_assoc L).
  - intros U V; apply (sl_join_comm L).
  - intro U; apply (sl_join_bot_l L).
  - intros U V W; apply (sl_meet_assoc L).
  - intros U V; apply (sl_meet_comm L).
  - intro U; apply (sl_meet_top_l L).
  - intros U V; apply (sl_absorb_meet L).
  - intros U V; apply (sl_absorb_join L).
Defined.

Lemma opens_order (U V : Open) :
  lattice_le opens_lattice U V ↔ subset_le (open_members U) (open_members V).
Proof. exact (powerset_lattice_le _ _). Qed.

Definition opens_joins : LatticeJoins opens_lattice.
Proof.
  refine (@lattice_joins_of_sup opens_lattice (@open_union) _ _).
  - intros I f i. apply (snd (opens_order _ _)), (fst (subset_union_IsLUB (fun j => open_members (f j))) i).
  - intros I f U h. apply (snd (opens_order _ _)), (snd (subset_union_IsLUB (fun j => open_members (f j)))).
    intro i. exact (fst (opens_order _ _) (h i)).
Defined.

Definition Opens_Frame : Frame opens_lattice :=
  {| frame_joins := opens_joins;
     frame_distrib := fun I U f => subset_meet_union (open_members U) (fun i : I => open_members (f i)) |}.

Definition Opens_Heyting := complete_heyting_of_frame Opens_Frame.

(** The finite meet stays open. For a general family one must take the
    greatest open contained in every member. *)
Lemma opens_inf_interior {I : Type} (f : I → Open) :
  open_members (lattice_inf opens_joins f) ≈ pinterior X (subset_inter (fun i => open_members (f i))).
Proof.
  pose (S := subset_inter (fun i => open_members (f i))).
  pose (V := (existT _ (pinterior X S) (pint_open X S) : Open)).
  destruct (lattice_inf_spec opens_joins f) as [lower greatest].
  apply (lattice_le_antisym opens_lattice _ V).
  - apply (snd (opens_order _ _)). intros x hx.
    exists (open_members (lattice_inf opens_joins f)); split; [split|exact hx].
    + apply open_is_open.
    + intros y hy i. exact (fst (opens_order _ _) (lower i) y hy).
  - apply greatest. intro i. apply (snd (opens_order _ _)).
    intros x hx. exact (pint_defl X S x hx i).
Qed.

(** Membership in the union defining implication, with the inclusion
    condition expressed on points rather than as a lattice inequality. *)
Lemma opens_impl_at (U V : Open) (x : pt_carrier X) :
  open_members (hey_impl Opens_Heyting U V) x <->
  ex (fun W : Open => open_members W x /\
      ∀ y, open_members W y → open_members U y → open_members V y).
Proof.
  split.
  - intros [[W h] wx]. exists W; split; [exact wx|].
    intros y wy uy. apply (fst (opens_order _ _) h y), subset_meet_at; now split.
  - intros [W [wx h]].
    assert (hw : lattice_le opens_lattice (open_meet W U) V).
    { apply (snd (opens_order _ _)). intros y e.
      apply subset_meet_at in e as [wy uy]; exact (h y wy uy). }
    exists (W; hw); exact wx.
Qed.

Lemma opens_neg_is_interior_complement (U : Open) :
  open_members (hey_not Opens_Heyting U) ≈ pinterior X (subset_complement (open_members U)).
Proof.
  intro x; split.
  - intro h. apply opens_impl_at in h as [W [wx disjoint]].
    exists (open_members W); split; [split; [apply open_is_open|]|exact wx].
    intros y wy uy; exact (proj1 (subset_bot_at y) (disjoint y wy uy)).
  - intros [P [[hp h] px]]. apply opens_impl_at. exists (open_of_predicate P hp).
    split; [exact px|]. intros y py uy; contradiction (h y py uy).
Qed.

(** The greatest-open property also decides implication equalities
    without unfolding the join or choosing a witness for each point. *)
Lemma opens_impl_eq (U V W : Open)
  (valid : ∀ x, open_members W x → open_members U x → open_members V x)
  (greatest : ∀ R : Open, (∀ x, open_members R x → open_members U x → open_members V x) →
                          subset_le (open_members R) (open_members W)) :
  hey_impl Opens_Heyting U V ≈ W.
Proof.
  intro x; split.
  - intro hx. apply opens_impl_at in hx as [R [rx h]]. exact (greatest R h x rx).
  - intro wx. apply opens_impl_at. exists W; now split.
Qed.

(** If no nonempty open is disjoint from [U], its negation is empty. *)
Lemma opens_neg_of_dense (U : Open)
  (dense : ∀ W : Open, (∀ y, open_members W y → open_members U y → False) →
                       ∀ x, open_members W x → False) :
  hey_not Opens_Heyting U ≈ open_bot.
Proof.
  apply opens_impl_eq; [intros x hx _; exact hx|].
  intros W h x wx. exfalso. exact (dense W (fun y wy uy =>
    proj1 (open_bot_at y) (h y wy uy)) x wx).
Qed.

Lemma opens_dense_double_neg (U : Open) (h : hey_not Opens_Heyting U ≈ open_bot) :
  hey_not Opens_Heyting (hey_not Opens_Heyting U) ≈ open_top.
Proof.
  apply opens_impl_eq; [intros x _ nx; exact (proj1 (h x) nx)|].
  intros W k x wx; apply open_top_at; exact Logic.I.
Qed.

(** Exercise 7.60. In particular [top ∨ U ≈ top] uses the order;
    it is not a coproduct law of arbitrary bicartesian closed categories. *)
Lemma opens_bounds (U : Open) :
  (open_meet open_top U ≈ U) * (open_join open_top U ≈ open_top) *
  (hey_impl Opens_Heyting U open_top ≈ open_top) * (hey_impl Opens_Heyting open_top U ≈ U) *
  (open_join open_bot U ≈ U) * (open_meet open_bot U ≈ open_bot) *
  (hey_impl Opens_Heyting open_bot U ≈ open_top).
Proof.
  repeat apply pair.
  - apply (sl_meet_top_l opens_lattice).
  - apply (lattice_le_antisym opens_lattice); [apply lattice_le_top|apply lattice_join_l].
  - apply opens_impl_eq; [intros x _ _|intros R h x rx]; apply subset_top_at; exact Logic.I.
  - apply opens_impl_eq; [intros x ux _; exact ux|].
    intros R h x rx. apply (h x rx), subset_top_at; exact Logic.I.
  - apply (sl_join_bot_l opens_lattice).
  - apply (lattice_le_antisym opens_lattice); [apply lattice_meet_l|apply lattice_bot_le].
  - apply opens_impl_eq.
    + intros x _ hx. contradiction (proj1 (subset_bot_at x) hx).
    + intros R h x rx. apply subset_top_at; exact Logic.I.
Qed.
End OpenSubsets.

Arguments POpenSets X : clear implicits.
Arguments opens_lattice X : clear implicits.
Arguments Opens_Frame X : clear implicits.
Arguments Opens_Heyting X : clear implicits.
