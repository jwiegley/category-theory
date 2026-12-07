Require Import Stdlib.QArith.QArith Stdlib.micromega.Lqa.
Require Import Stdlib.Reals.Cauchy.ConstructiveCauchyReals.
Require Import Category.Lib.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Powerset.
Require Import Category.Instance.Powerset.
Require Import Category.Instance.Powerset.BooleanAlgebra.
Require Import Category.Instance.Powerset.Closed.
Require Import Category.Instance.Powerset.Heyting.
Require Import Category.Instance.Top.Prop.
Require Import Category.Instance.Top.Circle.
Require Import Category.Instance.Top.Components.Paths.
Require Import Category.Instance.Top.Opens.
Require Import Category.Instance.Top.Opens.RealLine.
Require Import Category.Instance.Top.Opens.Counterexamples.
Require Import Category.Structure.Lattice.
Require Import Category.Structure.Frame.
Require Import Category.Structure.HeytingAlgebra.

(** #685. Read the operations off the chosen frames, rather than testing
    predicates defined independently of those structures. *)
Section Power.
Context {X : SetoidObject}.
Local Abbreviation S := (carrier (Powerset_Prop_obj X)).
Local Abbreviation H := (@Powerset_CompleteHeyting X).
Local Abbreviation J := (frame_joins (@Powerset_Frame X)).

Example p685_binary (U V : S) (x : X) :
  (sl_meet H U V x <-> U x /\ V x) /\ (sl_join H U V x <-> U x \/ V x) :=
  conj (subset_meet_at U V x) (subset_join_at U V x).

Example p685_arbitrary {I : Type} (f : I → S) (x : X) :
  (lattice_sup J f x <-> exists i, f i x) /\ (lattice_inf J f x <-> ∀ i, f i x).
Proof. split; [reflexivity|exact (powerset_inf_inter f x)]. Qed.

Example p685_distribution {I : Type} (U : S) (f : I → S) (x : X) :
  sl_meet H U (lattice_sup J f) x <-> exists i, sl_meet H U (f i) x :=
  frame_distrib Powerset_Frame U f x.

Example p685_exponent (U V : S) (x : X) : hey_impl H U V x <-> (U x → V x).
Proof. transitivity (subset_impl U V x); [exact (powerset_frame_exponent U V x)|apply subset_impl_at]. Qed.
End Power.

(** The input universe really is Set. Re-read an arbitrary small space at
    a level accommodating the native propositional powerset; its original
    opens and points remain usable, including by the recovered implication. *)
Example p685_small_space@{u + | Set < u +} (X : PTop@{Set})
  (U : X → Prop) (h : POpen X U) (x : X) :
  let Y := opens_space_lift@{Set u} X in let V := @open_of_predicate Y U h in
  open_members (hey_impl (Opens_Heyting Y) open_top V) x <-> U x.
Proof.
  intros Y V. exact (snd (fst (fst (fst (opens_bounds V)))) x).
Qed.

(** Indexed unions need not restrict their indices to the points' level. *)
Example p685_large_union@{o i + | Set < o, o < i +} (X : PTop@{o})
  (I : Type@{i}) (f : I → carrier (POpenSets X)) (x : X) :
  open_members (lattice_sup (frame_joins (Opens_Frame X)) f) x <->
    exists i, open_members (f i) x := iff_refl _.

Section Bounds.
Context {X : PTop}.
Example p685_empty_join (x : X) :
  ~ open_members (lattice_sup (frame_joins (Opens_Frame X)) (fun i : Empty_set => match i with end)) x.
Proof. intros [[] _]. Qed.

Example p685_empty_meet (x : X) :
  open_members (lattice_inf (frame_joins (Opens_Frame X)) (fun i : Empty_set => match i with end)) x.
Proof.
  apply (proj2 (opens_inf_interior _ x)). exists (fun _ => True).
  split; [split; [apply popen_whole|intros y _ []]|exact Logic.I].
Qed.
End Bounds.

(** A point in every member need not belong to the infimum of the opens.
    All rays (-∞,q) for positive rational q contain zero. An open around
    zero, however, contains its ball's positive endpoint e and hence
    cannot be contained in the member (-∞,e). *)
Definition p685_shrinking (q : {q : Q | Qlt 0 q}) := real_lower (proj1_sig q).
Example p685_intersection_not_meet :
  (∀ q, open_members (p685_shrinking q) (inject_Q 0)) /\
  ~ open_members (lattice_inf (frame_joins (Opens_Frame PRLine)) p685_shrinking) (inject_Q 0).
Proof.
  split.
  - intros [q h]. apply CRealLtForget, inject_Q_lt; exact h.
  - intro h. pose (V := lattice_inf (frame_joins (Opens_Frame PRLine)) p685_shrinking).
    destruct (open_is_open V (inject_Q 0) h) as [e [pos ball]].
    assert (point : open_members V (inject_Q e)).
    { apply ball, rball_bounds. split.
      - unfold CReal_minus. rewrite <- opp_inject_Q, <- inject_Q_plus. apply inject_Q_le; lra.
      - rewrite CReal_plus_0_l. apply CRealLe_refl. }
    pose (q := exist (Qlt 0) e pos).
    pose proof (fst (opens_order V _) (fst (lattice_inf_spec (frame_joins (Opens_Frame PRLine))
        p685_shrinking) q) _ point) as lt. exact (CRealLt_irrefl _ (CRealLtEpsilon _ _ lt)).
Qed.

(** Distinguish the two implications at -4, 3 and 4. The exceptional
    sixth entry is also tested at the exterior point 5, not only at a
    boundary where both the printed and corrected answers are false. *)
Local Abbreviation H := (Opens_Heyting PRLine).
Local Abbreviation U := example758_U.
Local Abbreviation V := example758_V.
Example p685_implication_endpoints :
  (~ open_members (hey_impl H U V) (inject_Q (-4))) /\
  open_members (hey_impl H U V) (inject_Q 3) /\
  (~ open_members (hey_impl H V U) (inject_Q 3)) /\
  (~ open_members (hey_impl H V U) (inject_Q 4)).
Proof.
  pose proof (snd (fst example758_values)) as forward.
  pose proof (snd example758_values) as backward. repeat split.
  - intro l. exact (CRealLt_irrefl _ (CRealLtEpsilon _ _ (proj1 (forward _) l))).
  - apply (proj2 (forward _)), CRealLtForget, inject_Q_lt; reflexivity.
  - intro h. apply (proj1 (backward _)), real_exterior_at in h as [l|r].
    + exact (CRealLt_irrefl _ (CRealLtEpsilon _ _ l)).
    + exact (CRealLt_asym _ _ (inject_Q_lt 3 4 eq_refl) (CRealLtEpsilon _ _ r)).
  - intro h. apply (proj1 (backward _)), real_exterior_at in h as [l|r].
    + exact (CRealLt_asym _ _ (inject_Q_lt 3 4 eq_refl) (CRealLtEpsilon _ _ l)).
    + exact (CRealLt_irrefl _ (CRealLtEpsilon _ _ r)).
Qed.

Example p685_negation_boundary :
  ~ open_members U (inject_Q 3) /\ ~ open_members (hey_not H U) (inject_Q 3).
Proof.
  split; intro k.
  - exact (CRealLt_irrefl _ (CRealLtEpsilon _ _ k)).
  - exact (CRealLt_irrefl _ (CRealLtEpsilon _ _ (proj1 (real_neg_lower 3 _) k))).
Qed.

Example p685_five_not_printed : open_members (hey_impl H V U) (inject_Q 5) /\ ~ open_members U (inject_Q 5) :=
  example758_five.

Example p685_origin : open_members (hey_not H (hey_not H punctured_line)) (inject_Q 0) /\
                      ~ open_members punctured_line (inject_Q 0).
Proof.
  split; [apply (proj2 (punctured_double_neg _)), open_top_at; exact Logic.I|exact punctured_misses_zero].
Qed.

Example p685_relative_endpoint : let K := Opens_Heyting PInterval in
  open_members (hey_not K (hey_not K unit_interval_open)) ival_one /\ ~ open_members unit_interval_open ival_one.
Proof.
  intro K. split.
  - apply (proj2 (unit_interval_double_neg _)), open_top_at; exact Logic.I.
  - exact (proj2 unit_interval_missing_endpoints).
Qed.
