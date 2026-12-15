Require Import Category.Lib.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Powerset.
Require Import Category.Instance.Powerset.
Require Import Category.Instance.Powerset.BooleanAlgebra.
Require Import Category.Instance.Top.Prop.
Require Import Category.Instance.Top.Interior.
Require Import Category.Instance.Top.Opens.
Require Import Category.Instance.Top.Opens.Adjunction.

(** * Finite operations for topological closure and interior

    We use the open-set presentation [PTop]: intersection of two opens
    is open, and [opens_interior_iff] characterizes the largest open
    contained in a subset. Closure is [pclosure], the intersection of
    all closed supersets (Riehl, Example 5.1.7, footnote 5), not a
    definition by negation of an interior.
    Its extensivity, monotonicity and multiplication are [pcl_ext],
    [pcl_mono] and [pcl_mult]; the dual inequalities are [pint_defl],
    [pint_mono] and [pint_comult]. For the binary union law below,
    excluded middle supplies closedness of each closure. Neither the
    empty-set law nor the interior laws take this hypothesis. *)

Section Kuratowski.
Universe o.
Context (X : PTop@{o}).
Local Abbreviation Subset := (carrier (Powerset_Prop_obj (pt_carrier X))).

Lemma pinterior_top : pinterior X subset_top ≈ subset_top.
Proof.
  intro x; split; [apply pint_defl|].
  refine (sub_pint_of_open X _ _ x).
  apply (popen_respects X (fun _ => True)); [|apply popen_whole].
  intro y; symmetry; apply subset_top_at.
Qed.

Lemma pinterior_meet (S T : Subset) :
  pinterior X (subset_meet S T) ≈ subset_meet (pinterior X S) (pinterior X T).
Proof.
  pose (U := @open_meet X (pinterior X S; pint_open X S)
                           (pinterior X T; pint_open X T)).
  intro x; split.
  - exact (subset_meet_greatest _ _ _
      (pint_mono X _ _ (subset_meet_l S T))
      (pint_mono X _ _ (subset_meet_r S T)) x).
  - apply (proj1 (opens_interior_iff X U (subset_meet S T))).
    intros y h. apply subset_meet_at in h as [hs ht].
    apply subset_meet_at; exact (conj (pint_defl X S y hs) (pint_defl X T y ht)).
Qed.

Lemma pclosure_twice (S : Subset) : pclosure X (pclosure X S) ≈ pclosure X S.
Proof.
  intro x; split; [exact (pcl_mult X S x)|exact (pcl_ext X (pclosure X S) x)].
Qed.

Lemma pclosure_bot : pclosure X subset_bot ≈ subset_bot.
Proof.
  assert (H : PClosedSub X subset_bot).
  { apply (popen_respects X (fun _ => True)); [|apply popen_whole].
    intro x; split; [intros _ b; exact (proj1 (subset_bot_at x) b)|intros; exact I]. }
  intro x; split; [exact (pcl_sub_of_closed X _ H x)|apply pcl_ext].
Qed.

Lemma pclosed_join (S T : Subset) :
  PClosedSub X S → PClosedSub X T → PClosedSub X (subset_join S T).
Proof.
  intros hs ht. apply (popen_respects X (fun x => ~ S x /\ ~ T x)).
  - intro x. rewrite subset_join_at. tauto.
  - exact (popen_inter X _ _ hs ht).
Qed.

Lemma pclosure_join (em : ∀ P : Prop, P \/ ~ P) (S T : Subset) :
  pclosure X (subset_join S T) ≈ subset_join (pclosure X S) (pclosure X T).
Proof.
  pose (J := subset_join (pclosure X S) (pclosure X T)).
  assert (closed : PClosedSub X J).
  { apply pclosed_join; apply (pcl_closed_of_sub em); apply pcl_mult. }
  intro x; split.
  - intro h. apply (h J closed). intros y k.
    apply subset_join_at in k as [s|t]; apply subset_join_at.
    + left; exact (pcl_ext X S y s).
    + right; exact (pcl_ext X T y t).
  - exact (subset_join_least _ _ _
      (pcl_mono X _ _ (subset_join_l S T))
      (pcl_mono X _ _ (subset_join_r S T)) x).
Qed.
End Kuratowski.
