Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Structure.Pushout.
Require Import Category.Construction.Cospan.Category.
Require Import Category.Construction.Cospan.Hypergraph.
Require Import Category.Construction.Cospan.SCFA.
Require Import Category.Construction.PROP.Presentation.
Require Import Category.Construction.PROP.Frobenius.Presentation.
Require Import Category.Construction.PROP.Frobenius.Interpretation.
Require Import Category.Construction.PROP.Frobenius.Algebra.
Require Import Category.Construction.PROP.Frobenius.Fullness.
Require Import Category.Construction.PROP.Frobenius.RoutingLaws.
Require Import Category.Instance.FinSet.
Require Import Category.Instance.FinSet.Pushout.
Require Import Category.Instance.FinSet.Cospan.Operad.
Require Import Category.Construction.PROP.Frobenius.Sequential.
Require Import Category.Construction.PROP.Frobenius.Relabel.
Local Open Scope nat_scope.

(** * Finite pushout interchange in the presented Frobenius PROP

    Induct on the common domain of a span, maintaining a factorization
    as two routings through some finite apex. The empty span starts with
    the disjoint union. Each further wire identifies two slots of the
    previous apex. Sliding the two attachments through the old legs uses
    [route_copy] and [route_merge]; [join_slots] performs the identification
    by specialness for a repeated slot and Frobenius for distinct slots.
    This is a syntactic induction in [RoutePairs.D]. Only after it finishes
    do we identify the apex up to isomorphism with the chosen pushout. *)

Module RouteInterchange.
Import RoutePairs RouteComposition.
#[local] Existing Instance par_respects.
#[local] Existing Instance lift_respects.
#[local] Existing Instance pad_respects.

(* Exchange the forward and backward projections, not a syntactic
   operation on the quotient. *)
Definition rev {a b} (f : a ~{D}~> b) : b ~{D}~> a := (snd f, fst f).
#[local] Instance rev_respects {a b} : Proper (equiv ==> equiv) (@rev a b).
Proof. intros f g [H K]; split; assumption. Qed.
Lemma rev_invol {a b} (f : a ~{D}~> b) : rev (rev f) ≈ f.
Proof. split; reflexivity. Qed.
Lemma rev_comp {a b c} (g : b ~{D}~> c) (f : a ~{D}~> b) :
  rev (g ∘ f) ≈ rev f ∘ rev g.
Proof. reflexivity. Qed.
Lemma rev_lift {a b} (f : a ~{D}~> b) : rev (lift f) ≈ lift (rev f).
Proof. reflexivity. Qed.
Lemma rev_pad n {a b} (f : a ~{D}~> b) : rev (pad n f) ≈ pad n (rev f).
Proof. reflexivity. Qed.
Lemma rev_C n : rev (C n) ≈ C n.
Proof. reflexivity. Qed.

Lemma special n : B n ∘ rev (B n) ≈ @id D (S n).
Proof.
  assert (H : M ∘ rev M ≈ @id D 1).
  { rewrite M_gen; split; apply TEW_ax; constructor. }
  transitivity (pad n (M ∘ rev M)); [symmetry; exact (pad_comp n M (rev M))|].
  rewrite H; exact (par_id 1 n).
Qed.

Lemma frobenius n : lift (B n) ∘ rev (B (S n)) ≈ rev (B n) ∘ B n.
Proof.
  assert (H : lift M ∘ rev (pad 1 M) ≈ rev M ∘ M).
  { rewrite M_gen; symmetry; split; apply TEW_ax; constructor. }
  transitivity (pad n (lift M ∘ rev (pad 1 M))).
  - rewrite pad_comp. apply compose_respects.
    + symmetry; exact (pad_lift n M).
    + rewrite <- rev_pad, pad_B; reflexivity.
  - rewrite H; exact (pad_comp n (rev M) M).
Qed.

Lemma slide_copy n : lift (C n) ∘ rev (B (S n)) ≈
  C (S n) ∘ lift (rev (B n)) ∘ C n.
Proof.
  pose proof (rev_respects _ _ (C_lift_B n)) as H.
  rewrite !rev_comp, !rev_lift, !rev_C in H.
  rewrite <- comp_assoc, H, !comp_assoc.
  rewrite C_invol, id_left; reflexivity.
Qed.

(* A cup is a nullary insertion followed by copying the new wire.
   Bending an attachment this way converts the previous syntactic
   [R_attach] law into a law for its reverse. *)
Definition cup n := rev (B n) ∘ V n.
Lemma cup_swap n : lift (C n) ∘ cup (S n) ≈ C (S n) ∘ lift (cup n).
Proof.
  unfold cup; rewrite lift_comp, !comp_assoc, slide_copy, <- !comp_assoc, C_V.
  reflexivity.
Qed.
Lemma cup_slide {m n} (f : m ~{D}~> n) :
  lift (lift f) ∘ cup m ≈ cup n ∘ f.
Proof.
  pose proof (rev_respects _ _ (B_slide (rev f))) as H.
  rewrite !rev_comp, !rev_lift, rev_invol in H.
  unfold cup; rewrite !comp_assoc, H, <- !comp_assoc, V_slide; reflexivity.
Qed.

Lemma bend_attachment {n} (i : Fin.t n) : rev (A i) ≈ lift (A i) ∘ cup n.
Proof.
  induction i as [n|n i IH].
  - rewrite A_first; unfold cup. now rewrite comp_assoc, frobenius, <- comp_assoc, B_V, id_right.
  - rewrite A_next, rev_comp, rev_lift, rev_C, IH, !lift_comp.
    now rewrite <- !comp_assoc, cup_swap, !comp_assoc, C_slide.
Qed.

Lemma copy_attachment {n} (i : Fin.t n) :
  lift (A i) ∘ rev (B n) ≈ rev (A i) ∘ A i.
Proof.
  induction i as [n|n i IH].
  - rewrite A_first; apply frobenius.
  - rewrite A_next, rev_comp, rev_lift, rev_C, lift_comp, <- !comp_assoc.
    rewrite slide_copy, !comp_assoc, <- C_slide.
    rewrite <- (comp_assoc (C n) (lift (lift (A i)))), <- lift_comp, IH, lift_comp.
    now rewrite !comp_assoc.
Qed.

Lemma route_copy {m n} (f : Fin.t m -> Fin.t n) (i : Fin.t m) :
  lift (R f) ∘ rev (A i) ≈ rev (A (f i)) ∘ R f.
Proof.
  rewrite !bend_attachment, !comp_assoc, <- lift_comp, R_attach, lift_comp.
  now rewrite <- !comp_assoc, cup_slide.
Qed.
Lemma route_merge {m n} (f : Fin.t m -> Fin.t n) (i : Fin.t m) :
  A i ∘ lift (rev (R f)) ≈ rev (R f) ∘ A (f i).
Proof.
  pose proof (rev_respects _ _ (route_copy f i)) as H.
  now rewrite !rev_comp, rev_lift, !rev_invol in H.
Qed.

(* A pair is in cospan form if both diagrams use the same two legs,
   read in opposite directions. We do not have to choose the library's
   particular numbering of the apex at this stage. *)
Definition factored {m n} (t : m ~{D}~> n) :=
  {p : nat & {f : Fin.t m -> Fin.t p & {g : Fin.t n -> Fin.t p & t ≈ rev (R g) ∘ R f}}}.

Lemma sandwich {m n a b} (t : m ~{D}~> n) (f : Fin.t a -> Fin.t m)
    (g : Fin.t b -> Fin.t n) (s : a ~{D}~> b)
    (H : s ≈ rev (R g) ∘ t ∘ R f) (K : factored t) : factored s.
Proof.
  destruct K as [p [i [j E]]].
  exists p, (fun x => i (f x)), (fun y => j (g y)).
  rewrite H, E, (R_comp f i), (R_comp g j), rev_comp, !comp_assoc; reflexivity.
Qed.

Lemma R_attachment {n} (i : Fin.t n) : R (FrobRouting.attach_map i) ≈ A i.
Proof.
  rewrite R_cons.
  change (A i ∘ lift (R (fun j : Fin.t n => j)) ≈ A i).
  now rewrite R_id, lift_id, id_right.
Qed.

(* Copy the head and reattach it. Reattaching at the head cancels;
   reattaching to another slot merges the head with that slot. *)
Lemma join_head n (j : Fin.t (S n)) : factored (A j ∘ rev (B n)).
Proof.
  pattern j; apply (Fin.caseS' j).
  - exists (S n), (fun x => x), (fun y => y).
    rewrite A_first, special, R_id; change (@id D (S n) ≈ @id D (S n) ∘ @id D (S n)).
    now rewrite id_left.
  - intro k; exists n, (FrobRouting.attach_map k), (FrobRouting.attach_map k).
    rewrite A_next, R_attachment, <- comp_assoc.
    assert (H : C n ∘ rev (B n) ≈ rev (B n)).
    { pose proof (rev_respects _ _ (B_C n)) as H; now rewrite rev_comp, rev_C in H. }
    rewrite H; apply copy_attachment.
Qed.

Lemma join_slots {n} (i j : Fin.t n) : factored (A j ∘ rev (A i)).
Proof.
  destruct n as [|n]; [exact (Fin.case0 (fun x => factored (A j ∘ rev (A x))) i)|].
  destruct (RoutePermutation.move_front n i) as [p [[_ K] H]].
  assert (P : rev (R p) ∘ R p ≈ @id D (S n)) by (split; exact K).
  refine (sandwich _ p p _ _ (join_head n (p j))).
  rewrite <- (A_first n), <- H, <- !comp_assoc, <- (route_copy p i).
  rewrite (comp_assoc (A (p j))), <- R_attach, !comp_assoc, P, id_left; reflexivity.
Qed.

Lemma R_FS n : R (@Fin.FS n) ≈ V n.
Proof.
  eapply transitivity; [exact (R_skip (fun i : Fin.t n => i))|].
  rewrite R_id; reflexivity.
Qed.
Lemma R_shift {m n} (f : Fin.t m -> Fin.t n) :
  R (sum_map (fun i : Fin.t 1 => i) f) ≈ lift (R f).
Proof. rewrite R_cover, R_id; reflexivity. Qed.
Lemma V_slide_rev {m n} (f : m ~{D}~> n) : rev (V n) ∘ lift f ≈ f ∘ rev (V m).
Proof.
  pose proof (rev_respects _ _ (V_slide (rev f))) as H.
  now rewrite !rev_comp, rev_lift, rev_invol in H.
Qed.

Lemma disjoint a b : factored (E b ∘ rev (E a)).
Proof.
  induction a as [|a IH].
  - exists b, (fun i => Fin.case0 (fun _ => Fin.t b) i), (fun i => i).
    rewrite R_empty, R_id.
    change (E b ∘ @id D 0 ≈ @id D b ∘ E b); now rewrite id_left, id_right.
  - destruct IH as [p [i [j H]]].
    exists (S p), (sum_map (fun k : Fin.t 1 => k) i), (fun x => Fin.FS (j x)).
    rewrite R_shift, (R_comp j (@Fin.FS p)), R_FS, rev_comp, (E_step a), rev_comp.
    now rewrite !comp_assoc, H, <- !comp_assoc, V_slide_rev.
Qed.

Lemma factor_step {a b p} (i : Fin.t a -> Fin.t p) (j : Fin.t b -> Fin.t p)
    (x : Fin.t a) (y : Fin.t b) :
  factored (A y ∘ lift (rev (R j) ∘ R i) ∘ rev (A x)).
Proof.
  refine (sandwich _ i j _ _ (join_slots (i x) (j y))).
  rewrite lift_comp, !comp_assoc, route_merge, <- !comp_assoc, route_copy.
  now rewrite !comp_assoc.
Qed.

Theorem factor_span {k a b} (f : Fin.t k -> Fin.t a) (g : Fin.t k -> Fin.t b) :
  factored (R g ∘ rev (R f)).
Proof.
  induction k as [|k IH].
  - destruct (disjoint a b) as [p [i [j H]]].
    exists p, i, j. now rewrite !R_empty.
  - destruct (IH (fun x => f (Fin.FS x)) (fun x => g (Fin.FS x))) as [p [i [j H]]].
    destruct (factor_step i j (f Fin.F1) (g Fin.F1)) as [q [u [v K]]].
    exists q, u, v.
    rewrite (R_cons g), (R_cons f), rev_comp, rev_lift, !comp_assoc.
    rewrite <- (comp_assoc (A _)), <- lift_comp, H; exact K.
Qed.
End RouteInterchange.

(** The syntactic calculation found *some* apex. Apply interpretation to
    the proved equation and use the right inverse of interpretation. This
    gives an actual cospan equivalence with the library pushout. Since the
    section respects apex isomorphisms, its syntactic value is unchanged.
    This step does not assume that interpretation reflects equality. *)
Theorem presented_pushout_interchange {k a b} (f : Fin.t k -> Fin.t a) (g : Fin.t k -> Fin.t b) :
  let P := @pushout FinSet FinSet_HasPushouts k a b f g in
  presented_forward g ∘[FP] presented_backward f ≈[FP]
    presented_backward (pushout_in2 P) ∘[FP] presented_forward (pushout_in1 P).
Proof.
  destruct (RouteInterchange.factor_span f g) as [p [i [j H]]].
  set (w := @Build_CospanArrow FinSet a b p i j).
  assert (K : presented_forward g ∘[FP] presented_backward f ≈[FP] presented_cospan w)
    by exact (fst H).
  transitivity (presented_cospan w); [exact K|].
  change (presented_cospan w ≈[FP] presented_cospan
    (@mor_as_cospan FinSet k b g ∘[FinSetCospan] @mor_as_cospan_back FinSet a k f)).
  apply presented_cospan_respects.
  eapply cospan_equiv_trans; [apply cospan_equiv_sym; exact (FrobInterp_presented_cospan w)|].
  eapply cospan_equiv_trans.
  - apply cospan_equiv_sym; exact (@fmap_respects FP FinSetCospan FrobInterp a b _ _ K).
  - exact (@cospan_compose_respects_aux FinSet FinSet_HasPushouts a k b
           _ _ _ _ (FrobInterp_backward f) (FrobInterp_forward g)).
Qed.

Theorem presented_cospan_compose {m n r : nat} (t : n ~{FinSetCospan}~> r)
    (s : m ~{FinSetCospan}~> n) :
  presented_cospan (t ∘[FinSetCospan] s) ≈[FP] presented_cospan t ∘[FP] presented_cospan s.
Proof.
  destruct s as [a u f], t as [b g v].
  set (P := @pushout FinSet FinSet_HasPushouts n a b f g).
  change (presented_backward (fun i => pushout_in2 P (v i)) ∘[FP]
          presented_forward (fun i => pushout_in1 P (u i)) ≈[FP]
    (presented_backward v ∘[FP] presented_forward g) ∘[FP]
    (presented_backward f ∘[FP] presented_forward u)).
  rewrite (presented_backward_comp v (pushout_in2 P)), (presented_forward_comp u (pushout_in1 P)).
  rewrite !comp_assoc, <- (comp_assoc _ (presented_forward g)), (presented_pushout_interchange f g).
  now rewrite !comp_assoc.
Qed.
