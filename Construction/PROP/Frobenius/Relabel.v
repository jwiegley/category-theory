Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Functor.Bifunctor.
Require Import Category.Structure.Monoidal.
Require Import Category.Construction.Cospan.Category.
Require Import Category.Construction.PROP.Frobenius.Algebra.
Require Import Category.Construction.PROP.Frobenius.Fullness.
Require Import Category.Instance.FinSet.
Require Import Category.Instance.FinSet.Skeleton.
Require Import Category.Instance.FinSet.Cospan.Operad.
Require Import Category.Construction.PROP.Frobenius.RoutingLaws.
Require Import Category.Construction.PROP.Frobenius.Sequential.
Local Open Scope nat_scope.

(** * Independence of the chosen apex

    Show cancellation of the backward and forward routings for every
    finite bijection. We first derive the two-wire case from attachment
    exchange. An injective endomap can be postcomposed with adjacent
    exchanges until it fixes the head; the tail then has smaller arity.
    Finally, equal cardinalities of isomorphic finite ordinals let us
    apply this argument to an arbitrary apex isomorphism. *)

Module RoutePermutation.
Import RoutePairs RouteComposition.
#[local] Existing Instance lift_respects.

Lemma R_two {n} (f : Fin.t 2 -> Fin.t n) :
  R f ≈ A (f Fin.F1) ∘ lift (A (f (Fin.FS Fin.F1))) ∘ lift (lift (E n)).
Proof.
  rewrite R_cons, (R_cons (fun j : Fin.t 1 => f (Fin.FS j))), R_empty, lift_comp.
  apply comp_assoc.
Qed.

Lemma R_swap : R fin_swap2 ≈ C 0.
Proof.
  transitivity (R (fun i : Fin.t 2 => i) ∘ C 0); [|now rewrite R_id, id_left].
  rewrite (R_two fin_swap2), (R_two (fun i : Fin.t 2 => i)).
  rewrite <- (comp_assoc _ (lift (lift (E 2)))), <- C_slide, comp_assoc, A_exchange.
  reflexivity.
Qed.

Definition cancels {m n} (f : Fin.t m -> Fin.t n) :=
  presented_backward f ∘[FP] presented_forward f ≈[FP] @id FP m.
Lemma cancels_id n : cancels (fun i : Fin.t n => i).
Proof.
  unfold cancels. transitivity (@id FP n ∘[FP] @id FP n); [|apply id_left].
  apply compose_respects; [exact (presented_backward_id n)|exact (presented_forward_id n)].
Qed.
Lemma cancels_swap : cancels fin_swap2.
Proof.
  unfold cancels. transitivity (snd (C 0) ∘[FP] fst (C 0)).
  - apply compose_respects; [exact (snd R_swap)|exact (fst R_swap)].
  - exact (fst (C_invol 0)).
Qed.

Lemma cancels_pointwise {m n} (f g : Fin.t m -> Fin.t n)
    (H : forall i, f i = g i) (K : cancels g) : cancels f.
Proof.
  unfold cancels; rewrite (presented_backward_pointwise f g H), (presented_forward_pointwise f g H).
  exact K.
Qed.
Lemma cancel_middle {a b c} (f : Fin.t a -> Fin.t b) (g : Fin.t b -> Fin.t c)
    (H : cancels g) :
  presented_backward (fun i => g (f i)) ∘[FP] presented_forward (fun i => g (f i))
    ≈[FP] presented_backward f ∘[FP] presented_forward f.
Proof.
  unfold cancels in H.
  rewrite (presented_backward_comp f g), (presented_forward_comp f g).
  rewrite !comp_assoc, <- (comp_assoc _ (presented_backward g)), H, id_right; reflexivity.
Qed.
Lemma cancels_comp {a b c} (f : Fin.t a -> Fin.t b) (g : Fin.t b -> Fin.t c)
    (H : cancels f) (K : cancels g) : cancels (fun i => g (f i)).
Proof. unfold cancels; rewrite (cancel_middle f g K); exact H. Qed.
Lemma cancels_sum {a b c d} (f : Fin.t a -> Fin.t b) (g : Fin.t c -> Fin.t d)
    (H : cancels f) (K : cancels g) : cancels (sum_map f g).
Proof.
  unfold cancels, sum_map in *.
  rewrite presented_backward_cover, presented_forward_cover.
  transitivity (bimap[@tensor FP FPM]
    (presented_backward f ∘[FP] presented_forward f)
    (presented_backward g ∘[FP] presented_forward g)).
  - symmetry; exact (@bimap_comp _ _ _ (@tensor FP FPM) a b a c c d
      (presented_backward f) (presented_forward f) (presented_backward g) (presented_forward g)).
  - rewrite H, K; exact (@bimap_id_id _ _ _ (@tensor FP FPM) a c).
Qed.

Definition inj {n} (f : Fin.t n -> Fin.t n) := forall i j, f i = f j -> i = j.
Definition shift {n} (f : Fin.t n -> Fin.t n) : Fin.t (S n) -> Fin.t (S n) :=
  sum_map (fun i : Fin.t 1 => i) f.
Definition swap (n : nat) : Fin.t (S (S n)) -> Fin.t (S (S n)) :=
  sum_map fin_swap2 (fun i : Fin.t n => i).

Lemma shift_inj {n} (f : Fin.t n -> Fin.t n) (H : inj f) : inj (shift f).
Proof.
  intros i j; pattern i; apply (Fin.caseS' i); [|intro k];
    pattern j; apply (Fin.caseS' j); [|intro l| |intro l]; intro E.
  - reflexivity.
  - discriminate.
  - discriminate.
  - exact (f_equal Fin.FS (H k l (FS_injective (f k) (f l) E))).
Qed.
Lemma swap_invol n (i : Fin.t (S (S n))) : swap n (swap n i) = i.
Proof.
  pattern i; apply (Fin.caseS' i); [reflexivity|].
  intro j; pattern j; apply (Fin.caseS' j); reflexivity.
Qed.

(* Move a chosen slot to the front, using only adjacent swaps. *)
Lemma move_front n (i : Fin.t (S n)) :
  {p : Fin.t (S n) -> Fin.t (S n) & (inj p * cancels p * (p i = Fin.F1))%type}.
Proof.
  induction n as [|n IH].
  - exists (fun j => j); split; [split; [intros x y H; exact H|apply cancels_id]|apply fin1_unique].
  - pattern i; apply (Fin.caseS' i).
    + exists (fun j => j); split; [split; [intros x y H; exact H|apply cancels_id]|reflexivity].
    + intro j. destruct (IH j) as [p [[I K] H]].
      exists (fun x => swap n (shift p x)); split.
      * split.
        -- intros x y E. apply (shift_inj p I).
           rewrite <- (swap_invol n (shift p x)), E; apply swap_invol.
        -- apply cancels_comp.
           ++ exact (cancels_sum (fun x : Fin.t 1 => x) p (cancels_id 1) K).
           ++ exact (cancels_sum fin_swap2 (fun x : Fin.t n => x) cancels_swap (cancels_id n)).
      * change (swap n (Fin.FS (p j)) = Fin.F1). rewrite H; reflexivity.
Qed.

Definition tail {n} (f : Fin.t (S n) -> Fin.t (S n)) (j : Fin.t n) : Fin.t n :=
  Fin.caseS' (f (Fin.FS j)) (fun _ => Fin.t n) j (fun k => k).
Lemma tail_correct {n} (f : Fin.t (S n) -> Fin.t (S n)) (H : inj f) (H0 : f Fin.F1 = Fin.F1)
    (j : Fin.t n) : Fin.FS (tail f j) = f (Fin.FS j).
Proof.
  assert (N : f (Fin.FS j) <> Fin.F1).
  { intro E; rewrite <- H0 in E; specialize (H _ _ E); discriminate. }
  unfold tail. revert N; pattern (f (Fin.FS j)); apply (Fin.caseS' (f (Fin.FS j))).
  - intro N; contradiction.
  - intros k _; reflexivity.
Qed.

Lemma cancels_permutation n (f : Fin.t n -> Fin.t n) (H : inj f) : cancels f.
Proof.
  induction n as [|n IH].
  - eapply cancels_pointwise; [|apply cancels_id].
    intro i; pattern i; apply (Fin.case0 _ i).
  - destruct (move_front n (f Fin.F1)) as [p [[I K] H0]].
    unfold cancels; rewrite <- (cancel_middle f p K).
    set (g := fun x => p (f x)).
    assert (J : inj g) by (intros x y E; apply H, I; exact E).
    assert (T := tail_correct g J H0).
    assert (L : inj (tail g)).
    { intros x y E. apply FS_injective, J. rewrite <- !T, E; reflexivity. }
    apply (cancels_pointwise g (shift (tail g))).
    + intro i; pattern i; apply (Fin.caseS' i); [exact H0|].
      intro j; symmetry; exact (T j).
    + exact (cancels_sum (fun x : Fin.t 1 => x) (tail g) (cancels_id 1) (IH _ L)).
Qed.

Lemma cancels_iso {a b : nat} (i : @Isomorphism FinSet a b) : cancels (to i).
Proof.
  assert (E := fin_bijection_index (to i) (from i) (iso_to_from i) (iso_from_to i)).
  subst b; apply cancels_permutation.
  intros x y H.
  exact (eq_trans (eq_sym (iso_from_to i x)) (eq_trans (f_equal (from i) H) (iso_from_to i y))).
Qed.
End RoutePermutation.

Theorem presented_cospan_relabel {m n a b : nat} (f : Fin.t m -> Fin.t a)
    (g : Fin.t n -> Fin.t a) (i : @Isomorphism FinSet a b) :
  presented_backward (fun j => to i (g j)) ∘[FP] presented_forward (fun j => to i (f j))
    ≈[FP] presented_backward g ∘[FP] presented_forward f.
Proof.
  pose proof (RoutePermutation.cancels_iso i) as H; unfold RoutePermutation.cancels in H.
  rewrite (presented_backward_comp g (to i)), (presented_forward_comp f (to i)).
  rewrite !comp_assoc, <- (comp_assoc _ (presented_backward (to i))), H, id_right; reflexivity.
Qed.

Theorem presented_cospan_respects {m n : nat} (s t : m ~{FinSetCospan}~> n)
    (H : s ≈[FinSetCospan] t) : presented_cospan s ≈[FP] presented_cospan t.
Proof.
  destruct s as [a f g], t as [b h k], H as [i [L R]].
  unfold presented_cospan; cbn [cospan_in1 cospan_in2].
  rewrite <- (presented_cospan_relabel f g i).
  apply compose_respects.
  - exact (presented_backward_pointwise _ k R).
  - exact (presented_forward_pointwise _ h L).
Qed.
