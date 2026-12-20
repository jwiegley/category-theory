Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Logic.Eqdep_dec.
Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Construction.Cospan.Category.
Require Import Category.Construction.Cospan.Hypergraph.
Require Import Category.Construction.PROP.Frobenius.Interpretation.
Require Import Category.Construction.PROP.Frobenius.Relabel.
Require Import Category.Instance.FinSet.Cospan.Operad.
Require Import Category.Structure.Cocartesian.
Require Import Category.Construction.PROP.Term.
Require Import Category.Construction.PROP.TermEq.
Require Import Category.Construction.PROP.Presentation.
Require Import Category.Construction.PROP.Frobenius.Presentation.
Require Import Category.Construction.PROP.Frobenius.Algebra.
Require Import Category.Construction.PROP.Frobenius.Fullness.
Require Import Category.Construction.PROP.Frobenius.RoutingLaws.
Require Import Category.Instance.FinSet.
Require Import Category.Instance.FinSet.Skeleton.
Local Open Scope nat_scope.

(** * Routing a block transposition in the presented PROP

    Remove the first input of the left block. Its output is unused in
    the remaining table. Sliding this gap through the routing recursion
    and then attaching the removed input produces a row of crossings.
    The two hexagons identify the resulting diagram with the block braid
    in both directions. *)

Module RouteBraid.
Import RoutePairs.
#[local] Existing Instance par_respects.
#[local] Existing Instance lift_respects.
Local Infix "⊞" := par (at level 30, right associativity).

Lemma lift_comp {a b c} (g : b ~{D}~> c) (f : a ~{D}~> b) :
  lift g ∘ lift f ≈ lift (g ∘ f).
Proof.
  transitivity ((@id D 1 ∘ @id D 1) ⊞ (g ∘ f)).
  - symmetry; exact (par_comp (@id D 1) (@id D 1) g f).
  - now rewrite id_left.
Qed.

Lemma slide {a b c d} (g : c ~{D}~> d) (f : a ~{D}~> b) :
  (g ⊞ @id D b) ∘ (@id D c ⊞ f) ≈ (@id D d ⊞ f) ∘ (g ⊞ @id D a).
Proof. now rewrite <- !par_comp, !id_left, !id_right. Qed.

Lemma cross_slide {a b} (f : a ~{D}~> b) :
  cross b ∘ lift (lift f) ≈ lift (lift f) ∘ cross a.
Proof.
  assert (H : @id D 2 ⊞ f ≈ lift (lift f)).
  { transitivity (lift (@id D 1) ⊞ f); [now rewrite lift_id|exact (lift_par (@id D 1) f)]. }
  rewrite <- H. exact (slide X f).
Qed.

Lemma M_slide {a b} (f : a ~{D}~> b) :
  (M ⊞ @id D b) ∘ lift (lift f) ≈ lift f ∘ (M ⊞ @id D a).
Proof.
  rewrite <- (lift_par (@id D 1) f), lift_id. exact (slide M f).
Qed.

(* Insert an unused output after n wires and before m wires. *)
Fixpoint gap (n m : nat) : (n+m)%nat ~{D}~> (n+S m)%nat :=
  match n with
  | O => U ⊞ @id D m
  | S k => lift (gap k m)
  end.
Definition skip (n m : nat) : Fin.t (n+m) -> Fin.t (n+S m) :=
  sum_map (fun i : Fin.t n => i) (@Fin.FS m).

Lemma gap_attach (n m : nat) (i : Fin.t (n+m)) :
  A (skip n m i) ∘ lift (gap n m) ≈ gap n m ∘ A i.
Proof.
  induction n as [|n IH].
  - change (A (Fin.FS i) ∘ lift (U ⊞ @id D m) ≈ (U ⊞ @id D m) ∘ A i).
    rewrite A_tail, <- comp_assoc.
    transitivity (lift (A i) ∘ (U ⊞ lift (@id D m))).
    { apply compose_respects; [reflexivity|exact (cross_U (@id D m))]. }
    rewrite lift_id.
    transitivity ((U ⊞ @id D m) ∘ (@id D 0 ⊞ A i)).
    { symmetry; exact (slide U (A i)). }
    apply compose_respects; [reflexivity|].
    split; apply TEW_termeq, TE_tens_id0_left.
  - cbn [gap]. pattern i; apply (Fin.caseS' i).
    + change (A (@Fin.F1 (n+S m)) ∘ lift (lift (gap n m)) ≈
              lift (gap n m) ∘ A (@Fin.F1 (n+m))).
      rewrite !A_head; apply M_slide.
    + intro j.
      assert (H : skip (S n) m (Fin.FS j) = Fin.FS (skip n m j)).
      { unfold skip, sum_map; simpl; destruct (@fin_split n m j); reflexivity. }
      rewrite H.
      change (A (Fin.FS (skip n m j)) ∘ lift (lift (gap n m)) ≈
              lift (gap n m) ∘ A (@Fin.FS (n+m) j)).
      rewrite !A_tail, <- comp_assoc, (cross_slide (gap n m)), comp_assoc, lift_comp, IH.
      now rewrite <- lift_comp, comp_assoc.
Qed.

Lemma gap_empty n m : gap n m ∘ E (n+m)%nat ≈ E (n+S m)%nat.
Proof.
  induction n as [|n IH].
  - transitivity ((U ⊞ @id D m) ∘ (@id D 0 ⊞ E m)).
    { apply compose_respects; [reflexivity|]. symmetry; split; apply TEW_termeq, TE_tens_id0_left. }
    transitivity ((U ∘ @id D 0) ⊞ (@id D m ∘ E m)).
    + symmetry; exact (par_comp U (@id D 0) (@id D m) (E m)).
    + now rewrite id_left, id_right.
  - transitivity (U ⊞ (gap n m ∘ E (n+m)%nat)).
    + exact (lift_U_slide (gap n m) (E (n+m)%nat)).
    + now rewrite IH.
Qed.

Lemma R_gap {a} (n m : nat) (f : Fin.t a -> Fin.t (n+m)) :
  R (fun i => skip n m (f i)) ≈ gap n m ∘ R f.
Proof.
  induction a as [|a IH].
  - rewrite !R_empty. symmetry; apply gap_empty.
  - rewrite (R_cons (fun i => skip n m (f i))), (R_cons f), IH, <- lift_comp.
    now rewrite !comp_assoc, gap_attach.
Qed.

Definition row (n m : nat) : S (n+m) ~{D}~> (n+S m)%nat :=
  A (Fin.R n (@Fin.F1 m)) ∘ lift (gap n m).

Lemma row_zero m : row 0 m ≈ @id D (S m).
Proof.
  change (A (@Fin.F1 m) ∘ lift (U ⊞ @id D m) ≈ @id D (S m)).
  rewrite A_head.
  transitivity ((M ⊞ @id D m) ∘ (lift U ⊞ @id D m)).
  { apply compose_respects; [reflexivity|symmetry; exact (lift_par U (@id D m))]. }
  transitivity ((M ∘ lift U) ⊞ (@id D m ∘ @id D m)).
  - symmetry; exact (par_comp M (lift U) (@id D m) (@id D m)).
  - rewrite M_lift_U, id_left; apply (par_id 1 m).
Qed.

Lemma row_step n m : row (S n) m ≈ lift (row n m) ∘ cross (n+m)%nat.
Proof.
  change (A (Fin.FS (Fin.R n (@Fin.F1 m))) ∘ lift (lift (gap n m)) ≈
          lift (row n m) ∘ cross (n+m)%nat).
  now rewrite A_tail, <- comp_assoc, (cross_slide (gap n m)), comp_assoc, lift_comp.
Qed.

Definition B (m n : nat) : (m+n)%nat ~{D}~> (n+m)%nat :=
  (@T_braid FrobSig m n, @T_braid FrobSig n m).

(* Cast the target, hence the source of the backward term. *)
Definition out {a b c : nat} (p : b = c) (f : a ~{D}~> b) : a ~{D}~> c :=
  (eq_rect b (fun k => Term FrobSig a k) (fst f) c p,
   eq_rect b (fun k => Term FrobSig k a) (snd f) c p).

Lemma out_cancel {a b c : nat} (p : b = c) (f g : a ~{D}~> b) :
  out p f ≈ out p g -> f ≈ g.
Proof. destruct p; exact (fun H => H). Qed.

Lemma out_step {a b c d : nat} (p : b = c) (q : S b = S c)
    (f : a ~{D}~> b) (g : d ~{D}~> S a) (h : d ~{D}~> S b) :
  h ≈ lift f ∘ g -> out q h ≈ lift (out p f) ∘ g.
Proof. destruct p. rewrite (UIP_dec Nat.eq_dec q eq_refl). exact (fun H => H). Qed.

Lemma B_one_step n : B 1 (S n) ≈ lift (B 1 n) ∘ cross n.
Proof.
  split.
  - pose proof (@TE_braid_hex_right FrobSig 1 1 n) as H.
    rewrite (UIP_dec Nat.eq_dec (eq_sym (Nat.add_assoc 1 n 1)) eq_refl),
            (UIP_dec Nat.eq_dec (Nat.add_assoc 1 1 n) eq_refl) in H.
    exact (@TEW_termeq FrobSMT _ _ _ _ H).
  - pose proof (@TE_braid_hex_left FrobSig 1 n 1) as H.
    rewrite (UIP_dec Nat.eq_dec (eq_sym (Nat.add_assoc 1 n 1)) eq_refl),
            (UIP_dec Nat.eq_dec (eq_sym (Nat.add_assoc 1 1 n)) eq_refl) in H.
    exact (@TEW_termeq FrobSMT _ _ _ _ H).
Qed.

Lemma row_braid n m : row n m ≈ out (eq_sym (Nat.add_assoc n 1 m)) (B 1 n ⊞ @id D m).
Proof.
  induction n as [|n IH].
  - assert (Z : B 1 0 ≈ @id D 1).
    { pose proof (@TE_braid_unit_right FrobSig 1) as H.
      rewrite (UIP_dec Nat.eq_dec (Nat.add_0_r 1) eq_refl) in H.
      split; [exact (@TEW_termeq FrobSMT _ _ _ _ H)|exact fp_braid01_id]. }
    rewrite row_zero, (UIP_dec Nat.eq_dec (eq_sym (Nat.add_assoc 0 1 m)) eq_refl).
    change (@id D (S m) ≈ B 1 0 ⊞ @id D m).
    rewrite Z. symmetry; apply (par_id 1 m).
  - rewrite row_step, IH. symmetry.
    apply (out_step (eq_sym (Nat.add_assoc n 1 m))).
    transitivity ((lift (B 1 n) ∘ cross n) ⊞ (@id D m ∘ @id D m)).
    + now rewrite id_left, B_one_step.
    + transitivity ((lift (B 1 n) ⊞ @id D m) ∘ (cross n ⊞ @id D m)).
      * exact (par_comp (lift (B 1 n)) (cross n) (@id D m) (@id D m)).
      * apply compose_respects; [exact (lift_par (B 1 n) (@id D m))|exact (cross_par n m)].
Qed.

Lemma B_step m n : B (S m) n ≈ row n m ∘ lift (B m n).
Proof.
  rewrite row_braid. split.
  - pose proof (@TE_braid_hex_left FrobSig 1 m n) as H.
    rewrite (UIP_dec Nat.eq_dec (eq_sym (Nat.add_assoc 1 m n)) eq_refl),
            (UIP_dec Nat.eq_dec (eq_sym (Nat.add_assoc 1 n m)) eq_refl) in H.
    exact (@TEW_termeq FrobSMT _ _ _ _ H).
  - pose proof (@TE_braid_hex_right FrobSig n 1 m) as H.
    rewrite (UIP_dec Nat.eq_dec (eq_sym (Nat.add_assoc 1 m n)) eq_refl),
            (UIP_dec Nat.eq_dec (Nat.add_assoc 1 n m) eq_refl) in H.
    exact (@TEW_termeq FrobSMT _ _ _ _ H).
Qed.

Definition swap (m n : nat) : Fin.t (m+n) -> Fin.t (n+m) :=
  @paws FinSet FinSet_Cocartesian m n.

Lemma out_R {a b c : nat} (p : b = c) (f : Fin.t a -> Fin.t b) :
  out p (R f) ≈ R (fun i => eq_rect b Fin.t (f i) c p).
Proof. destruct p; reflexivity. Qed.

Lemma out_FS {a b : nat} (p : a = b) (q : S a = S b) (i : Fin.t a) :
  eq_rect (S a) Fin.t (Fin.FS i) (S b) q = Fin.FS (eq_rect a Fin.t i b p).
Proof. destruct p. now rewrite (UIP_dec Nat.eq_dec q eq_refl). Qed.

Lemma out_L {n} (i : Fin.t n) : eq_rect (n+0) Fin.t (Fin.L 0 i) n (Nat.add_0_r n) = i.
Proof.
  induction i as [n|n i IH].
  - change (eq_rect (S (n+0)) Fin.t Fin.F1 (S n) (Nat.add_0_r (S n)) = Fin.F1).
    assert (H : forall a (p : a = n) (q : S a = S n),
                eq_rect (S a) Fin.t Fin.F1 (S n) q = Fin.F1).
    { intros a p q. subst a. now rewrite (UIP_dec Nat.eq_dec q eq_refl). }
    apply H, Nat.add_0_r.
  - change (eq_rect (S (n+0)) Fin.t (Fin.FS (Fin.L 0 i)) (S n) (Nat.add_0_r (S n)) = Fin.FS i).
    now rewrite (out_FS (Nat.add_0_r n)), IH.
Qed.

Lemma R_swap_zero n : R (swap 0 n) ≈ B 0 n.
Proof.
  apply (out_cancel (Nat.add_0_r n)).
  transitivity (@id D n).
  - rewrite out_R. transitivity (R (fun i : Fin.t n => i)); [|apply R_id].
    apply R_pointwise; intro i; exact (out_L i).
  - symmetry. split.
    + exact (@TEW_termeq FrobSMT _ _ _ _ (@TE_braid_unit_left FrobSig n)).
    + exact (@TEW_termeq FrobSMT _ _ _ _ (@TE_braid_unit_right FrobSig n)).
Qed.

Lemma swap_tail m n (i : Fin.t (m+n)) :
  swap (S m) n (Fin.FS i) = skip n m (swap m n i).
Proof.
  unfold swap, skip, sum_map; simpl.
  destruct (@fin_split m n i); simpl; [rewrite fin_split_R|rewrite fin_split_L]; reflexivity.
Qed.

Theorem R_braid m n : R (swap m n) ≈ B m n.
Proof.
  induction m as [|m IH]; [apply R_swap_zero|].
  transitivity (A (Fin.R n (@Fin.F1 m)) ∘ lift (R (fun i => skip n m (swap m n i)))).
  - etransitivity; [exact (@R_cons (m+n) (n+S m) (swap (S m) n))|].
    apply compose_respects; [reflexivity|apply lift_respects, R_pointwise, swap_tail].
  - rewrite (R_gap n m (swap m n)), IH, <- lift_comp, comp_assoc.
    symmetry; apply B_step.
Qed.

Lemma R_swap : R fin_swap2 ≈ X.
Proof.
  transitivity (R (swap 1 1)); [|exact (R_braid 1 1)].
  apply R_pointwise; intro i; pattern i; apply (Fin.caseS' i); [reflexivity|].
  intro j; rewrite (fin1_unique j); reflexivity.
Qed.

End RouteBraid.

Lemma presented_forward_braid (m n : nat) :
  presented_forward (@paws FinSet FinSet_Cocartesian m n) ≈[FP] @T_braid FrobSig m n.
Proof. exact (fst (RouteBraid.R_braid m n)). Qed.

Lemma presented_backward_braid (m n : nat) :
  presented_backward (@paws FinSet FinSet_Cocartesian m n) ≈[FP] @T_braid FrobSig n m.
Proof. exact (snd (RouteBraid.R_braid m n)). Qed.

Lemma presented_forward_swap : presented_forward fin_swap2 ≈[FP] tm_swap.
Proof. exact (fst RouteBraid.R_swap). Qed.

Lemma presented_backward_swap : presented_backward fin_swap2 ≈[FP] tm_swap.
Proof. exact (snd RouteBraid.R_swap). Qed.

(** The section retracts arbitrary interpreted block braids. *)
Theorem presented_cospan_braid (m n : nat) :
  presented_cospan (fmap[FrobInterp] (@T_braid FrobSig m n)) ≈[FP] T_braid m n.
Proof.
  transitivity (presented_cospan (@mor_as_cospan FinSet _ _ (@paws FinSet FinSet_Cocartesian m n))).
  - apply presented_cospan_respects.
    change (@id FinSetCospan (n+m)%nat ∘[FinSetCospan]
      @mor_as_cospan FinSet (m+n)%nat (n+m)%nat (@paws FinSet FinSet_Cocartesian m n)
      ∘[FinSetCospan] @id FinSetCospan (m+n)%nat ≈[FinSetCospan]
      @mor_as_cospan FinSet (m+n)%nat (n+m)%nat (@paws FinSet FinSet_Cocartesian m n)).
    now rewrite id_left, id_right.
  - change (presented_backward (@id FinSet (n+m)%nat) ∘[FP]
      presented_forward (@paws FinSet FinSet_Cocartesian m n) ≈[FP] T_braid m n).
    rewrite presented_backward_id, id_left.
    exact (presented_forward_braid m n).
Qed.
