Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Logic.Eqdep_dec.
Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Functor.Bifunctor.
Require Import Category.Structure.Monoidal.
Require Import Category.Structure.Monoidal.Braided.
Require Import Category.Structure.Monoidal.Symmetric.
Require Import Category.Construction.PROP.Term.
Require Import Category.Construction.PROP.TermEq.
Require Import Category.Construction.PROP.Presentation.
Require Import Category.Construction.PROP.Frobenius.Presentation.
Require Import Category.Construction.PROP.Frobenius.Algebra.
Require Import Category.Construction.PROP.Frobenius.Fullness.
Require Import Category.Construction.PROP.Frobenius.RoutingLaws.
Local Open Scope nat_scope.

(** * Sequential composition of the two syntactic routings

    In [RoutePairs.D] the same calculation proves both variances. The
    operation [A i] attaches a new input at slot i. Its unit, associativity
    and exchange laws imply [R_attach] by induction on the chosen slot,
    then [R_comp] by induction on the number of inputs. No inference from
    equality of cospan interpretations to equality of terms is used. *)

Module RouteComposition.
Import RoutePairs.
#[local] Existing Instance par_respects.
#[local] Existing Instance lift_respects.
Local Infix "⊞" := par (at level 30, right associativity).

Lemma lift_comp {a b c : nat} (g : b ~{D}~> c) (f : a ~{D}~> b) :
    lift (g ∘ f) ≈ lift g ∘ lift f.
Proof.
  transitivity ((@id D 1 ∘ @id D 1) ⊞ (g ∘ f)).
  - unfold lift; now rewrite id_left.
  - exact (par_comp (@id D 1) (@id D 1) g f).
Qed.

Definition pad n {a b} (f : a ~{D}~> b) := f ⊞ @id D n.
#[local] Instance pad_respects n {a b} : Proper (equiv ==> equiv) (@pad n a b).
Proof. intros f g H; unfold pad; now rewrite H. Qed.
Lemma pad_comp n {a b c} (g : b ~{D}~> c) (f : a ~{D}~> b) :
  pad n (g ∘ f) ≈ pad n g ∘ pad n f.
Proof. unfold pad; now rewrite <- par_comp, id_left. Qed.
Lemma pad_lift n {a b} (f : a ~{D}~> b) : pad n (lift f) ≈ lift (pad n f).
Proof. exact (lift_par f (@id D n)). Qed.

Lemma X_invol : X ∘ X ≈ @id D 2.
Proof. split; exact (@TEW_termeq FrobSMT _ _ _ _ (@TE_braid_invol FrobSig 1 1)). Qed.
Lemma M_assoc : M ∘ pad 1 M ≈ M ∘ lift M.
Proof. unfold pad, lift; rewrite M_gen; split; apply TEW_ax; constructor. Qed.

Lemma swap21 : @T_braid FrobSig 2 1 ≈[FP]
  bimap[@tensor FP FPM] tm_swap tm_one ∘[FP] bimap[@tensor FP FPM] tm_one tm_swap.
Proof.
  pose proof (@TE_braid_hex_left FrobSig 1 1 1) as H.
  rewrite (UIP_dec Nat.eq_dec (eq_sym (Nat.add_assoc 1 1 1)) eq_refl) in H.
  exact (@TEW_termeq FrobSMT _ _ _ _ H).
Qed.
Lemma swap12 : @T_braid FrobSig 1 2 ≈[FP]
  bimap[@tensor FP FPM] tm_one tm_swap ∘[FP] bimap[@tensor FP FPM] tm_swap tm_one.
Proof.
  pose proof (@TE_braid_hex_right FrobSig 1 1 1) as H.
  rewrite (UIP_dec Nat.eq_dec (eq_sym (Nat.add_assoc 1 1 1)) eq_refl) in H.
  rewrite (UIP_dec Nat.eq_dec (Nat.add_assoc 1 1 1) eq_refl) in H.
  exact (@TEW_termeq FrobSMT _ _ _ _ H).
Qed.

Lemma X_M : X ∘ pad 1 M ≈ lift M ∘ pad 1 X ∘ lift X.
Proof.
  rewrite M_gen, <- comp_assoc; split.
  - transitivity (bimap[@tensor FP FPM] tm_one tm_mu ∘[FP] @T_braid FrobSig 2 1).
    + symmetry; exact (@TEW_termeq FrobSMT _ _ _ _ (@TE_braid_natural FrobSig 2 1 1 1 tm_mu tm_one)).
    + rewrite swap21; reflexivity.
  - transitivity (@T_braid FrobSig 1 2 ∘[FP] bimap[@tensor FP FPM] tm_one tm_delta).
    + exact (@TEW_termeq FrobSMT _ _ _ _ (@TE_braid_natural FrobSig 1 1 1 2 tm_one tm_delta)).
    + rewrite swap12; reflexivity.
Qed.

Lemma X_lift_M : X ∘ lift M ≈ pad 1 M ∘ lift X ∘ pad 1 X.
Proof.
  rewrite M_gen, <- comp_assoc; split.
  - transitivity (bimap[@tensor FP FPM] tm_mu tm_one ∘[FP] @T_braid FrobSig 1 2).
    + symmetry; exact (@TEW_termeq FrobSMT _ _ _ _ (@TE_braid_natural FrobSig 1 1 2 1 tm_one tm_mu)).
    + rewrite swap12; reflexivity.
  - transitivity (@T_braid FrobSig 2 1 ∘[FP] bimap[@tensor FP FPM] tm_delta tm_one).
    + exact (@TEW_termeq FrobSMT _ _ _ _ (@TE_braid_natural FrobSig 1 2 1 1 tm_delta tm_one)).
    + rewrite swap21; reflexivity.
Qed.

Lemma X_YB : pad 1 X ∘ lift X ∘ pad 1 X ≈ lift X ∘ pad 1 X ∘ lift X.
Proof.
  pose proof (@Yang_Baxter_equation FP FPS 1 1 1) as H.
  rewrite !fpa_id, !fpa_from_id, !id_right, !id_left in H.
  split; [exact H|rewrite <- !comp_assoc in H; exact H].
Qed.

(* Binary merge, adjacent exchange and nullary insertion, each followed
   in parallel by n untouched wires. *)
Definition B n : S (S n) ~{D}~> S n := pad n M.
Definition C n : S (S n) ~{D}~> S (S n) := pad n X.
Definition V n : n ~{D}~> S n := pad n U.
Lemma pad_B n : pad n (pad 1 M) ≈ B (S n).
Proof. exact (M_par 1 n). Qed.
Lemma pad_C n : pad n (pad 1 X) ≈ C (S n).
Proof. exact (cross_par 1 n). Qed.
Lemma pad_V n : pad n (pad 1 U) ≈ V (S n).
Proof.
  transitivity (U ⊞ lift (@id D n)); [exact (U_lift_par (@id D n))|].
  now rewrite lift_id.
Qed.

(* Extend the elementary equations above by n untouched wires. The
   explicit congruences also handle convertible but differently written
   endpoints [2 + n] and [S (S n)]. *)
Local Ltac expand_pad n :=
  first [reflexivity | exact (pad_B n) | exact (pad_C n) | exact (pad_V n)
        | exact (pad_lift n X) | exact (pad_lift n M) | exact (pad_lift n U)
        | match goal with |- pad _ (?f ∘ ?g) ≈ _ =>
            eapply transitivity; [exact (pad_comp n f g)|apply compose_respects; expand_pad n]
          end ].
Local Ltac extend_by n H :=
  let K := fresh in
  assert (K := pad_respects n _ _ H);
  eapply transitivity; [|eapply transitivity; [exact K|expand_pad n]];
  symmetry; expand_pad n.

Lemma B_assoc n : B n ∘ B (S n) ≈ B n ∘ lift (B n).
Proof. extend_by n M_assoc. Qed.
Lemma C_B n : C n ∘ B (S n) ≈ lift (B n) ∘ C (S n) ∘ lift (C n).
Proof. extend_by n X_M. Qed.
Lemma C_lift_B n : C n ∘ lift (B n) ≈ B (S n) ∘ lift (C n) ∘ C (S n).
Proof. extend_by n X_lift_M. Qed.
Lemma C_YB n : C (S n) ∘ lift (C n) ∘ C (S n) ≈ lift (C n) ∘ C (S n) ∘ lift (C n).
Proof. extend_by n X_YB. Qed.
Lemma B_C n : B n ∘ C n ≈ B n.
Proof. extend_by n M_X. Qed.
Lemma C_invol n : C n ∘ C n ≈ @id D (S (S n)).
Proof. transitivity (pad n (@id D 2)); [extend_by n X_invol|exact (par_id 2 n)]. Qed.
Lemma B_V n : B n ∘ V (S n) ≈ @id D (S n).
Proof. transitivity (pad n (@id D 1)); [extend_by n M_U|exact (par_id 1 n)]. Qed.
Lemma C_V n : C n ∘ V (S n) ≈ lift (V n).
Proof.
  assert (H : X ∘ pad 1 U ≈ lift U).
  { unfold pad; rewrite <- X_U, comp_assoc, X_invol; apply id_left. }
  extend_by n H.
Qed.

Lemma lift_twice {m n} (f : m ~{D}~> n) : lift (lift f) ≈ @id D 2 ⊞ f.
Proof.
  transitivity (lift (@id D 1) ⊞ f); [symmetry; exact (lift_par (@id D 1) f)|].
  now rewrite lift_id.
Qed.
Lemma B_slide {m n} (f : m ~{D}~> n) : B n ∘ lift (lift f) ≈ lift f ∘ B m.
Proof.
  rewrite lift_twice.
  transitivity ((M ∘ @id D 2) ⊞ (@id D n ∘ f)); [symmetry; exact (par_comp M (@id D 2) (@id D n) f)|].
  transitivity ((@id D 1 ∘ M) ⊞ (f ∘ @id D m)); [now rewrite !id_left, !id_right|].
  exact (par_comp (@id D 1) M f (@id D m)).
Qed.
Lemma C_slide {m n} (f : m ~{D}~> n) : C n ∘ lift (lift f) ≈ lift (lift f) ∘ C m.
Proof.
  rewrite lift_twice.
  transitivity ((X ∘ @id D 2) ⊞ (@id D n ∘ f)); [symmetry; exact (par_comp X (@id D 2) (@id D n) f)|].
  transitivity ((@id D 2 ∘ X) ⊞ (f ∘ @id D m)); [now rewrite !id_left, !id_right|].
  exact (par_comp (@id D 2) X f (@id D m)).
Qed.

Lemma A_first n : A (@Fin.F1 n) ≈ B n.
Proof. exact (A_head n). Qed.
Lemma A_next {n} (i : Fin.t n) : A (Fin.FS i) ≈ lift (A i) ∘ C n.
Proof. exact (A_tail i). Qed.

Lemma A_unit {n} (i : Fin.t n) : A i ∘ V n ≈ @id D n.
Proof.
  induction i as [n | n i IH].
  - rewrite A_first; apply B_V.
  - rewrite A_next, <- comp_assoc, C_V, <- lift_comp, IH; apply lift_id.
Qed.

Lemma A_assoc {n} (i : Fin.t n) : A i ∘ B n ≈ A i ∘ lift (A i).
Proof.
  induction i as [n | n i IH].
  - rewrite A_first; apply B_assoc.
  - rewrite A_next, lift_comp, <- !comp_assoc.
    rewrite C_B, (comp_assoc (C n)), C_slide, !comp_assoc.
    rewrite <- (lift_comp (A i) (B n)), IH, lift_comp; reflexivity.
Qed.

Lemma A_first_next {n} (j : Fin.t n) :
  B n ∘ lift (A (Fin.FS j)) ∘ C (S n) ≈ A (Fin.FS j) ∘ lift (B n).
Proof.
  rewrite A_next, lift_comp, !comp_assoc, B_slide.
  rewrite <- !comp_assoc, C_lift_B, <- !comp_assoc; reflexivity.
Qed.

(* Attachments at any two slots commute up to crossing their inputs.
   The coincident head case uses commutativity; the two-successor case
   transports the inductive hypothesis through Yang--Baxter. *)
Lemma A_exchange {n} (i j : Fin.t n) :
  A i ∘ lift (A j) ∘ C n ≈ A j ∘ lift (A i).
Proof.
  revert j; induction i as [n | n i IH]; intro j; pattern j; apply (Fin.caseS' j).
  - rewrite A_first, <- B_assoc, <- comp_assoc, B_C; reflexivity.
  - intro k; rewrite A_first; apply A_first_next.
  - rewrite A_first, <- (A_first_next i), <- comp_assoc, C_invol; apply id_right.
  - intro k; rewrite !A_next, !lift_comp, <- !comp_assoc.
    rewrite !(@comp_assoc D _ _ _ _ (C n) (lift (lift _))), !C_slide.
    rewrite <- !comp_assoc, (comp_assoc (C (S n)) (lift (C n))), C_YB, !comp_assoc.
    rewrite <- (lift_comp (A i) (lift (A k))), <- (lift_comp _ (C n)), IH, lift_comp.
    reflexivity.
Qed.

Lemma V_slide {m n} (f : m ~{D}~> n) : lift f ∘ V m ≈ V n ∘ f.
Proof.
  transitivity (U ⊞ f).
  - transitivity (U ⊞ (f ∘ @id D m)); [exact (lift_U_slide f (@id D m))|now rewrite id_right].
  - transitivity ((U ∘ @id D 0) ⊞ (@id D n ∘ f)); [now rewrite id_left, id_right|].
    eapply transitivity; [exact (par_comp U (@id D 0) (@id D n) f)|].
    apply compose_respects; [reflexivity|].
    split.
    + exact (@TEW_termeq FrobSMT _ _ _ _ (@TE_tens_id0_left FrobSig m n (fst f))).
    + exact (@TEW_termeq FrobSMT _ _ _ _ (@TE_tens_id0_left FrobSig n m (snd f))).
Qed.
Lemma E_step n : E (S n) ≈ V n ∘ E n.
Proof.
  transitivity (lift (E n) ∘ V 0); [|apply V_slide].
  symmetry; transitivity (U ⊞ (E n ∘ @id D 0)); [exact (lift_U_slide (E n) (@id D 0))|].
  now rewrite id_right.
Qed.

Lemma R_E {m n} (f : Fin.t m -> Fin.t n) : R f ∘ E m ≈ E n.
Proof.
  induction m as [|m IH].
  - rewrite R_empty; apply id_right.
  - rewrite R_cons, E_step, !comp_assoc, <- (comp_assoc (A _)), V_slide.
    rewrite !comp_assoc, A_unit, id_left; apply IH.
Qed.

(** Routing preserves a single attachment. Hitting the first input of
    the second table uses associativity at its output. Hitting a later
    input uses the exchange law, whether or not the two outputs coincide. *)
Lemma R_attach {m n} (i : Fin.t m) (g : Fin.t m -> Fin.t n) :
  R g ∘ A i ≈ A (g i) ∘ lift (R g).
Proof.
  induction i as [m | m i IH].
  - rewrite R_cons, A_first, lift_comp.
    rewrite <- comp_assoc, <- B_slide, !comp_assoc, A_assoc; reflexivity.
  - rewrite R_cons, A_next, !lift_comp, !comp_assoc.
    rewrite <- (comp_assoc (A (g Fin.F1))), <- lift_comp, IH, lift_comp.
    rewrite <- !comp_assoc, <- C_slide, !comp_assoc, A_exchange; reflexivity.
Qed.

Theorem R_comp {a b c} (f : Fin.t a -> Fin.t b) (g : Fin.t b -> Fin.t c) :
  R (fun i => g (f i)) ≈ R g ∘ R f.
Proof.
  induction a as [|a IH].
  - rewrite (R_empty f), (R_empty (fun i => g (f i))). symmetry; apply R_E.
  - rewrite (R_cons (fun i => g (f i))), (R_cons f), IH, lift_comp.
    now rewrite !comp_assoc, R_attach.
Qed.
End RouteComposition.

Lemma presented_forward_comp {a b c} (f : Fin.t a -> Fin.t b) (g : Fin.t b -> Fin.t c) :
  presented_forward (fun i => g (f i)) ≈[FP] presented_forward g ∘[FP] presented_forward f.
Proof. exact (fst (RouteComposition.R_comp f g)). Qed.
Lemma presented_backward_comp {a b c} (f : Fin.t a -> Fin.t b) (g : Fin.t b -> Fin.t c) :
  presented_backward (fun i => g (f i)) ≈[FP] presented_backward f ∘[FP] presented_backward g.
Proof. exact (snd (RouteComposition.R_comp f g)). Qed.
