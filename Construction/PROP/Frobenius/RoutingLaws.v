Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Logic.Eqdep_dec.
Require Import Stdlib.Lists.List.
Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Construction.Product.
Require Import Category.Construction.Opposite.
Require Import Category.Functor.Bifunctor.
Require Import Category.Structure.Monoidal.
Require Import Category.Structure.Monoidal.Strict.
Require Import Category.Structure.Cocartesian.
Require Import Category.Structure.Monoidal.Braided.
Require Import Category.Construction.Quotient.
Require Import Category.Construction.Cospan.Category.
Require Import Category.Construction.Cospan.Hypergraph.
Require Import Category.Construction.PROP.Term.
Require Import Category.Construction.PROP.TermEq.
Require Import Category.Construction.PROP.Presentation.
Require Import Category.Construction.PROP.Frobenius.Presentation.
Require Import Category.Construction.PROP.Frobenius.Interpretation.
Require Import Category.Construction.PROP.Frobenius.Algebra.
Require Import Category.Construction.PROP.Frobenius.SpiderImage.
Require Import Category.Construction.PROP.Frobenius.Fullness.
Require Import Category.Instance.FinSet.
Require Import Category.Instance.FinSet.Skeleton.
Require Import Category.Instance.FinSet.Cospan.Operad.
Local Open Scope nat_scope.

(** * Syntactic laws of the chosen finite-cospan section

    Recurse on the actual terms chosen in [Fullness], not on their
    interpretations. The table step [R_cons] attaches an input to one
    output. Prefixing an unused output commutes with the attachment by
    naturality of the swap; this yields [R_skip] and [R_id]. Extending
    an attachment by a suffix of untouched wires then gives [R_cover].

    The resulting section preserves tensor up to [≈] in FP.
    This does not yet identify presentations of isomorphic cospans, or
    show that pushout composition is sent to composition in FP. *)

Module RoutePairs.
Import FrobRouting.

(* Work simultaneously on the forward and backward diagrams, composing
   the latter in reverse order. *)
Local Notation "'P'" := (FP ∏ (FP^op))%category.
Definition D : Category := {|
  obj := nat;
  hom := fun a b => @hom P (a,a) (b,b);
  homset := fun a b => @homset P (a,a) (b,b);
  id := fun a => @id P (a,a);
  compose := fun a b c => @compose P (a,a) (b,b) (c,c);
  compose_respects := fun a b c => @compose_respects P (a,a) (b,b) (c,c);
  id_left := fun a b => @id_left P (a,a) (b,b);
  id_right := fun a b => @id_right P (a,a) (b,b);
  comp_assoc := fun a b c d => @comp_assoc P (a,a) (b,b) (c,c) (d,d);
  comp_assoc_sym := fun a b c d => @comp_assoc_sym P (a,a) (b,b) (c,c) (d,d)
|}.

Definition par {a b c d : nat} (f : a ~{D}~> b) (g : c ~{D}~> d) :
    (a+c)%nat ~{D}~> (b+d)%nat :=
  (bimap[@tensor FP FPM] (fst f) (fst g), bimap[@tensor FP FPM] (snd f) (snd g)).
Local Infix "⊞" := par (at level 30, right associativity).
#[local] Instance par_respects {a b c d} : Proper (equiv ==> equiv ==> equiv) (@par a b c d).
Proof.
  intros f f' [H K] g g' [L M]; split.
  - exact (@bimap_respects _ _ _ (@tensor FP FPM) a b c d _ _ H _ _ L).
  - exact (@bimap_respects _ _ _ (@tensor FP FPM) b a d c _ _ K _ _ M).
Qed.
Lemma par_comp {a b c d e f : nat} (g : b ~{D}~> c) (h : a ~{D}~> b)
    (i : e ~{D}~> f) (j : d ~{D}~> e) :
    (g ∘ h) ⊞ (i ∘ j) ≈ g ⊞ i ∘ h ⊞ j.
Proof.
  split.
  - exact (@bimap_comp _ _ _ (@tensor FP FPM) a b c f d e (fst g) (fst h) (fst i) (fst j)).
  - exact (@bimap_comp _ _ _ (@tensor FP FPM) c b a d f e (snd h) (snd g) (snd j) (snd i)).
Qed.
Lemma par_id (a b : nat) : @id D a ⊞ @id D b ≈ @id D (a+b)%nat.
Proof. split; exact (@bimap_id_id _ _ _ (@tensor FP FPM) a b). Qed.

Definition lift {a b : nat} (f : a ~{D}~> b) : S a ~{D}~> S b := @id D 1 ⊞ f.
#[local] Instance lift_respects {a b} : Proper (equiv ==> equiv) (@lift a b).
Proof. intros x y H; unfold lift; now rewrite H. Qed.
Lemma lift_id n : lift (@id D n) ≈ @id D (S n).
Proof. apply (par_id 1 n). Qed.

Definition wires {m n} {f : Fin.t m -> Fin.t n} (r : Routing f) : m ~{D}~> n :=
  (forward r, backward r).
Definition R {m n} (f : Fin.t m -> Fin.t n) : m ~{D}~> n := wires (route f).
Definition A {n} (i : Fin.t n) : S n ~{D}~> n := wires (attach i).
Definition U : 0 ~{D}~> 1 := wires (constant 0).
Definition M : 2 ~{D}~> 1 := wires (constant 2).
Definition X : 2 ~{D}~> 2 := (tm_swap,tm_swap).
Definition cross n := X ⊞ @id D n.
Fixpoint E n : 0 ~{D}~> n := match n with O => @id D 0 | S k => U ⊞ E k end.

Lemma A_head n : A (@Fin.F1 n) ≈ M ⊞ @id D n.
Proof. reflexivity. Qed.
Lemma A_tail {n} (i : Fin.t n) : A (Fin.FS i) ≈ lift (A i) ∘ cross n.
Proof.
  assert (H : wires exchange ≈ X) by (split; exact exchange_term_swap).
  unfold cross; rewrite <- H; reflexivity.
Qed.

Lemma R_empty {n} (f : Fin.t 0 -> Fin.t n) : R f ≈ E n.
Proof.
  induction n as [|n IH]; [reflexivity|].
  change (U ⊞ R (fun i : Fin.t 0 => Fin.case0 (fun _ => Fin.t n) i) ≈ U ⊞ E n).
  apply par_respects; [reflexivity|apply IH].
Qed.
(* The list recursion carries a proof that its tail is the enumeration of
   the restricted function. Eliminate the table equality, not its proof. *)
Lemma table_unique {m n} (f : Fin.t m -> Fin.t n) xs (H : xs = List.map f (fin_enum m)) :
  wires (table xs f H) ≈ R f.
Proof. subst xs; reflexivity. Qed.
Lemma R_cons {m n} (f : Fin.t (S m) -> Fin.t n) :
  R f ≈ A (f Fin.F1) ∘ lift (R (fun j => f (Fin.FS j))).
Proof.
  unfold R, route at 1.
  cbn [table fin_enum List.map list_rect].
  match goal with |- wires (reindex (serial (parallel _ ?r) _) _) ≈ _ =>
    change (A (f Fin.F1) ∘ lift (wires r) ≈ A (f Fin.F1) ∘ lift (R (fun j => f (Fin.FS j))))
  end.
  apply compose_respects; [reflexivity|apply lift_respects].
  match goal with |- wires (?t ?xs _ _ ?H) ≈ _ =>
    exact (table_unique (fun j => f (Fin.FS j)) xs H)
  end.
Qed.

Lemma R_pointwise {m n} (f g : Fin.t m -> Fin.t n) (H : forall i, f i = g i) :
  R f ≈ R g.
Proof.
  induction m as [|m IH].
  - rewrite !R_empty; reflexivity.
  - rewrite (R_cons f), (R_cons g), (H Fin.F1).
    apply compose_respects; [reflexivity|apply lift_respects, IH; intro i; apply H].
Qed.

Lemma U_gen : U ≈[D] (tm_eta,tm_epsilon).
Proof.
  unfold U, wires, constant, spider_term; cbn [forward backward].
  rewrite (UIP_dec Nat.eq_dec (presented_power_arity 0) eq_refl).
  rewrite (UIP_dec Nat.eq_dec (presented_power_arity 1) eq_refl).
  split.
  - change (from (@unit_right FP FPM 1) ∘[FP] tm_eta ≈[FP] tm_eta).
    now rewrite fpr_from_id, id_left.
  - change (tm_epsilon ∘[FP] to (@unit_right FP FPM 1) ≈[FP] tm_epsilon).
    now rewrite fpr_id, id_right.
Qed.

Lemma M_gen : M ≈[D] (tm_mu,tm_delta).
Proof.
  unfold M, wires, constant, spider_term; cbn [forward backward].
  rewrite (UIP_dec Nat.eq_dec (presented_power_arity 2) eq_refl).
  rewrite (UIP_dec Nat.eq_dec (presented_power_arity 1) eq_refl).
  split.
  - change (from (@unit_right FP FPM 1) ∘[FP] (tm_mu ∘[FP]
       bimap[@tensor FP FPM] (@id FP 1) (to (@unit_right FP FPM 1))) ≈[FP] tm_mu).
    now rewrite fpr_from_id, fpr_id, bimap_id_id, id_left, id_right.
  - change ((bimap[@tensor FP FPM] (@id FP 1) (from (@unit_right FP FPM 1))
       ∘[FP] tm_delta) ∘[FP] to (@unit_right FP FPM 1) ≈[FP] tm_delta).
    now rewrite fpr_from_id, fpr_id, bimap_id_id, id_left, id_right.
Qed.

Lemma M_X : M ∘ X ≈ M.
Proof. rewrite M_gen; split; apply TEW_ax; constructor. Qed.
Lemma M_U : M ∘ U ⊞ @id D 1 ≈ @id D 1.
Proof. rewrite M_gen, U_gen; split; apply TEW_ax; constructor. Qed.

Lemma X_U : X ∘ lift U ≈ U ⊞ @id D 1.
Proof.
  rewrite U_gen.
  assert (B : @T_braid FrobSig 1 0 ≈[FP] @id FP 1).
  { pose proof (@TEW_termeq FrobSMT _ _ _ _ (@TE_braid_invol FrobSig 0 1)) as H.
    change (@T_braid FrobSig 1 0 ∘[FP] @T_braid FrobSig 0 1 ≈[FP] @id FP 1) in H.
    assert (B' : @T_braid FrobSig 0 1 ≈[FP] @id FP 1) by exact fp_braid01_id.
    rewrite B', id_right in H; exact H. }
  split.
  - pose proof (@TEW_termeq FrobSMT _ _ _ _ (@TE_braid_natural FrobSig 1 1 0 1 tm_one tm_eta)) as H.
    change (bimap[@tensor FP FPM] tm_eta tm_one ∘[FP] @T_braid FrobSig 1 0
     ≈[FP] tm_swap ∘[FP] bimap[@tensor FP FPM] tm_one tm_eta) in H.
    rewrite B, id_right in H; symmetry; exact H.
  - pose proof (@TEW_termeq FrobSMT _ _ _ _ (@TE_braid_natural FrobSig 1 0 1 1 tm_epsilon tm_one)) as H.
    change (bimap[@tensor FP FPM] tm_one tm_epsilon ∘[FP] tm_swap
     ≈[FP] @T_braid FrobSig 0 1 ∘[FP] bimap[@tensor FP FPM] tm_epsilon tm_one) in H.
    assert (B' : @T_braid FrobSig 0 1 ≈[FP] @id FP 1) by exact fp_braid01_id.
    rewrite B', id_left in H; exact H.
Qed.

Lemma M_lift_U : M ∘ lift U ≈ @id D 1.
Proof. rewrite <- (M_X) at 1; now rewrite <- comp_assoc, X_U, M_U. Qed.

(* The first factor has concrete input and output widths, so the two
   bracketings of a triple tensor have convertible arities. *)
Local Ltac assoc_at a b c d f g h :=
  let H := fresh in
  pose proof (@TE_tens_assoc FrobSig a b c d _ _ f g h) as H;
  rewrite (UIP_dec Nat.eq_dec (eq_sym (Nat.add_assoc a c _)) eq_refl) in H;
  try rewrite (UIP_dec Nat.eq_dec (eq_sym (Nat.add_assoc b d _)) eq_refl) in H;
  exact (@TEW_termeq FrobSMT _ _ _ _ H).

Lemma lift_par {a b c d} (f : a ~{D}~> b) (g : c ~{D}~> d) :
    lift f ⊞ g ≈ lift (f ⊞ g).
Proof.
  split.
  - assoc_at 1 1 a b tm_one (fst f) (fst g).
  - assoc_at 1 1 b a tm_one (snd f) (snd g).
Qed.
Lemma U_lift_par {m n} (f : m ~{D}~> n) : (U ⊞ @id D 1) ⊞ f ≈ U ⊞ lift f.
Proof.
  split.
  - assoc_at 0 1 1 1 (fst U) tm_one (fst f).
  - assoc_at 1 0 1 1 (snd U) tm_one (snd f).
Qed.

Lemma cross_U {m n} (f : m ~{D}~> n) :
  cross n ∘ lift (U ⊞ f) ≈ U ⊞ lift f.
Proof.
  rewrite <- (lift_par U f), <- U_lift_par.
  transitivity ((X ∘ lift U) ⊞ (@id D n ∘ f)).
  - symmetry; exact (par_comp X (lift U) (@id D n) f).
  - now rewrite X_U, id_left.
Qed.
Lemma lift_U_slide {a b c} (g : b ~{D}~> c) (f : a ~{D}~> b) :
  lift g ∘ U ⊞ f ≈ U ⊞ (g ∘ f).
Proof.
  transitivity ((@id D 1 ∘ U) ⊞ (g ∘ f)).
  - symmetry; exact (par_comp (@id D 1) U g f).
  - now rewrite id_left.
Qed.

Lemma R_skip {m n} (f : Fin.t m -> Fin.t n) :
  R (fun i => Fin.FS (f i)) ≈ U ⊞ R f.
Proof.
  induction m as [|m IH].
  - now rewrite !R_empty.
  - rewrite (R_cons (fun i => Fin.FS (f i))), (R_cons f), A_tail, IH.
    rewrite <- comp_assoc.
    eapply transitivity.
    + apply compose_respects; [reflexivity|exact (cross_U (R (fun i => f (Fin.FS i))))].
    + exact (lift_U_slide (A (f Fin.F1)) (lift (R (fun i => f (Fin.FS i))))).
Qed.

Lemma R_id n : R (fun i : Fin.t n => i) ≈ @id D n.
Proof.
  induction n as [|n IH].
  - reflexivity.
  - rewrite R_cons, (R_skip (fun i : Fin.t n => i)), IH, A_head.
    eapply transitivity.
    { apply compose_respects; [reflexivity|symmetry; exact (lift_par U (@id D n))]. }
    transitivity ((M ∘ lift U) ⊞ (@id D n ∘ @id D n)).
    + symmetry; exact (par_comp M (lift U) (@id D n) (@id D n)).
    + rewrite M_lift_U, id_left; apply (par_id 1 n).
Qed.

(* Identities, the binary multiplication and the symmetry can be extended
   by arbitrary suffixes without transporting the result: their leftmost
   widths are concrete. *)
Lemma M_par n d : (M ⊞ @id D n) ⊞ @id D d ≈ M ⊞ @id D (n+d)%nat.
Proof.
  transitivity (M ⊞ (@id D n ⊞ @id D d)); [|now rewrite par_id].
  split.
  - assoc_at 2 1 n n (fst M) (@id FP n) (@id FP d).
  - assoc_at 1 2 n n (snd M) (@id FP n) (@id FP d).
Qed.
Lemma cross_par n d : cross n ⊞ @id D d ≈ cross (n+d)%nat.
Proof.
  unfold cross; transitivity (X ⊞ (@id D n ⊞ @id D d)); [|now rewrite par_id].
  split; assoc_at 2 2 n n tm_swap (@id FP n) (@id FP d).
Qed.
Lemma A_left {n} (i : Fin.t n) d : A (Fin.L d i) ≈ A i ⊞ @id D d.
Proof.
  induction i as [n|n i IH].
  - rewrite A_head. symmetry; exact (M_par n d).
  - change (A (Fin.FS (Fin.L d i)) ≈ A (Fin.FS i) ⊞ @id D d).
    rewrite !A_tail, IH.
    transitivity ((lift (A i) ⊞ @id D d) ∘ (cross n ⊞ @id D d)).
    + apply compose_respects; symmetry; [exact (lift_par (A i) (@id D d))|exact (cross_par n d)].
    + transitivity ((lift (A i) ∘ cross n) ⊞ (@id D d ∘ @id D d)).
      * symmetry; exact (par_comp (lift (A i)) (cross n) (@id D d) (@id D d)).
      * now rewrite id_left.
Qed.

Lemma E_par {c d} (n : nat) (g : c ~{D}~> d) :
  E (S n) ⊞ g ≈ U ⊞ (E n ⊞ g).
Proof.
  split.
  - assoc_at 0 1 0 n (fst U) (fst (E n)) (fst g).
  - assoc_at 1 0 n 0 (snd U) (snd (E n)) (snd g).
Qed.
Lemma R_right {c d} (n : nat) (g : Fin.t c -> Fin.t d) :
  R (fun i => Fin.R n (g i)) ≈ E n ⊞ R g.
Proof.
  induction n as [|n IH].
  - symmetry; split.
    + exact (@TEW_termeq FrobSMT _ _ _ _ (@TE_tens_id0_left FrobSig c d (fst (R g)))).
    + exact (@TEW_termeq FrobSMT _ _ _ _ (@TE_tens_id0_left FrobSig d c (snd (R g)))).
  - change (R (fun i => Fin.FS (Fin.R n (g i))) ≈ E (S n) ⊞ R g).
    rewrite R_skip, IH. symmetry; apply E_par.
Qed.

Definition sum_map {a b c d} (f : Fin.t a -> Fin.t b) (g : Fin.t c -> Fin.t d) :=
  @cover FinSet FinSet_Cocartesian a b c d f g.
Lemma R_cover {a b c d} (f : Fin.t a -> Fin.t b) (g : Fin.t c -> Fin.t d) :
  R (sum_map f g) ≈ R f ⊞ R g.
Proof.
  induction a as [|a IH].
  - rewrite (R_empty f). exact (R_right b g).
  - rewrite (R_cons (sum_map f g)), (R_cons f).
    transitivity (A (Fin.L d (f Fin.F1)) ∘ lift (R (sum_map (fun i => f (Fin.FS i)) g))).
    { apply compose_respects; [reflexivity|apply lift_respects, R_pointwise].
      intro i; unfold sum_map; simpl; destruct (@fin_split a c i); reflexivity. }
    rewrite A_left, IH.
    eapply transitivity.
    { apply compose_respects; [reflexivity|symmetry; exact (lift_par (R (fun i => f (Fin.FS i))) (R g))]. }
    transitivity ((A (f Fin.F1) ∘ lift (R (fun i => f (Fin.FS i)))) ⊞ (@id D d ∘ R g)).
    + symmetry; exact (par_comp (A (f Fin.F1)) (lift (R (fun i => f (Fin.FS i)))) (@id D d) (R g)).
    + now rewrite id_left.
Qed.

Local Ltac drop_empty a b f :=
  let H := fresh in
  pose proof (@TE_tens_id0_right FrobSig a b f) as H;
  rewrite (UIP_dec Nat.eq_dec (Nat.add_0_r a) eq_refl) in H;
  try rewrite (UIP_dec Nat.eq_dec (Nat.add_0_r b) eq_refl) in H;
  exact (@TEW_termeq FrobSMT _ _ _ _ H).

Lemma R_nullary (f : Fin.t 0 -> Fin.t 1) : R f ≈[D] (tm_eta,tm_epsilon).
Proof.
  rewrite R_empty. transitivity U; [|apply U_gen].
  split; [drop_empty 0 1 (fst U)|drop_empty 1 0 (snd U)].
Qed.
Lemma R_binary (f : Fin.t 2 -> Fin.t 1) : R f ≈[D] (tm_mu,tm_delta).
Proof.
  assert (H : R (fun i : Fin.t 1 => f (Fin.FS i)) ≈ @id D 1).
  { transitivity (R (fun i : Fin.t 1 => i)); [|apply R_id].
    apply R_pointwise; intro i. rewrite (fin1_unique i); apply fin1_unique. }
  rewrite R_cons, H, lift_id, id_right, (fin1_unique (f Fin.F1)), A_head.
  transitivity M; [|apply M_gen].
  split; [drop_empty 2 1 (fst M)|drop_empty 1 2 (snd M)].
Qed.
End RoutePairs.

Lemma presented_forward_pointwise {m n} (f g : Fin.t m -> Fin.t n) (H : forall i, f i = g i) :
  presented_forward f ≈[FP] presented_forward g.
Proof. exact (fst (RoutePairs.R_pointwise f g H)). Qed.
Lemma presented_backward_pointwise {m n} (f g : Fin.t m -> Fin.t n) (H : forall i, f i = g i) :
  presented_backward f ≈[FP] presented_backward g.
Proof. exact (snd (RoutePairs.R_pointwise f g H)). Qed.

Lemma presented_forward_id (n : nat) : presented_forward (@id FinSet n) ≈[FP] @id FP n.
Proof. exact (fst (RoutePairs.R_id n)). Qed.
Lemma presented_backward_id (n : nat) : presented_backward (@id FinSet n) ≈[FP] @id FP n.
Proof. exact (snd (RoutePairs.R_id n)). Qed.

Lemma presented_cospan_id (n : nat) : presented_cospan (@id FinSetCospan n) ≈[FP] @id FP n.
Proof.
  change (presented_backward (@id FinSet n) ∘[FP] presented_forward (@id FinSet n) ≈[FP] @id FP n).
  now rewrite presented_backward_id, presented_forward_id, id_left.
Qed.

Lemma presented_forward_cover {a b c d} (f : Fin.t a -> Fin.t b) (g : Fin.t c -> Fin.t d) :
  presented_forward (@cover FinSet FinSet_Cocartesian a b c d f g) ≈[FP]
  bimap[@tensor FP FPM] (presented_forward f) (presented_forward g).
Proof. exact (fst (RoutePairs.R_cover f g)). Qed.
Lemma presented_backward_cover {a b c d} (f : Fin.t a -> Fin.t b) (g : Fin.t c -> Fin.t d) :
  presented_backward (@cover FinSet FinSet_Cocartesian a b c d f g) ≈[FP]
  bimap[@tensor FP FPM] (presented_backward f) (presented_backward g).
Proof. exact (snd (RoutePairs.R_cover f g)). Qed.

Lemma presented_cospan_tensor {a b c d : nat} (s : a ~{FinSetCospan}~> b) (t : c ~{FinSetCospan}~> d) :
  presented_cospan (@cospan_tensor FinSet FinSet_Cocartesian a b c d s t) ≈[FP]
  bimap[@tensor FP FPM] (presented_cospan s) (presented_cospan t).
Proof.
  destruct s as [p f g], t as [q h k].
  unfold presented_cospan; cbn [cospan_tensor cospan_in1 cospan_in2].
  rewrite bimap_comp.
  apply compose_respects; [exact (presented_backward_cover g k)|exact (presented_forward_cover f h)].
Qed.

Lemma presented_cospan_generator {m n : nat} (g : FrobeniusGen m n) :
  presented_cospan (fmap[FrobInterp] (@T_gen FrobSig m n g)) ≈[FP] @T_gen FrobSig m n g.
Proof.
  destruct g.
  - transitivity (@id FP 1 ∘[FP] tm_mu); [|apply id_left].
    apply compose_respects; [apply presented_backward_id|].
    exact (fst (RoutePairs.R_binary (@cospan_in1 FinSet 2 1
                  (@cospan_scfa_mu FinSet FinSet_Cocartesian 1)))).
  - transitivity (@id FP 1 ∘[FP] tm_eta); [|apply id_left].
    apply compose_respects; [apply presented_backward_id|].
    exact (fst (RoutePairs.R_nullary (@cospan_in1 FinSet 0 1
                  (@cospan_scfa_eta FinSet FinSet_Initial 1)))).
  - transitivity (tm_delta ∘[FP] @id FP 1); [|apply id_right].
    apply compose_respects; [|apply presented_forward_id].
    exact (snd (RoutePairs.R_binary (@cospan_in2 FinSet 1 2
                  (@cospan_scfa_delta FinSet FinSet_Cocartesian 1)))).
  - transitivity (tm_epsilon ∘[FP] @id FP 1); [|apply id_right].
    apply compose_respects; [|apply presented_forward_id].
    exact (snd (RoutePairs.R_nullary (@cospan_in2 FinSet 1 0
                  (@cospan_scfa_epsilon FinSet FinSet_Initial 1)))).
Qed.
