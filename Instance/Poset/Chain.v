Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Adjunction.
Require Import Category.Structure.Thin.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Ordinal.
Require Import Category.Instance.Proset.Galois.
Require Import Category.Instance.Proset.Order.
Require Import Category.Structure.Limit.Finite.
Require Import Category.Instance.FinSet.Subsets.

From Stdlib Require Import Arith.PeanoNat Relations.Relation_Definitions Lia.

(** * Finite chains and non-crossing adjunctions

    Fong and Spivak, Seven Sketches in Compositionality, §1.4.1,
    Exercise 1.99 and Remark 1.100 (printed pp. 27–28).

    Read the two rows from left to right. Split each dot into two ports:
    for the counterclockwise bends, the blue (downward) port is just left
    of the red (upward) port on BOTH rows. Thus blue comes first at the
    top iff p ≤ G q, and at the bottom iff F p ≤ q. Red comes first only
    for a STRICT inequality. A crossing is a reversal of port order, not
    necessarily a strict inversion of the dots: in the second picture
    the crossing arrows share their top dot. Within one colour there is
    no inversion, by monotonicity (the functors' actions on arrows).
    This is a combinatorial criterion, not a claim about arbitrary curves. *)

(** ** The order on the existing finite ordinals *)

(* [TotalOrder] takes a Prop-valued relation, so use the library's
   [thin_preorder]: inhabitation of the actual homs of [Ordinal n]. *)
#[export] Instance Chain_TotalOrder (n : nat) :
    TotalOrder (thin_preorder (Ordinal n)).
Proof.
  constructor.
  - exact (thin_PreOrder _).
  - intros x y [h] [k]; apply ord_obj_eq.
    exact (Nat.le_antisymm _ _ (le_t_to_le h) (le_t_to_le k)).
  - intros x y.
    destruct (@total_comparable _ _ nat_TotalOrder (ord_val x) (ord_val y)) as [h|h];
      [left|right]; exact (inhabits (le_t_of_le h)).
Defined.

(* Recover the Type-valued arrow without any choice principle: eliminate
   [inhabited] only into ordinary ≤, then use the ordinal's conversion. *)
Definition ordinal_hom_choice (n : nat) : HomChoice (Ordinal n).
Proof.
  intros x y h; apply le_t_of_le.
  destruct h as [f]; exact (le_t_to_le f).
Defined.

Definition ordinal_finite (n : nat) : FiniteObjects (Ordinal n) :=
  @Build_FiniteObjects (Ordinal n) n ord_of_fin fin_of_ord ord_of_fin_of_ord.

(** ** Comparing ports *)

Definition chain_strict {C : Category} (x y : C) : Type :=
  (x ~> y) ∧ ¬ (y ~> x).

Lemma same_direction_no_inversion {P Q : Category} (F : P ⟶ Q)
    {x y : P} (h : x ~> y) : ¬ chain_strict (F y) (F x).
Proof. intros [_ n]; exact (n (fmap[F] h)). Qed.

Definition ChainComparison (C : Category) : Type :=
  ∀ x y : C, (x ~> y) ∨ chain_strict y x.

(* Totality alone does not decide ≤: a comparison giving y ≤ x might
   be a tie. [fo_idx] reflects equality by [fo_rt], even if the finite
   enumeration repeats objects. Keep the split transparent for computation. *)
Definition finite_chain_compare {C : Category} {R : relation (obj[C])}
    (T : TotalOrder R) (E : FiniteObjects C)
    (order : ∀ x y : C, (x ~> y) ↔ R x y) : ChainComparison C.
Proof.
  intros x y; destruct (@total_comparable _ _ T x y) as [h|h].
  - left; exact (snd (order x y) h).
  - destruct (Fin.eq_dec (fo_idx E x) (fo_idx E y)) as [e|ne].
    + left; rewrite <- (fo_rt E x), <- (fo_rt E y), e; exact id.
    + right; split.
      * exact (snd (order y x) h).
      * intro k; apply ne; apply f_equal.
        exact (@total_antisym _ _ T x y (fst (order x y) k) h).
Defined.

Definition ordinal_compare (n : nat) : ChainComparison (Ordinal n) :=
  finite_chain_compare (Chain_TotalOrder n) (ordinal_finite n)
    (fun x y => (fun f => inhabits f, ordinal_hom_choice n x y)).

Section Crossing.
  Context {P Q : Category} (F : P ⟶ Q) (G : Q ⟶ P).

  Definition chain_crossing (p : P) (q : Q) : Type :=
    ((F p ~> q) ∧ chain_strict (G q) p) ∨
    ((p ~> G q) ∧ chain_strict q (F p)).

  Definition noncrossing : Prop := ∀ p q, ¬ chain_crossing p q.

  Lemma adjoint_noncrossing (A : F ⊣ G) : noncrossing.
  Proof.
    intros p q [[h [_ n]]|[h [_ n]]].
    - exact (n (to (@adj _ _ _ _ A p q) h)).
    - exact (n (from (@adj _ _ _ _ A p q) h)).
  Qed.

  Context (cp : ChainComparison P) (cq : ChainComparison Q).

  Definition noncrossing_transpose (H : noncrossing) (p : P) (q : Q) :
    (F p ~> q) ↔ (p ~> G q).
  Proof using cp cq.
    split; intro h.
    - destruct (cp p (G q)) as [k|k]; [exact k|].
      exact (False_rect _ (H p q (inl (h, k)))).
    - destruct (cq (F p) q) as [k|k]; [exact k|].
      exact (False_rect _ (H p q (inr (h, k)))).
  Defined.

  (* As in #380 the transpose is the content; thinness gives all the
     coherence. Here the functors are fixed, and the homs need not be Props. *)
  Definition noncrossing_adjoint (tp : Thin P) (tq : Thin Q)
      (H : noncrossing) : F ⊣ G.
  Proof using cp cq.
    unshelve refine (Build_Adjunction' (F:=F) (U:=G) _ _ _).
    - intros p q; unshelve econstructor.
      + refine {| morphism := fst (noncrossing_transpose H p q) |}.
        intros x y e; apply (thin_side_condition tp).
      + refine {| morphism := snd (noncrossing_transpose H p q) |}.
        intros x y e; apply (thin_side_condition tq).
      + intro x; apply (thin_side_condition tp).
      + intro x; apply (thin_side_condition tq).
    - intros; apply (thin_side_condition tp).
    - intros; apply (thin_side_condition tp).
  Defined.

  Definition noncrossing_iff_adjoint (tp : Thin P) (tq : Thin Q) :
    noncrossing ↔ (F ⊣ G) := (noncrossing_adjoint tp tq, adjoint_noncrossing).

  (** ** Finite decision procedure *)

  Definition noncrossing_atb (p : P) (q : Q) : bool :=
    match cp p (G q), cq (F p) q with
    | inl _, inl _ | inr _, inr _ => true
    | _, _ => false
    end.

  Lemma noncrossing_atb_spec (p : P) (q : Q) :
    noncrossing_atb p q = true <-> ¬ chain_crossing p q.
  Proof.
    unfold noncrossing_atb; destruct (cp p (G q)) as [a|a], (cq (F p) q) as [b|b].
    - split; [intros _ [[_ [_ n]]|[_ [_ n]]]; contradiction | reflexivity].
    - split; [discriminate | intro h; destruct (h (inr (a, b)))].
    - split; [discriminate | intro h; destruct (h (inl (b, a)))].
    - destruct a as [_ na], b as [_ nb].
      split; [intros _ [[h _]|[h _]]; contradiction | reflexivity].
  Qed.

  Context (enumP : FiniteObjects P) (enumQ : FiniteObjects Q).

  Definition noncrossingb : bool :=
    fin_allb (fo_size enumP) (fun i =>
      fin_allb (fo_size enumQ) (fun j => noncrossing_atb (fo_obj enumP i) (fo_obj enumQ j))).

  Theorem noncrossingb_spec : noncrossingb = true <-> noncrossing.
  Proof.
    unfold noncrossingb; split.
    - intros h p q; apply (proj1 (noncrossing_atb_spec p q)).
      rewrite <- (fo_rt enumP p), <- (fo_rt enumQ q).
      exact (fin_allb_forall _ _ (fin_allb_forall _ _ h (fo_idx enumP p)) (fo_idx enumQ q)).
    - intro h; apply fin_forall_allb; intro i; apply fin_forall_allb; intro j.
      exact (proj2 (noncrossing_atb_spec _ _) (h _ _)).
  Qed.

  Definition chain_adjunction_dec (tp : Thin P) (tq : Thin Q) :
    (F ⊣ G) ∨ ¬ (F ⊣ G).
  Proof using cp cq enumP enumQ.
    destruct noncrossingb eqn:h.
    - left; exact (noncrossing_adjoint tp tq (proj1 noncrossingb_spec h)).
    - right; intro A.
      rewrite (proj2 noncrossingb_spec (adjoint_noncrossing A)) in h; discriminate.
  Defined.
End Crossing.

(** ** Arbitrary finite total orders in the sense of Proset/Order.v *)

Definition total_order_compare {A : Type} {R : relation A} (T : TotalOrder R)
    (E : FiniteObjects (TotalOrder_Category T)) :
    ChainComparison (TotalOrder_Category T) :=
  @finite_chain_compare (TotalOrder_Category T) R T E (fun _ _ => (fun h => h, fun h => h)).

Definition finite_total_noncrossing_iff_adjoint
    {A B : Type} {R : relation A} {S : relation B} (T : TotalOrder R) (U : TotalOrder S)
    (enumP : FiniteObjects (TotalOrder_Category T))
    (enumQ : FiniteObjects (TotalOrder_Category U))
    (F : TotalOrder_Category T ⟶ TotalOrder_Category U)
    (G : TotalOrder_Category U ⟶ TotalOrder_Category T) :
  noncrossing F G ↔ (F ⊣ G).
Proof.
  exact (noncrossing_iff_adjoint F G (total_order_compare T enumP) (total_order_compare U enumQ)
    (TotalOrder_Category_thin T) (TotalOrder_Category_thin U)).
Defined.

(** ** Exercise 1.99 *)

(* Book labels are one-based. Both pictures send the first two dots
   to a common dot and fix the third, except that the second blue map
   is the identity. In book labels: F₁ = (1,1,3), F₂ = (1,2,3),
   G₁ = G₂ = (2,2,3). *)

Definition ex99_collapse (a : _3) : _3 ⟶ _3.
Proof.
  unshelve notypeclasses refine (@Build_Functor _3 _3
    (fun x => if Nat.ltb (ord_val x) 2 then a else ord3_2) _ _ _ _).
  - intros x y h; apply le_t_of_le.
    pose proof (le_t_to_le h); pose proof (le_t_to_le (ord_bound a)).
    destruct (Nat.ltb_spec (ord_val x) 2), (Nat.ltb_spec (ord_val y) 2);
      simpl in *; lia.
  - intros x y u v e; apply ord_thin.
  - intro x; apply ord_thin.
  - intros x y z u v; apply ord_thin.
Defined.

Definition ex99_first_f : _3 ⟶ _3 := ex99_collapse ord3_0.
Definition ex99_second_f : _3 ⟶ _3 := Id.
Definition ex99_g : _3 ⟶ _3 := ex99_collapse ord3_1.

Definition ex99_noncrossingb (F : _3 ⟶ _3) : bool :=
  noncrossingb F ex99_g (ordinal_compare 3) (ordinal_compare 3)
    (ordinal_finite 3) (ordinal_finite 3).

Example ex99_first_check : ex99_noncrossingb ex99_first_f = true := eq_refl.
Example ex99_second_check : ex99_noncrossingb ex99_second_f = false := eq_refl.

Example ex99_first_noncrossing : noncrossing ex99_first_f ex99_g :=
  proj1 (noncrossingb_spec _ _ (ordinal_compare 3) (ordinal_compare 3)
    (ordinal_finite 3) (ordinal_finite 3)) ex99_first_check.

#[export] Instance ex99_first_pair_adjunction : ex99_first_f ⊣ ex99_g :=
  noncrossing_adjoint _ _ (ordinal_compare 3) (ordinal_compare 3)
    (fun _ _ => ord_thin) (fun _ _ => ord_thin) ex99_first_noncrossing.

(* The reversed port order is at (p,q) = (2,1) in the book:
   p = G(q) but q < F(p). *)
Example ex99_second_crossing : chain_crossing ex99_second_f ex99_g ord3_1 ord3_0.
Proof.
  right; split; [exact id|].
  split; [exact (le_t_of_le (Nat.le_0_l 1))|exact le_t_zero_absurd].
Qed.

Theorem ex99_second_pair_not_adjunction : (ex99_second_f ⊣ ex99_g) → False.
Proof.
  intro A; exact (adjoint_noncrossing _ _ A _ _ ex99_second_crossing).
Qed.
