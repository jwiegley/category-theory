Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Construction.Opposite.
Require Import Category.Structure.Terminal.
Require Import Category.Structure.Initial.
Require Import Category.Structure.Cartesian.
Require Import Category.Structure.Cocartesian.
Require Import Category.Structure.Limit.
Require Import Category.Structure.Limit.Preservation.
Require Import Category.Instance.Discrete.
Require Import Category.Instance.Proset.
Require Import Category.Instance.Proset.Order.
Require Import Category.Instance.Proset.Limit.
Require Import Stdlib.Classes.RelationClasses.
Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Bool.Bool.
Require Import Stdlib.Lists.List.

(** * Divisibility on the naturals

    Fong and Spivak, Seven Sketches, Example 1.45 and Exercises 1.46
    and 1.90. We keep zero: [Nat.divide a b] means [b = k * a] for
    some natural [k]. Thus every number divides zero, including zero
    itself, and zero divides nothing else. The preorder is antisymmetric
    not only on the positives but on all of [nat]. Its top is zero and
    its bottom is one, unlike the usual size order. *)

Local Open Scope nat_scope.

Definition divisibility_preorder : PreOrder Nat.divide := {|
  PreOrder_Reflexive := Nat.divide_refl;
  PreOrder_Transitive := Nat.divide_trans
|}.

Definition Divisibility_Proset : Category := Proset divisibility_preorder.

Lemma divisibility_antisymmetric (a b : nat) :
  Nat.divide a b → Nat.divide b a → a = b.
Proof. exact (Nat.divide_antisym a b). Qed.

#[export] Instance Divisibility_Terminal : @Terminal Divisibility_Proset :=
  Proset_Terminal divisibility_preorder 0 Nat.divide_0_r.

#[export] Instance Divisibility_Initial : @Initial Divisibility_Proset :=
  Proset_Initial divisibility_preorder 1 Nat.divide_1_l.

(** Example 1.45: the same carrier, four different arrow predicates.
    [nat_TotalOrder] and [nat_ge_TotalOrder] in Instance/Proset/Order.v
    witness totality for the usual and reversed orders. *)
Example nat_usual_arrows :
  (0%nat ~{Nat_Proset}~> 1%nat) ∧ (5%nat ~{Nat_Proset}~> 100%nat).
Proof. split; apply Nat.leb_le; reflexivity. Qed.

Example nat_discrete_arrows (a b : nat) :
  (a ~{DiscreteCat nat}~> b) ↔ (a = b).
Proof. split; exact (fun h => h). Qed.

Example nat_reverse_arrows :
  (5%nat ~{Nat_Proset^op}~> 3%nat) ∧ (3%nat ~{Nat_Proset^op}~> 2%nat).
Proof. split; apply Nat.leb_le; reflexivity. Qed.

Example two_divides_four : 2%nat ~{Divisibility_Proset}~> 4%nat.
Proof. exists 2; reflexivity. Qed.

(** Exercise 1.46. The remainder test works even at divisor zero:
    [Nat.modulo b 0] is [b]. Decidability does not imply totality. *)
Definition divisibilityb (a b : nat) : bool := Nat.eqb (Nat.modulo b a) 0.

Lemma divisibilityb_spec (a b : nat) :
  divisibilityb a b = true <-> Nat.divide a b.
Proof. unfold divisibilityb. rewrite Nat.eqb_eq. apply Nat.Lcm0.mod_divide. Qed.

Lemma two_does_not_divide_three : (2%nat ~{Divisibility_Proset}~> 3%nat) → False.
Proof. intro h. discriminate (proj2 (divisibilityb_spec 2 3) h). Qed.

Lemma three_does_not_divide_two : (3%nat ~{Divisibility_Proset}~> 2%nat) → False.
Proof. intro h. discriminate (proj2 (divisibilityb_spec 3 2) h). Qed.

Lemma divisibility_incomparable : comparable Nat.divide 2 3 → False.
Proof.
  intros [h|h].
  - exact (two_does_not_divide_three h).
  - exact (three_does_not_divide_two h).
Qed.

Theorem divisibility_not_total : TotalOrder Nat.divide → False.
Proof.
  intro T. exact (divisibility_incomparable (@total_comparable _ _ T 2 3)).
Qed.

(** Draw every arrow first, including loops and composites. For the Hasse
    diagram keep only strict arrows with no strict factorization through
    another vertex of the same interval. *)
Import ListNotations.

Definition divisibility_vertices := seq 1 10.

Definition divisibility_arrows :=
  filter (fun p => divisibilityb (fst p) (snd p))
         (list_prod divisibility_vertices divisibility_vertices).

Lemma divisibility_arrows_spec (a b : nat) :
  In (a,b) divisibility_arrows <->
  (1 <= a < 11 /\ 1 <= b < 11) /\ Nat.divide a b.
Proof.
  unfold divisibility_arrows, divisibility_vertices.
  rewrite filter_In, in_prod_iff, !in_seq, divisibilityb_spec. reflexivity.
Qed.

Example divisibility_arrows_1_to_10 : divisibility_arrows =
  [(1,1); (1,2); (1,3); (1,4); (1,5); (1,6); (1,7); (1,8); (1,9); (1,10);
   (2,2); (2,4); (2,6); (2,8); (2,10); (3,3); (3,6); (3,9); (4,4); (4,8);
   (5,5); (5,10); (6,6); (7,7); (8,8); (9,9); (10,10)] := eq_refl.

Definition strict_divisibilityb (a b : nat) : bool :=
  divisibilityb a b && negb (Nat.eqb a b).

Lemma strict_divisibilityb_spec (a b : nat) :
  strict_divisibilityb a b = true <-> Nat.divide a b /\ a <> b.
Proof.
  unfold strict_divisibilityb.
  rewrite andb_true_iff, divisibilityb_spec, negb_true_iff, Nat.eqb_neq. reflexivity.
Qed.

Definition divisibility_covers :=
  filter (fun p : nat * nat =>
            let (a,b) := p in
            strict_divisibilityb a b &&
            forallb (fun c => negb (strict_divisibilityb a c &&
                                     strict_divisibilityb c b))
                    divisibility_vertices)
         (list_prod divisibility_vertices divisibility_vertices).

Lemma divisibility_covers_spec (a b : nat) :
  In (a,b) divisibility_covers <->
  (1 <= a < 11 /\ 1 <= b < 11) /\ (Nat.divide a b /\ a <> b) /\
  (forall c, 1 <= c < 11 ->
     ~ ((Nat.divide a c /\ a <> c) /\ (Nat.divide c b /\ c <> b))).
Proof.
  unfold divisibility_covers, divisibility_vertices.
  rewrite filter_In, in_prod_iff, !in_seq, andb_true_iff, strict_divisibilityb_spec,
          forallb_forall.
  setoid_rewrite in_seq.
  setoid_rewrite negb_true_iff.
  setoid_rewrite <- not_true_iff_false.
  setoid_rewrite andb_true_iff.
  setoid_rewrite strict_divisibilityb_spec.
  reflexivity.
Qed.

Example divisibility_covers_1_to_10 : divisibility_covers =
  [(1,2); (1,3); (1,5); (1,7); (2,4); (2,6); (2,10);
   (3,6); (3,9); (4,8); (5,10)] := eq_refl.

(** Exercise 1.90. The two divisibilities give the legs; greatestness
    and leastness give [fork] and [merge]. The Proset constructors prove
    the universal properties with uniqueness up to [≈]. *)
#[export] Instance Divisibility_Cartesian : @Cartesian Divisibility_Proset :=
  Proset_Cartesian divisibility_preorder Nat.gcd Nat.gcd_divide_l Nat.gcd_divide_r
    (fun d a b => Nat.gcd_greatest a b d).

#[export] Instance Divisibility_Cocartesian : @Cocartesian Divisibility_Proset :=
  Proset_Cocartesian divisibility_preorder Nat.lcm Nat.divide_lcm_l Nat.divide_lcm_r
    (fun m a b => Nat.lcm_least a b m).

(** Riehl, Category Theory in Context, §3.6, Exercise vii. For a diagram
    of any shape, the gcd and lcm are characterized by divisibility, not
    by numerical size. These are equivalences at a specified apex, not
    a choice of bounds for arbitrary families. *)
Theorem divisibility_limit_iff_gcd {J : Category}
    (F : J ⟶ Divisibility_Proset) (d : nat) :
  IsALimit F d ↔
  (∀ j : J, Nat.divide d (F j)) ∧
  (∀ n : nat, (∀ j : J, Nat.divide n (F j)) → Nat.divide n d).
Proof. exact (proset_limit_iff_glb divisibility_preorder F d). Defined.

Theorem divisibility_colimit_iff_lcm {J : Category}
    (F : J ⟶ Divisibility_Proset) (m : nat) :
  IsAColimit F m ↔
  (∀ j : J, Nat.divide (F j) m) ∧
  (∀ n : nat, (∀ j : J, Nat.divide (F j) n) → Nat.divide m n).
Proof. exact (proset_colimit_iff_lub divisibility_preorder F m). Defined.
