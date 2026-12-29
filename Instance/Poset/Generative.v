Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Adjunction.
Require Import Category.Instance.Proset.
Require Import Category.Instance.Proset.Galois.
Require Import Category.Instance.Proset.Order.
Require Import Category.Structure.Limit.Preservation.
Require Import Category.Instance.Poset.Preservation.

Require Import Stdlib.Classes.RelationClasses.

(** * A right adjoint that does not preserve joins

    Fong and Spivak, Seven Sketches in Compositionality, §1.4.3,
    Example 1.113 and Exercise 1.114 (printed pp. 31–32).  In P the
    incomparable elements 1 and 2 have least upper bound 3.9.  Deleting
    that point gives Q, where their join is 4.  The inclusion
    of Q into P is the right adjoint.  For a related generative effect
    see the connectivity observation on partitions (#755). *)

Module Ex113.

Inductive P := P1 | P2 | P39 | P4.
Inductive Q := Q1 | Q2 | Q4.

Definition leP (x y : P) : Prop :=
  match x, y with
  | P1, P1 | P2, P2 | P1, P39 | P2, P39 | P39, P39 | _, P4 => True
  | _, _ => False
  end.

Definition leQ (x y : Q) : Prop :=
  match x, y with
  | Q1, Q1 | Q2, Q2 | _, Q4 => True
  | _, _ => False
  end.

Definition preorderP : PreOrder leP.
Proof.
  constructor.
  - intros []; exact I.
  - intros [] [] [] [] []; exact I.
Defined.

Definition preorderQ : PreOrder leQ.
Proof.
  constructor.
  - intros []; exact I.
  - intros [] [] [] [] []; exact I.
Defined.

Definition f (p : P) : Q :=
  match p with P1 => Q1 | P2 => Q2 | P39 | P4 => Q4 end.

Definition g (q : Q) : P :=
  match q with Q1 => P1 | Q2 => P2 | Q4 => P4 end.

End Ex113.

Import Ex113.

(** Exercise 1.114: on each of the twelve pairs the two propositions
    reduce to the same truth value. *)
Lemma ex113_iff (p : P) (q : Q) : leQ (f p) q ↔ leP p (g q).
Proof. destruct p, q; split; exact (fun h => h). Qed.

Definition ex113_galois : GaloisConnection leP leQ.
Proof.
  refine {| gal_l := f; gal_r := g;
            gal_to := fun p q => fst (ex113_iff p q);
            gal_from := fun p q => snd (ex113_iff p q) |}.
  - intros [] [] []; exact I.
  - intros [] [] []; exact I.
Defined.

Definition ex113_left := GaloisFunctor_l preorderP preorderQ ex113_galois.
Definition ex113_right := GaloisFunctor_r preorderP preorderQ ex113_galois.

Definition ex113_adjunction : ex113_left ⊣ ex113_right :=
  GaloisAdjunction preorderP preorderQ ex113_galois.

Lemma ex113_join_Q : IsSupremum leQ Q1 Q2 Q4.
Proof. split; [split; exact I | intros [] [] []; exact I]. Qed.

Lemma ex113_join_P : IsSupremum leP (g Q1) (g Q2) P39.
Proof. split; [split; exact I | intros [] [] []; exact I]. Qed.

(** The comparison goes from 3.9 to 4.  It cannot be inverted: there
    is no arrow back, not merely a difference of labels. *)
Lemma ex113_no_reverse : (g Q4 ~{Proset preorderP}~> P39) → False.
Proof. exact (fun h => h). Qed.

Lemma ex113_image_not_supremum : IsSupremum leP (g Q1) (g Q2) (g Q4) → False.
Proof.
  intros [_ least].
  destruct ex113_join_P as [[l r] _].
  exact (ex113_no_reverse (least P39 l r)).
Qed.

Theorem ex113_join_not_preserved :
  (P39 ≅[Proset preorderP] fobj[ex113_right] Q4) → False.
Proof. intro i; exact (ex113_no_reverse (from i)). Qed.

Definition ex113_strict : leP P39 (g Q4) ∧ (leP (g Q4) P39 → False) :=
  fst (generative_at_strict preorderQ preorderP ex113_right ex113_join_Q ex113_join_P)
    ex113_join_not_preserved.

Theorem ex113_generative : HasGenerativeEffect preorderQ preorderP ex113_right.
Proof.
  exact (generative_at_effect preorderQ preorderP ex113_right
           ex113_join_Q ex113_join_P ex113_join_not_preserved).
Qed.

Theorem ex113_not_colimit :
    PreservesColimit (PairDiagram preorderQ Q1 Q2) ex113_right → False.
Proof.
  exact (generative_not_colimit preorderQ preorderP ex113_right
           ex113_join_Q ex113_join_P ex113_join_not_preserved).
Qed.
