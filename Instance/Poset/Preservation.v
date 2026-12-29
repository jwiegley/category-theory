Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Construction.Opposite.
Require Import Category.Structure.Cartesian.
Require Import Category.Structure.Thin.
Require Import Category.Structure.Limit.Preservation.
Require Import Category.Instance.Proset.Limit.
Require Import Category.Structure.Limit.BinaryComparison.
Require Import Category.Instance.Proset.
Require Import Category.Construction.Opposite.
Require Import Category.Structure.Cartesian.
Require Import Category.Structure.Thin.
Require Import Category.Structure.Limit.Preservation.
Require Import Category.Instance.Proset.Limit.
Require Import Category.Structure.Limit.BinaryComparison.
Require Import Category.Instance.Proset.Order.
Require Import Stdlib.Classes.RelationClasses.
Require Import Stdlib.Relations.Relation_Definitions.

(** The pairing operation is precisely the greatest-lower-bound clause;
    the dual copairing is the least-upper-bound clause. *)
Definition infimum_product {A : Type} {R : relation A} (P : PreOrder R)
    {x y m : A} (M : IsInfimum R x y m) :
    @IsCartesianProduct (Proset P) x y m.
Proof.
  refine (@Build_IsCartesianProduct (Proset P) x y m (snd M)
    (fst (fst M)) (snd (fst M)) _ _).
  - repeat intro; exact I.
  - intros; split; [intro; split | intro]; exact I.
Defined.

Definition supremum_coproduct {A : Type} {R : relation A} (P : PreOrder R)
    {x y j : A} (J : IsSupremum R x y j) :
    @IsCartesianProduct ((Proset P)^op) x y j.
Proof.
  refine (@Build_IsCartesianProduct ((Proset P)^op) x y j (snd J)
    (fst (fst J)) (snd (fst J)) _ _).
  - repeat intro; exact I.
  - intros; split; [intro; split | intro]; exact I.
Defined.

(** Binary preservation and generative effects (Fong and Spivak, Seven
    Sketches, Definitions 1.92–1.93 and Exercise 1.94). A monotone map is
    a functor between preorders. Only the bounds for the pair under
    consideration need exist. In particular [PreservesBinaryJoins] does
    not quantify over empty or arbitrary families as [Pos.AFT.PreservesJoins]
    does. *)
Section BinaryPreservation.
  Context {A B : Type} {R : relation A} {S : relation B}
    (P : PreOrder R) (Q : PreOrder S) (F : Proset P ⟶ Proset Q).

  Definition join_comparison_le {a b j : A} {k : B}
      (J : IsSupremum R a b j) (K : IsSupremum S (F a) (F b) k) : S k (F j) :=
    coprod_comparison_at F (supremum_coproduct P J) (supremum_coproduct Q K).

  Definition meet_comparison_le {a b m : A} {n : B}
      (M : IsInfimum R a b m) (N : IsInfimum S (F a) (F b) n) : S (F m) n :=
    prod_comparison_at F (infimum_product P M) (infimum_product Q N).

  Definition PreservesBinaryJoins : Type :=
    ∀ a b j k (J : IsSupremum R a b j) (K : IsSupremum S (F a) (F b) k),
      @IsIsomorphism (Proset Q) k (F j) (join_comparison_le J K).

  Definition PreservesBinaryMeets : Type :=
    ∀ a b m n (M : IsInfimum R a b m) (N : IsInfimum S (F a) (F b) n),
      @IsIsomorphism (Proset Q) (F m) n (meet_comparison_le M N).

  (** In a preorder the isomorphism of the two objects in Definition
      1.92 must use the canonical comparison up to hom equivalence. *)
  Definition comparison_invertible {x y : Proset Q} (u : x ~{Proset Q}~> y) :
      IsIsomorphism u ↔ @Isomorphism (Proset Q) x y.
  Proof.
    split; [exact (IsIsoToIso u) |].
    intro i; unshelve refine {| two_sided_inverse := from i |}; exact I.
  Defined.

  Definition HasGenerativeEffect : Type := PreservesBinaryJoins → False.

  (** The book exhibits a specific pair. Constructively we can refute
      preservation from this evidence, not extract a pair from a negated
      universal statement. *)
  Definition GenerativeAt {a b j : A} {k : B}
      (J : IsSupremum R a b j) (K : IsSupremum S (F a) (F b) k) : Type :=
    @Isomorphism (Proset Q) k (F j) → False.

  Definition generative_at_iff {a b j : A} {k : B}
      (J : IsSupremum R a b j) (K : IsSupremum S (F a) (F b) k) :
      GenerativeAt J K ↔
      (@IsIsomorphism (Proset Q) k (F j) (join_comparison_le J K) → False).
  Proof.
    split; intros H h; apply H.
    - exact (IsIsoToIso _ h).
    - exact (snd (@comparison_invertible k (F j) (join_comparison_le J K)) h).
  Defined.

  Definition generative_at_strict {a b j : A} {k : B}
      (J : IsSupremum R a b j) (K : IsSupremum S (F a) (F b) k) :
      GenerativeAt J K ↔ (S k (F j) ∧ (S (F j) k → False)).
  Proof.
    split.
    - intro H; split; [exact (join_comparison_le J K) |].
      intro back; apply H.
      exact (thin_iso (proset_thin Q) (join_comparison_le J K) back).
    - intros [_ H] i; exact (H (from i)).
  Defined.

  Definition generative_at_effect {a b j : A} {k : B}
      (J : IsSupremum R a b j) (K : IsSupremum S (F a) (F b) k) :
      GenerativeAt J K → HasGenerativeEffect :=
    fun H preserves => fst (generative_at_iff J K) H (preserves a b j k J K).

  (** A strict increase also rules out apex-only preservation of the
      associated discrete diagram, not just invertibility of one map. *)
  Definition generative_not_colimit {a b j : A} {k : B}
      (J : IsSupremum R a b j) (K : IsSupremum S (F a) (F b) k) :
      GenerativeAt J K → PreservesColimit (PairDiagram P a b) F → False.
  Proof.
    intros H preserves.
    pose (L := fst (supremum_iff_IsAColimit P a b j) J).
    pose (M := limitcone_limit _ (isalimit_limitcone L)).
    pose (U := fst (proset_colimit_iff_lub Q (F ◯ PairDiagram P a b) (F j))
                     (preserves_colimit preserves M)).
    apply (snd (fst (generative_at_strict J K) H)).
    apply (snd U k).
    intros []; [exact (snd (fst K)) | exact (fst (fst K))].
  Qed.
End BinaryPreservation.
