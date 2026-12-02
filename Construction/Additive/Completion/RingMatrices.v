From Stdlib Require Import Vectors.Fin.
Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Algebra.Rig.
Require Import Category.Instance.Cat.
Require Import Category.Instance.Rng.
Require Import Category.Instance.Matr.
Require Import Category.Instance.Ab.ModFunctor.
Require Import Category.Structure.AbCategory.
Require Import Category.Structure.Biproduct.Finite.
Require Export Category.Construction.Additive.Completion.Matrix.

(** Tuples of the sole object are classified by their length. Both functors
    keep the entries in their original order: composition multiplies the
    left entry by the right entry, without taking the opposite ring. *)
Section RingMatrices.
Context (R : RingObject).
Local Abbreviation K := (DeloopRig (ring_rig R)).
Local Abbreviation P := (@abenriched_preadditive K (DeloopRing_AbEnriched R)).
Local Abbreviation E := (@Add K P).
Local Abbreviation M := (Matr (ring_rig R)).

Definition ring_tuple (n : nat) : AddTuple K :=
  {| tuple_length := n; tuple_at := fun _ => ttt |}.

Local Lemma ring_diagonal (X : AddTuple K) i j :
  @add_delta K P X i j ≈ delta R i j.
Proof.
  destruct (Fin.eq_dec j i) as [e|ne].
  - subst j. etransitivity; [apply (@add_delta_diag K P)|symmetry; apply delta_refl].
  - etransitivity; [apply (@add_delta_off K P); exact ne|].
    symmetry; apply delta_neq; congruence.
Qed.

Local Lemma ring_contraction {x y : K} (n : nat) :
  ∀ u : Fin.t n → (x ~{K}~> y),
    @finite_hom_sum K P x y n u ≈ fin_sum R u.
Proof.
  induction n as [|n IH]; intro u; cbn [finite_hom_sum fin_sum].
  - reflexivity.
  - apply (rig_add_respects R); [reflexivity|apply IH].
Qed.

Definition Add_to_Matr : E ⟶ M.
Proof.
  refine (@Build_Functor E M (@tuple_length _) (fun _ _ f => f) _ _ _).
  - intros X Y f g e; exact e.
  - intros X i j; exact (ring_diagonal X i j).
  - intros X Y Z g f i j; exact (@ring_contraction (tuple_at X j) (tuple_at Z i)
      (tuple_length Y) (fun l => g i l ∘[K] f l j)).
Defined.

Definition Matr_to_Add : M ⟶ E.
Proof.
  refine (@Build_Functor M E ring_tuple (fun _ _ f => f) _ _ _).
  - intros n m f g e; exact e.
  - intros n i j; symmetry; exact (ring_diagonal (ring_tuple n) i j).
  - intros n m k g f i j; symmetry; exact (@ring_contraction ttt ttt m
      (fun l => rig_mul R (g i l) (f l j))).
Defined.

(** No equality of the functions that label a tuple is needed. The identity
    matrix also maps between different labellings of the same length. *)
Local Definition ring_tuple_iso (X : E) : ring_tuple (tuple_length X) ≅[E] X.
Proof.
  refine (@Build_Isomorphism E (ring_tuple (tuple_length X)) X (@delta R (tuple_length X))
    (@delta R (tuple_length X)) _ _); intros i j.
  - etransitivity; [apply (@ring_contraction (tuple_at X j) (tuple_at X i))|].
    etransitivity; [apply (fin_sum_delta_l R i (fun l => delta R l j))|].
    symmetry; exact (ring_diagonal X i j).
  - etransitivity; [apply (@ring_contraction ttt ttt)|].
    etransitivity; [apply (fin_sum_delta_l R i (fun l => delta R l j))|].
    symmetry; exact (ring_diagonal (ring_tuple (tuple_length X)) i j).
Defined.

Definition Add_ring_Matr : E ≅[Cat] M.
Proof.
  refine (@Build_Isomorphism Cat E M Add_to_Matr Matr_to_Add _ _).
  - exists (fun n => @iso_id M n); intros n m f.
    change (f ≈ (@id M m ∘[M] f) ∘[M] @id M n).
    now rewrite id_left, id_right.
  - exists ring_tuple_iso; intros X Y f i j. symmetry.
    etransitivity; [apply (@ring_contraction ttt ttt)|].
    etransitivity; [apply (fin_sum_delta_r R j)|].
    etransitivity; [apply (@ring_contraction (tuple_at X j) ttt)|].
    apply (fin_sum_delta_l R i (fun l => f l j)).
Defined.
End RingMatrices.

(** Mac Lane VIII.2, Exercise 6: specialize to the library's commutative
    rings. The comparison itself did not require commutativity. *)
Definition Add_K_Matr (K : CRng) :
  @Add (DeloopRig (ring_rig ``K)) (@abenriched_preadditive _ (DeloopRing_AbEnriched ``K))
    ≅[Cat] Matr (ring_rig ``K) := Add_ring_Matr ``K.
