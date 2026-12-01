Require Import Coq.Vectors.Fin.

Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Structure.Terminal.
Require Import Category.Structure.Cartesian.
Require Import Category.Structure.Cocartesian.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Biproduct.
Require Import Category.Structure.Preadditive.
Require Import Category.Structure.Semiadditive.
Require Import Category.Structure.Biproduct.Cartesian.
Require Import Category.Structure.Limit.Product.
Require Import Category.Structure.Limit.Coproduct.
Require Import Category.Structure.Limit.Product.Finite.
Require Import Category.Structure.Bicartesian.Matrix.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Products.

Generalizable All Variables.

(** * Finite biproducts and their matrix calculus (Mac Lane §VIII.2)

    Fold the given binary biproducts with the terminal side of the zero
    object as the empty sum. The injections are the columns of the identity
    matrix. Completeness makes this same fold a coproduct; in particular
    the initial and terminal representatives need not be equal. *)

Section HomSums.
Context {C : Category} `{P : @Preadditive C}.

Fixpoint finite_hom_sum {x y : C} (n : nat) :
  (Fin.t n → (x ~> y)) → (x ~> y) :=
  match n as k return (Fin.t k → (x ~> y)) → (x ~> y) with
  | O => fun _ => pzero
  | S k => fun f => padd (f Fin.F1) (finite_hom_sum k (fun j => f (Fin.FS j)))
  end.

Lemma finite_hom_sum_respects {x y : C} (n : nat) :
  ∀ f g : Fin.t n → (x ~> y), (∀ i, f i ≈ g i) →
    finite_hom_sum n f ≈ finite_hom_sum n g.
Proof.
  induction n as [|n IH]; intros f g H; cbn [finite_hom_sum].
  - reflexivity.
  - apply padd_respects; [apply H | apply IH; intro j; apply H].
Qed.

Local Lemma sum_all_zero {x y : C} (n : nat) :
  ∀ f : Fin.t n → (x ~> y), (∀ i, f i ≈ pzero) → finite_hom_sum n f ≈ pzero.
Proof.
  induction n as [|n IH]; intros f H; cbn [finite_hom_sum].
  - reflexivity.
  - rewrite (H Fin.F1), padd_zero_left. apply IH; intro j; apply H.
Qed.

Local Lemma sum_single {x y : C} (n : nat) :
  ∀ (f : Fin.t n → (x ~> y)) (j : Fin.t n),
    (∀ i, i <> j → f i ≈ pzero) → finite_hom_sum n f ≈ f j.
Proof.
  induction n as [|n IH]; intros f j.
  - exact (Fin.case0 (fun j => (∀ i, i <> j → f i ≈ pzero) →
                    finite_hom_sum 0 f ≈ f j) j).
  - pattern j; apply (Fin.caseS' j).
    + intro H. cbn [finite_hom_sum].
      transitivity (padd (f Fin.F1) pzero).
      * apply padd_respects; [reflexivity|].
        apply sum_all_zero; intro i. apply H; discriminate.
      * apply padd_zero_right.
    + intros k H. cbn [finite_hom_sum].
      transitivity (padd pzero (f (Fin.FS k))).
      * apply padd_respects.
        -- apply H; discriminate.
        -- apply (IH (fun i => f (Fin.FS i)) k). intros i Hik. apply H. intro E.
           exact (Hik (@Fin.FS_inj n i k E)).
      * apply padd_zero_left.
Qed.

Lemma compose_finite_hom_sum {x y z : C} (h : y ~> z) (n : nat) :
  ∀ f : Fin.t n → (x ~> y),
    h ∘ finite_hom_sum n f ≈ finite_hom_sum n (fun j => h ∘ f j).
Proof.
  induction n as [|n IH]; intro f; cbn [finite_hom_sum].
  - apply compose_pzero_right.
  - rewrite compose_padd_left. apply padd_respects; [reflexivity | apply IH].
Qed.

Lemma finite_hom_sum_compose {x y z : C} (h : x ~> y) (n : nat) :
  ∀ f : Fin.t n → (y ~> z),
    finite_hom_sum n f ∘ h ≈ finite_hom_sum n (fun j => f j ∘ h).
Proof.
  induction n as [|n IH]; intro f; cbn [finite_hom_sum].
  - apply compose_pzero_left.
  - rewrite compose_padd_right. apply padd_respects; [reflexivity | apply IH].
Qed.

End HomSums.

Section FiniteBiproducts.
Context {C : Category} `{Z : @ZeroObject C} `{B : @HasBiproducts C Z}.
Local Abbreviation CP := (@biproduct_Cartesian C Z B).
Local Abbreviation CC := (@biproduct_Cocartesian C Z B).
Local Abbreviation T := (@zero_terminal C Z).

(** For the chosen binary biproducts the canonical comparison is the
    identity on their shared carrier. The resulting enrichment is data,
    not a global instance competing with a caller's chosen addition. *)
Local Lemma biproduct_comparison_id (x y : C) :
  @can_comparison C Z CP CC x y ≈ @id C (biproduct_obj (biproduct x y)).
Proof.
  apply (@merge_ext C CC x y _).
  - rewrite (@can_inl C Z CP CC x y), id_left.
    apply bi_pair_unique; [apply bi_exl_inl | apply bi_exr_inl].
  - rewrite (@can_inr C Z CP CC x y), id_left.
    apply bi_pair_unique; [apply bi_exl_inr | apply bi_exr_inr].
Qed.

Definition biproduct_preadditive : Preadditive C.
Proof using B C Z.
  apply (@bicartesian_preadditive C Z CP CC). intros x y.
  refine (@Build_IsIsomorphism C _ _ _ (@id C _) _ _).
  - rewrite id_right. apply biproduct_comparison_id.
  - rewrite id_left. apply biproduct_comparison_id.
Defined.

Definition finite_biproduct {n : nat} (A : Fin.t n → C) : C :=
  @fin_prod C CP T n A.

Definition finite_biproduct_proj {n : nat} (A : Fin.t n → C) (j : Fin.t n) :
  finite_biproduct A ~> A j := @fin_proj C CP T n A j.

Definition finite_biproduct_product {n : nat} (A : Fin.t n → C) :
  IsIndexedProduct A (finite_biproduct A) (finite_biproduct_proj A) :=
  @fin_IsIndexedProduct C CP T n A.

Definition finite_biproduct_inj {n : nat} (A : Fin.t n → C) (i : Fin.t n) :
  A i ~> finite_biproduct A :=
  @fin_tuple C CP T n A (A i) (kron A (@Fin.eq_dec n) i).

Lemma finite_biproduct_entry {n : nat} (A : Fin.t n → C) (i j : Fin.t n) :
  finite_biproduct_proj A j ∘ finite_biproduct_inj A i ≈ kron A (@Fin.eq_dec n) i j.
Proof. apply fin_proj_fin_tuple. Qed.

Lemma finite_biproduct_diag {n : nat} (A : Fin.t n → C) (i : Fin.t n) :
  finite_biproduct_proj A i ∘ finite_biproduct_inj A i ≈ id.
Proof. rewrite finite_biproduct_entry. apply kron_diag. Qed.

Lemma finite_biproduct_off {n : nat} (A : Fin.t n → C) (i j : Fin.t n) :
  i <> j → finite_biproduct_proj A j ∘ finite_biproduct_inj A i ≈ zero_mor.
Proof. intro H. rewrite finite_biproduct_entry. now apply kron_off. Qed.

(** Completeness holds for every commutative-monoid enrichment: projecting
    the sum selects exactly one term. In arity zero, uniqueness of the
    empty tuple gives the identity on the chosen zero object. *)
Section Enriched.
Context `{P : @Preadditive C}.

Theorem finite_biproduct_complete_for {n : nat} (A : Fin.t n → C) :
  finite_hom_sum n (fun j => finite_biproduct_inj A j ∘ finite_biproduct_proj A j) ≈ id.
Proof.
  transitivity (@fin_tuple C CP T n A (finite_biproduct A) (finite_biproduct_proj A)).
  - apply fin_tuple_unique. intro k. fold (finite_biproduct_proj A k).
    rewrite compose_finite_hom_sum.
    etransitivity; [apply (sum_single n _ k)|].
    + intros i Hik. rewrite comp_assoc, (finite_biproduct_off A i k Hik), zero_mor_right.
      symmetry. apply pzero_zero_mor.
    + now rewrite comp_assoc, finite_biproduct_diag, id_left.
  - symmetry. apply fin_tuple_unique. intro k. apply id_right.
Qed.

Lemma finite_biproduct_contract {n : nat} (A : Fin.t n → C) {x y : C}
  (u : x ~> finite_biproduct A) (v : finite_biproduct A ~> y) :
  v ∘ u ≈ finite_hom_sum n (fun j =>
              (v ∘ finite_biproduct_inj A j) ∘ (finite_biproduct_proj A j ∘ u)).
Proof.
  transitivity ((v ∘ id[finite_biproduct A]) ∘ u); [now rewrite id_right|].
  rewrite <- (finite_biproduct_complete_for A).
  rewrite compose_finite_hom_sum, finite_hom_sum_compose.
  apply finite_hom_sum_respects. intro j. now rewrite !comp_assoc.
Qed.

Local Definition finite_coproduct_from_sum {n : nat} (A : Fin.t n → C) :
  IsIndexedCoproduct A (finite_biproduct A) (finite_biproduct_inj A).
Proof using B C P Z.
  apply Build_IsIndexedCoproduct. intros x v.
  unshelve eapply Build_Unique.
  - exact (finite_hom_sum n (fun i => v i ∘ finite_biproduct_proj A i)).
  - intro k. rewrite finite_hom_sum_compose.
    etransitivity; [apply (sum_single n _ k)|].
    + intros i Hik. rewrite <- comp_assoc,
        (finite_biproduct_off A k i (fun E => Hik (eq_sym E))), zero_mor_left.
      symmetry. apply pzero_zero_mor.
    + now rewrite <- comp_assoc, finite_biproduct_diag, id_right.
  - intros u H. symmetry.
    transitivity (u ∘ id[finite_biproduct A]); [now rewrite id_right|].
    rewrite <- (finite_biproduct_complete_for A), compose_finite_hom_sum.
    apply finite_hom_sum_respects. intro j. now rewrite comp_assoc, (H j).
Defined.
End Enriched.

#[local] Existing Instance biproduct_preadditive.

Theorem finite_biproduct_complete {n : nat} (A : Fin.t n → C) :
  finite_hom_sum n (fun j => finite_biproduct_inj A j ∘ finite_biproduct_proj A j) ≈ id.
Proof. apply finite_biproduct_complete_for. Qed.

Definition finite_biproduct_coproduct {n : nat} (A : Fin.t n → C) :
  IsIndexedCoproduct A (finite_biproduct A) (finite_biproduct_inj A) :=
  @finite_coproduct_from_sum biproduct_preadditive n A.

(** A matrix has one entry in C(A_i,D_j) for every pair of indices. Its
    equality is pointwise hom-setoid equivalence, not equality of functions. *)
Local Definition hom_object (x y : C) : SetoidObject :=
  {| carrier := x ~{C}~> y; is_setoid := @homset C x y |}.

Section Matrices.
Context {m n : nat} (A : Fin.t m → C) (D : Fin.t n → C).

Definition biproduct_matrices : SetoidObject :=
  Sets_iprod_obj (fun i : Fin.t m =>
    Sets_iprod_obj (fun j : Fin.t n => hom_object (A i) (D j))).

Definition biproduct_entry (u : finite_biproduct A ~> finite_biproduct D)
  (i : Fin.t m) (j : Fin.t n) : A i ~> D j :=
  mat_entry (finite_biproduct_inj A) (finite_biproduct_proj D) u i j.

Local Abbreviation HQ := (finite_biproduct_coproduct A).
Local Abbreviation HP := (finite_biproduct_product D).

Local Definition read_matrix :
  hom_object (finite_biproduct A) (finite_biproduct D) ~{Sets}~> biproduct_matrices.
Proof.
  refine {| morphism := fun u => biproduct_entry u |}.
  intros u v H i j. unfold biproduct_entry, mat_entry. now rewrite H.
Defined.

Local Definition write_matrix :
  biproduct_matrices ~{Sets}~> hom_object (finite_biproduct A) (finite_biproduct D).
Proof.
  refine {| morphism := fun e => matrix_mor HQ HP e |}.
  intros e e' H. apply (matrix_ext HQ HP); intros i j.
  rewrite !matrix_entry. exact (H i j).
Defined.

Definition hom_matrix_iso :
  hom_object (finite_biproduct A) (finite_biproduct D) ≅[Sets] biproduct_matrices.
Proof.
  refine (@Build_Isomorphism Sets _ _ read_matrix write_matrix _ _).
  - intros e i j. exact (matrix_entry HQ HP e i j).
  - intro u. exact (matrix_mor_entry HQ HP u).
Defined.
End Matrices.

(** Matrix multiplication inserts the completeness relation at the middle
    biproduct, so the summation ranges over the middle family only. *)
Theorem matrix_compose {l m n : nat}
  (A : Fin.t l → C) (D : Fin.t m → C) (E : Fin.t n → C)
  (f : finite_biproduct A ~> finite_biproduct D)
  (g : finite_biproduct D ~> finite_biproduct E) (i : Fin.t l) (k : Fin.t n) :
  biproduct_entry A E (g ∘ f) i k ≈ finite_hom_sum m (fun j =>
    biproduct_entry D E g j k ∘ biproduct_entry A D f i j).
Proof.
  unfold biproduct_entry, mat_entry.
  transitivity ((finite_biproduct_proj E k ∘ g) ∘ (f ∘ finite_biproduct_inj A i)).
  - now rewrite !comp_assoc.
  - etransitivity; [apply (finite_biproduct_contract D)|].
    apply finite_hom_sum_respects. intro j. now rewrite !comp_assoc.
Qed.

End FiniteBiproducts.
