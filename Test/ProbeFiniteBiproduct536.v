Require Import Coq.Vectors.Fin.

Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Biproduct.
Require Import Category.Structure.Preadditive.
Require Import Category.Structure.Limit.Coproduct.
Require Import Category.Instance.Sets.
Require Import Category.Structure.Biproduct.Finite.

Section Consumers.
Context {C : Category} `{Z : @ZeroObject C} `{B : @HasBiproducts C Z}.
Local Abbreviation P := (@biproduct_preadditive C Z B).

Example p536_empty_object (A : Fin.t 0 → C) :
  finite_biproduct A = @zero_obj C Z := eq_refl.

Example p536_successor {n : nat} (A : Fin.t (S n) → C) :
  finite_biproduct A =
    biproduct_obj (biproduct (A Fin.F1) (finite_biproduct (fun j => A (Fin.FS j)))) :=
  eq_refl.

Example p536_empty_identity (A : Fin.t 0 → C) :
  @pzero C P (finite_biproduct A) (finite_biproduct A) ≈ id :=
  finite_biproduct_complete A.

Example p536_mixed_leg {n : nat} (A : Fin.t (S n) → C) (j : Fin.t n) :
  finite_biproduct_proj A (Fin.FS j) ∘ finite_biproduct_inj A Fin.F1 ≈ zero_mor.
Proof. apply finite_biproduct_off; discriminate. Qed.

Example p536_cotuple_leg {n : nat} (A : Fin.t n → C) (x : C)
  (v : ∀ j, A j ~> x) (k : Fin.t n) :
  unique_obj (icoprod_desc (finite_biproduct_coproduct A) v) ∘ finite_biproduct_inj A k
    ≈ v k :=
  unique_property (icoprod_desc (finite_biproduct_coproduct A) v) k.

Section Rectangular.
Context {l n : nat} (A : Fin.t l → C) (E : Fin.t n → C).
Local Abbreviation K := (hom_matrix_iso A E).

Example p536_read (f : finite_biproduct A ~> finite_biproduct E)
  (i : Fin.t l) (k : Fin.t n) :
  to K f i k ≈ finite_biproduct_proj E k ∘ f ∘ finite_biproduct_inj A i.
Proof. reflexivity. Qed.

Example p536_assemble (M : ∀ i k, A i ~> E k) (i : Fin.t l) (k : Fin.t n) :
  finite_biproduct_proj E k ∘ from K M ∘ finite_biproduct_inj A i ≈ M i k :=
  iso_to_from K M i k.

Example p536_recover (f : finite_biproduct A ~> finite_biproduct E) :
  from K (fun i k => finite_biproduct_proj E k ∘ f ∘ finite_biproduct_inj A i) ≈ f :=
  iso_from_to K f.

Example p536_pointwise (M N : ∀ i k, A i ~> E k) (H : ∀ i k, M i k ≈ N i k) :
  from K M ≈ from K N.
Proof. apply proper_morphism. exact H. Qed.

Example p536_empty_contraction (D : Fin.t 0 → C)
  (f : finite_biproduct A ~> finite_biproduct D)
  (g : finite_biproduct D ~> finite_biproduct E) (i : Fin.t l) (k : Fin.t n) :
  to K (g ∘ f) i k ≈ zero_mor :=
  matrix_compose A D E f g i k.

(** Assemble two arbitrary rectangular matrices with three intermediate
    summands. The entry of their composite uses all three typed paths. *)
Local Abbreviation j0 := (@Fin.F1 2).
Local Abbreviation j1 := (Fin.FS (@Fin.F1 1)).
Local Abbreviation j2 := (Fin.FS (Fin.FS (@Fin.F1 0))).

Example p536_three_term_product (D : Fin.t 3 → C)
  (M : ∀ i j, A i ~> D j) (N : ∀ j k, D j ~> E k) (i : Fin.t l) (k : Fin.t n) :
  to K (from (hom_matrix_iso D E) N ∘ from (hom_matrix_iso A D) M) i k
    ≈ @padd C P _ _ (N j0 k ∘ M i j0)
        (@padd C P _ _ (N j1 k ∘ M i j1) (N j2 k ∘ M i j2)).
Proof.
  etransitivity; [exact (matrix_compose A D E (from (hom_matrix_iso A D) M)
                          (from (hom_matrix_iso D E) N) i k)|].
  transitivity (@finite_hom_sum C P _ _ 3 (fun j => N j k ∘ M i j)).
  - apply finite_hom_sum_respects. intro j. apply compose_respects.
    + exact (iso_to_from (hom_matrix_iso D E) N j k).
    + exact (iso_to_from (hom_matrix_iso A D) M i j).
  - cbn [finite_hom_sum]. now rewrite (@padd_zero_right C P).
Qed.
End Rectangular.
End Consumers.
