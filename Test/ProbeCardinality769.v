Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Structure.Topos.
Require Import Category.Instance.FinSet.
Require Import Category.Instance.FinSet.Classifier.
Require Import Category.Instance.FinSet.Powerset.
Require Import Category.Instance.Ordinal.
Require Import Category.Instance.Proset.
Require Import Category.Instance.FinSet.Topos.
Require Import Category.Instance.FinSet.Subsets.
Require Import Category.Instance.FinSet.Cardinality.

From Stdlib Require Import Lists.List.
Import ListNotations.

(** Seven Sketches §1.2.3 (#769). Use actual refutations instead of
    expecting an elaboration error for a missing edge. *)
Check (Category.Instance.FinSet.Topos.FinSet_Pow_one : @Pow FinSet FinSet_Topos 1%nat = 2%nat).
Check (Category.Instance.FinSet.Topos.FinSet_Pow_three : @Pow FinSet FinSet_Topos 3%nat = 8%nat).
Check (Category.Instance.FinSet.Subsets.FinSet_Pow_one : @Pow FinSet FinSet_Topos 1%nat = 2%nat).

Example p769_pow_one_compat :
  Category.Instance.FinSet.Subsets.FinSet_Pow_one = Category.Instance.FinSet.Topos.FinSet_Pow_one := eq_refl.

Check (cardinality_monotone_map : ∀ n, FinSubsets n ⟶ LessThanEqualTo_Category).
Check (cardinality_to_ordinal 3 : FinSubsets 3 ⟶ _4).

Example p769_count (n : nat) (x : FinSubsets n) :
  cardinality_monotone_map n x = fin_countP (finpow_mem x) := eq_refl.

Definition p769_inclusion (n : nat) (x y : FinSubsets n) (h : finpow_le x y) :
  (fin_countP (finpow_mem x) <= fin_countP (finpow_mem y))%nat :=
  fmap[cardinality_monotone_map n] h.

(** Check the labels independently of the cardinalities, which cannot
    detect a permutation of the underlying three elements. *)
Example p769_membership :
  map (fun x => map (finpow_mem x)
    [Fin.F1; Fin.FS Fin.F1; Fin.FS (Fin.FS Fin.F1)]) cube3 =
  [[false; false; false];
   [true;  false; false]; [false; true;  false]; [false; false; true];
   [true;  true;  false]; [true;  false; true];  [false; true;  true];
   [true;  true;  true]] := eq_refl.

(** Count both outcomes of the hom decision on the full square of
    vertices, including the diagonal. *)
Definition p769_related (p : FinSubsets 3 * FinSubsets 3) : bool :=
  match cube3_hom_dec (fst p) (snd p) with inl _ => true | inr _ => false end.

Example p769_all_pairs :
  (length (filter p769_related (list_prod cube3 cube3)),
   length (filter (fun p => negb (p769_related p)) (list_prod cube3 cube3))) =
  (27, 37)%nat := eq_refl.

Example p769_cube_edges : length (concat (map cube3_covers cube3)) = 12%nat := eq_refl.

Example p769_edge : sub3_100 ~{FinSubsets 3}~> sub3_101 :=
  finpow_le_of_allb 3 sub3_100 sub3_101 eq_refl.

Example p769_edge_image :
  cardinality_to_ordinal 3 sub3_100 ~{_4}~> cardinality_to_ordinal 3 sub3_101 :=
  fmap[cardinality_to_ordinal 3] p769_edge.

Example p769_not_reflected :
  (cardinality_monotone_map 3 sub3_100 <= cardinality_monotone_map 3 sub3_010)%nat /\
  ((sub3_100 ~{FinSubsets 3}~> sub3_010) → False).
Proof.
  split; [exact (le_n 1) |].
  intro h; discriminate (h Fin.F1 eq_refl).
Qed.

Example p769_not_cover : In sub3_111 (cube3_covers sub3_100) → False.
Proof. simpl; intuition discriminate. Qed.
