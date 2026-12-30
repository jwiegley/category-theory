Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Adjunction.
Require Import Category.Structure.Thin.
Require Import Category.Instance.Ordinal.
Require Import Category.Instance.Proset.Order.
Require Import Category.Structure.Limit.Finite.
Require Import Category.Instance.Poset.Chain.

(** * Regression checks for Seven Sketches Exercise 1.99 and Remark 1.100 *)

Example three_total : TotalOrder (thin_preorder _3).
Proof. typeclasses eauto. Qed.

Example first_pair_instance : ex99_first_f ⊣ ex99_g.
Proof. typeclasses eauto. Qed.

(* Recover the drawings in their original one-based labels. *)
Definition book_values (F : _3 ⟶ _3) :=
  (S (ord_val (F ord3_0)), S (ord_val (F ord3_1)), S (ord_val (F ord3_2))).

Example ex99_drawings :
  (book_values ex99_first_f, book_values ex99_second_f, book_values ex99_g) =
  ((1,1,3), (1,2,3), (2,2,3))%nat := eq_refl.

(* Read every entry, including those after the first negative answer.
   Rows are indexed by p, columns by q. *)
Definition ex99_table (F : _3 ⟶ _3) :=
  let cell := noncrossing_atb F ex99_g (ordinal_compare 3) (ordinal_compare 3) in
  let row := fun p => (cell p ord3_0, cell p ord3_1, cell p ord3_2) in
  (row ord3_0, row ord3_1, row ord3_2).

Example ex99_first_table : ex99_table ex99_first_f =
  ((true, true, true), (true, true, true), (true, true, true)) := eq_refl.

Example ex99_second_table : ex99_table ex99_second_f =
  ((true, true, true), (false, true, true), (true, true, true)) := eq_refl.

Example ex99_first_biconditional (p q : _3) :
  (ex99_first_f p ~> q) ↔ (p ~> ex99_g q) :=
  noncrossing_transpose _ _ (ordinal_compare 3) (ordinal_compare 3)
    ex99_first_noncrossing p q.

(* The other tie matters too. With G replaced by the identity, this
   crossing shares its BOTTOM dot: F(2) = 1 but G(1) < 2. *)
Example bottom_tie_crossing : chain_crossing ex99_first_f Id ord3_1 ord3_0.
Proof.
  left; split; [exact id|].
  split; [exact (le_t_of_le (PeanoNat.Nat.le_0_l 1))|exact le_t_zero_absurd].
Qed.

Example bottom_tie_check :
  noncrossing_atb ex99_first_f Id (ordinal_compare 3) (ordinal_compare 3)
    ord3_1 ord3_0 = false := eq_refl.

Example empty_chain_check :
  noncrossingb Id Id (ordinal_compare 0) (ordinal_compare 0)
    (ordinal_finite 0) (ordinal_finite 0) = true := eq_refl.

(* Non-ordinal carrier. [bool_TotalOrder] returns the reverse comparison
   on (true,true), so totality alone would misclassify this tie. *)
Definition bool_enumeration : FiniteObjects (TotalOrder_Category bool_TotalOrder).
Proof.
  refine (@Build_FiniteObjects (TotalOrder_Category bool_TotalOrder) 2
    (fun i => if Fin.eq_dec i Fin.F1 then false else true)
    (fun b : bool => if b then Fin.FS Fin.F1 else Fin.F1) _).
  intros []; reflexivity.
Defined.

Example bool_tie :
  match total_order_compare bool_TotalOrder bool_enumeration true true with
  | inl _ => true
  | inr _ => false
  end = true := eq_refl.

Example bool_identity_decision :
  match chain_adjunction_dec Id Id
    (total_order_compare bool_TotalOrder bool_enumeration)
    (total_order_compare bool_TotalOrder bool_enumeration)
    bool_enumeration bool_enumeration
    (TotalOrder_Category_thin bool_TotalOrder) (TotalOrder_Category_thin bool_TotalOrder) with
  | inl _ => true
  | inr _ => false
  end = true := eq_refl.

Example ex99_second_decision :
  match chain_adjunction_dec ex99_second_f ex99_g
    (ordinal_compare 3) (ordinal_compare 3) (ordinal_finite 3) (ordinal_finite 3)
    (fun _ _ => ord_thin) (fun _ _ => ord_thin) with
  | inl _ => true
  | inr _ => false
  end = false := eq_refl.
