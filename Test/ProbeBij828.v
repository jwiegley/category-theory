Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Construction.Groupoid.
Require Import Category.Functor.Bifunctor.
Require Import Category.Structure.Monoidal.
Require Import Category.Structure.Monoidal.Strict.
Require Import Category.Structure.Monoidal.Braided.
Require Import Category.Structure.Monoidal.Symmetric.
Require Import Category.Construction.PROP.Signature.
Require Import Category.Construction.PROP.Term.
Require Import Category.Construction.PROP.TermEq.
Require Import Category.Construction.PROP.Functor.
Require Import Category.Construction.PROP.StrictPROP.
Require Import Category.Instance.FinSet.
Require Import Category.Instance.FinSet.PROP.
Require Import Category.Instance.FinSet.Bij.
Require Import Category.Construction.PROP.Instance.Empty.
Local Open Scope nat_scope.

(** Seven Sketches, Examples 5.6 and 5.27. *)
Example forget_core_map (C : Category) (x y : C) (i : x ≅ y) :
  fmap[Groupoid_Forget C] i ≈[C] to i := reflexivity _.
Example bij_no_arrow : (2 ~{Bij}~> 3) -> False := @Bij_empty 2 3 ltac:(discriminate).
Example empty_no_term (m n : nat) (e : m <> n) (t : Term Empty_Sig m n) : False :=
  Bij_empty e (empty_eval t).
Definition bij_strict_prop : @StrictPROP Bij_PROP := ltac:(typeclasses eauto).
Definition bij_strict_tensor : @StrictMonoidal Bij := ltac:(typeclasses eauto).
Definition bij_symmetric : @SymmetricMonoidal Bij := ltac:(typeclasses eauto).
Example bij_shared : @braided_is_monoidal Bij (@symmetric_is_braided Bij bij_symmetric) =
  @strict_is_monoidal Bij bij_strict_tensor := eq_refl.
Example bij_tensor_forward {a b c d : nat} (f : a ~{Bij}~> b) (g : c ~{Bij}~> d) :
  fmap[Bij_Forget] (f ⨂[Bij_Monoidal] g) ≈[FinSet] FinSet_prop_tensor (to f) (to g) := reflexivity _.
Example bij_tensor_backward {a b c d : nat} (f : a ~{Bij}~> b) (g : c ~{Bij}~> d) :
  from (f ⨂[Bij_Monoidal] g) ≈[FinSet] FinSet_prop_tensor (from f) (from g) := reflexivity _.
Example bij_braid (m n : nat) :
  fmap[Bij_Forget] (@braid Bij Bij_BraidedMonoidal m n) ≈[FinSet] FinSet_prop_sym m n := reflexivity _.

Definition bij_prop_iso : @Isomorphism PROPCat Empty_NamedPROP Bij_NamedPROP := FreePROP_Empty_iso_Bij.
Example bij_forward_braid (m n : nat) :
  fmap[to bij_prop_iso] (T_braid m n) ≈[Bij] @braid Bij Bij_BraidedMonoidal m n := reflexivity _.
Example bij_inverse_braid (m n : nat) :
  TermEq Empty_Sig (fmap[from bij_prop_iso] (@braid Bij Bij_BraidedMonoidal m n)) (T_braid m n).
Proof.
  apply empty_eval_injective. etransitivity.
  - exact (empty_eval_quote (@braid Bij Bij_BraidedMonoidal m n)).
  - symmetry; apply bij_forward_braid.
Qed.
Example bij_roundtrip {m n : nat} (p : m ~{Bij}~> n) :
  fmap[to bij_prop_iso] (fmap[from bij_prop_iso] p) ≈[Bij] p := empty_eval_quote p.
Example term_roundtrip {m n : nat} (t : Term Empty_Sig m n) :
  TermEq Empty_Sig (fmap[from bij_prop_iso] (fmap[to bij_prop_iso] t)) t := empty_quote_eval t.
Example bij_zero (t : Term Empty_Sig 0 0) : TermEq Empty_Sig t (T_id 0).
Proof. apply PermutationNormalForm.complete. intro i; pattern i; apply (Fin.case0 _ i). Qed.
Example bij_swap_not_id : TermEq Empty_Sig T_swap (T_id 2) -> False.
Proof. intro H. pose proof (PermutationNormalForm.sound H Fin.F1) as E. discriminate E. Qed.
Example bij_cycle_first :
  to (empty_eval (empty_quote (@braid Bij Bij_BraidedMonoidal 1 2))) Fin.F1 =
    Fin.FS (Fin.FS Fin.F1) := eq_refl.
Example bij_cycle_last :
  to (empty_eval (empty_quote (@braid Bij Bij_BraidedMonoidal 1 2))) (Fin.FS (Fin.FS Fin.F1)) =
    Fin.FS Fin.F1 := eq_refl.

Print Assumptions Groupoid_Forget.
Print Assumptions Bij_empty.
Print Assumptions Bij_PROP.
Print Assumptions Bij_StrictPROP.
Print Assumptions Bij_Forget_PROP.
Print Assumptions FreePROP_Empty_iso_Bij.
