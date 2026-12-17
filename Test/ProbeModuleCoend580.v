From Stdlib Require Import ZArith.ZArith.
Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Algebra.Rig.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Regular.
Require Import Category.Instance.CMon.
Require Import Category.Instance.Ab.
Require Import Category.Instance.Ab.Tensor.
Require Import Category.Instance.Ab.ModFunctor.
Require Import Category.Structure.AbCategory.
Require Import Category.Instance.Mod.
Require Import Category.Instance.Mod.Bimodule.
Require Import Category.Instance.Mod.Free.
Require Import Category.Instance.Mod.FreeMonad.
Require Import Category.Structure.End.
Require Import Category.Structure.Coend.
Require Import Category.Instance.Module.Coend.

(** Test the balanced coend with the multiplication map of Z. The
    comparison must preserve generators even for another chosen coend. *)
Local Abbreviation ZLeft := (bm_left Int_Bimodule).
Local Abbreviation K := (module_integrand ZRight ZLeft).
Example left_action_additive : IsAdditiveFun Int_Ring (functor_of_module ZLeft) :=
  functor_of_module_additive ZLeft.
Example right_action_additive :
  @AdditiveFunctor _ _ (right_ring_enrichment (R:=Int_Ring)) Ab_AbEnriched
    (right_module_functor ZRight) := right_module_additive ZRight.
Definition int_coend : Coend K := balanced_coend ZRight ZLeft.
Definition read_tensor (E : Coend K) (a b : Z) : Z :=
  cmon_map (bal_med int_mult_bal)
    (cmon_map (to (module_tensor_coend ZRight ZLeft E))
      (cmon_map (@coend_inj _ _ _ E ttt) (@ts_gen (rm_ab ZRight) (rm_ab ZLeft) a b))).
Example int_product (E : Coend K) (a b : Z) : read_tensor E a b = (a * b)%Z.
Proof.
  exact (proper_morphism (cmon_map (bal_med int_mult_bal)) _ _
    (module_tensor_coend_gen ZRight ZLeft E a b)).
Qed.
Example int_separates : read_tensor int_coend 1 1 = read_tensor int_coend 1 2 → False.
Proof. rewrite !int_product; discriminate. Qed.

(** A fold has a fibre of size two and an empty fibre. *)
Definition two_coefficients (i : Fin.t 2) : Z := if Fin.eq_dec i Fin.F1 then 2%Z else 3%Z.
Definition fold_two : Fin.t 2 → Fin.t 2 := fun _ => Fin.F1.
Local Abbreviation push :=
  (coordinates Int_Ring 2 ∘[RMod Int_Ring] fmap[finite_rank Int_Ring] fold_two
    ∘[RMod Int_Ring] assemble Int_Ring 2).
Example merged_fibre : cmon_map (rm_hom push) two_coefficients Fin.F1 = 5%Z.
Proof. exact (finite_rank_fibre Int_Ring fold_two two_coefficients Fin.F1). Qed.
Example empty_fibre : cmon_map (rm_hom push) two_coefficients (Fin.FS Fin.F1) = 0%Z.
Proof. exact (finite_rank_fibre Int_Ring fold_two two_coefficients (Fin.FS Fin.F1)). Qed.

(** A repeated label gives two summands, even with a non-discrete
    label set. Equivalent singleton labels give the same generator. *)
Local Abbreviation X := (sets_coarse True).
Definition twice : FinPositive := (2%nat; le_S _ _ (le_n 1%nat)).
Definition repeat_true : positive_sets twice ~{Sets}~> X.
Proof.
  unshelve notypeclasses refine {| morphism := fun _ => true |}.
  intros i j e; reflexivity.
Defined.
Example two_summands :
  fv_eq (cmon_map (rm_hom (to (free_module_coend Int_Ring X)))
    (cmon_map (rm_hom (labelled_leg Int_Ring positive_sets X twice repeat_true))
      (cmon_map (rm_hom (assemble Int_Ring 2)) two_coefficients)))
    (@fv_lc Int_Ring X ((2%Z, true) :: (3%Z, true) :: nil)).
Proof. exact (free_module_coend_sum Int_Ring X twice repeat_true two_coefficients). Qed.
Example equivalent_labels :
  cmon_map (rm_hom (from (free_module_coend Int_Ring X))) (@fv_gen Int_Ring X true) ≈
  cmon_map (rm_hom (from (free_module_coend Int_Ring X))) (@fv_gen Int_Ring X false).
Proof.
  apply (proper_morphism (cmon_map (rm_hom (from (free_module_coend Int_Ring X))))).
  apply fe_gen; right; exact Logic.I.
Qed.
