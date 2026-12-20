Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Lists.List.
Require Import Stdlib.Vectors.Fin.
Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Structure.Monoidal.
Require Import Category.Structure.Monoidal.Strict.
Require Import Category.Structure.Monoidal.Braided.
Require Import Category.Structure.Monoidal.Symmetric.
Require Import Category.Structure.Cocartesian.
Require Import Category.Construction.PROP.
Require Import Category.Construction.PROP.StrictPROP.
Require Import Category.Instance.FinSet.
Require Import Category.Instance.FinSet.Monoidal.
Require Import Category.Instance.FinSet.PROP.

Import ListNotations.
Local Open Scope nat_scope.

(** All four structures are discoverable, not merely named terms. *)
Definition inferred_monoidal : @Monoidal FinSet := ltac:(typeclasses eauto).
Definition inferred_braided : @BraidedMonoidal FinSet := ltac:(typeclasses eauto).
Definition inferred_symmetric : @SymmetricMonoidal FinSet := ltac:(typeclasses eauto).
Definition inferred_strict : @StrictMonoidal FinSet := ltac:(typeclasses eauto).
Definition inferred_strict_prop : @StrictPROP FinSet_PROP := ltac:(typeclasses eauto).

(** The named PROP shares its strict and symmetric monoidal structure. *)
Example prop_coherence : @prop_monoidal_coherence FinSet_PROP = eq_refl := eq_refl.
Example unit_is_zero : @I FinSet FinSet_Monoidal = 0 := eq_refl.
Example object_tensor_is_add (m n : nat) :
  (m ⨂[FinSet_Monoidal] n)%object = (m+n)%nat := eq_refl.

(** The generic formula holds at arbitrary arities, including zero. *)
Example left_formula {a b c d} (f : Fin.t a -> Fin.t b) (g : Fin.t c -> Fin.t d) (i : Fin.t a) :
  FinSet_prop_tensor f g (Fin.L c i) = Fin.L d (f i) := FinSet_prop_tensor_left f g i.
Example right_formula {a b c d} (f : Fin.t a -> Fin.t b) (g : Fin.t c -> Fin.t d) (i : Fin.t c) :
  FinSet_prop_tensor f g (Fin.R a i) = Fin.R b (g i) := FinSet_prop_tensor_right f g i.
Example braid_swap (m n : nat) :
  FinSet_prop_sym m n ≈[FinSet] @paws FinSet FinSet_Cocartesian m n := FinSet_prop_sym_is_paws m n.

(** Closed pointwise data from all five parts of the exercise. *)
Example chosen_f := finset_ex55_f_values.
Example chosen_g := finset_ex55_g_values.
Example chosen_tensor := finset_ex55_tensor_values.
Example chosen_composite := finset_ex55_comp_values.
Example chosen_identity := finset_ex55_id_values.
Example chosen_symmetry := finset_ex55_sym_values.

Print Assumptions FinSet_SymmetricMonoidal.
Print Assumptions FinSet_StrictMonoidal.
Print Assumptions FinSet_PROP.
