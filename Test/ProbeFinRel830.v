Require Import Stdlib.Vectors.Fin.
Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Structure.Monoidal.
Require Import Category.Structure.Monoidal.Strict.
Require Import Category.Structure.Monoidal.Braided.
Require Import Category.Structure.Monoidal.Symmetric.
Require Import Category.Construction.PROP.
Require Import Category.Construction.PROP.StrictPROP.
Require Import Category.Instance.Rel.
Require Import Category.Instance.FinSet.
Require Import Category.Instance.FinRel.

Local Open Scope nat_scope.

(** Seven Sketches §5.2.1, Example 5.8 and Exercise 5.10 (#830). *)
Definition finrel830_inferred_monoidal : @Monoidal FinRel := ltac:(typeclasses eauto).
Definition finrel830_inferred_braided : @BraidedMonoidal FinRel := ltac:(typeclasses eauto).
Definition finrel830_inferred_symmetric : @SymmetricMonoidal FinRel := ltac:(typeclasses eauto).
Definition finrel830_inferred_strict : @StrictMonoidal FinRel := ltac:(typeclasses eauto).
Definition finrel830_inferred_strict_prop : @StrictPROP FinRel_PROP := ltac:(typeclasses eauto).
Definition finrel830_inferred_full : Full FinRel_to_Rel := ltac:(typeclasses eauto).
Definition finrel830_inferred_faithful : Faithful FinRel_to_Rel := ltac:(typeclasses eauto).

Example finrel830_same_monoidal : @prop_monoidal_coherence FinRel_PROP = eq_refl := eq_refl.
Example finrel830_unit_is_zero : @I FinRel FinRel_Monoidal = 0 := eq_refl.
Example finrel830_tensor_is_plus (m n : nat) :
  (m ⨂[FinRel_Monoidal] n)%object = (m+n)%nat := eq_refl.
Example finrel830_embedding_objects (m : nat) : FinRel_to_Rel m = Fin.t m := eq_refl.
Example finrel830_embedding_homs {m n} (R : Fin.t m -> Fin.t n -> Prop) :
  @fmap FinRel Rel FinRel_to_Rel m n R ≈[Rel] R.
Proof. reflexivity. Qed.

(** Check the five projections at their book types, including both
    off-diagonal blocks and both directions of the symmetry. *)
Example finrel830_diagonal (n : nat) (i j : Fin.t n) :
  pid FinRel_prop_data n i j <-> i = j := FinRel_id_iff i j.
Example finrel830_swap_left (m n : nat) (i : Fin.t m) (j : Fin.t (n+m)) :
  psym FinRel_prop_data m n (Fin.L n i) j <-> Fin.R n i = j :=
  FinRel_prop_sym_left i j.
Example finrel830_swap_right (m n : nat) (i : Fin.t n) (j : Fin.t (n+m)) :
  psym FinRel_prop_data m n (Fin.R m i) j <-> Fin.L m i = j :=
  FinRel_prop_sym_right i j.
Example finrel830_first_then_second {m n p} (R : Fin.t m -> Fin.t n -> Prop)
    (S : Fin.t n -> Fin.t p -> Prop) (i : Fin.t m) (k : Fin.t p) :
  @pcomp FinRel_prop_data m n p R S i k <->
  (exists j : Fin.t n, R i j /\ S j k)%type := FinRel_prop_comp_iff R S i k.

Section Blocks.
Context {a b c d} (R : Fin.t a -> Fin.t b -> Prop) (S : Fin.t c -> Fin.t d -> Prop).
Example finrel830_left_block (i : Fin.t a) (j : Fin.t b) :
  @ptensor FinRel_prop_data a b c d R S (Fin.L c i) (Fin.L d j) <-> R i j.
Proof. rewrite FinRel_prop_tensor_blocks, !fin_split_L; reflexivity. Qed.
Example finrel830_right_block (i : Fin.t c) (j : Fin.t d) :
  @ptensor FinRel_prop_data a b c d R S (Fin.R a i) (Fin.R b j) <-> S i j.
Proof. rewrite FinRel_prop_tensor_blocks, !fin_split_R; reflexivity. Qed.
Example finrel830_no_left_right (i : Fin.t a) (j : Fin.t d) :
  ~ @ptensor FinRel_prop_data a b c d R S (Fin.L c i) (Fin.R b j).
Proof. rewrite FinRel_prop_tensor_blocks, fin_split_L, fin_split_R; auto. Qed.
Example finrel830_no_right_left (i : Fin.t c) (j : Fin.t b) :
  ~ @ptensor FinRel_prop_data a b c d R S (Fin.R a i) (Fin.L d j).
Proof. rewrite FinRel_prop_tensor_blocks, fin_split_R, fin_split_L; auto. Qed.
End Blocks.

Example finrel830_picture_left := finrel_ex58_left_values.
Example finrel830_picture_right := finrel_ex58_right_values.
Example finrel830_picture_tensor := finrel_ex58_tensor_values.

Print Assumptions FinRel_PROP.
Print Assumptions FinRel_StrictPROP.
Print Assumptions FinRel_Skeletal.
Print Assumptions FinRel_to_Rel.
Print Assumptions FinRel_to_Rel_Full.
Print Assumptions FinRel_to_Rel_Faithful.
Print Assumptions finrel_ex58_tensor_values.
