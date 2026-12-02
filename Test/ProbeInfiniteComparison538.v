Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Morphisms.
Require Import Category.Instance.Sets.
Require Import Category.Instance.CMon.
Require Import Category.Instance.Ab.
Require Import Category.Instance.Ab.Coproduct.
Require Import Category.Instance.Ab.Monoidal.
Require Import Category.Structure.Bicartesian.Matrix.
Require Import Category.Structure.Limit.Coproduct.
Require Import Category.Structure.Limit.Product.
Require Import Category.Instance.Ab.InfiniteBiproduct.
From Stdlib Require Import ZArith PeanoNat.

(** Copairing in Ab, with an arbitrary target group, not just a module
    used to present the free object. *)
Example p538_sum_ext (B : Ab) (g h : integer_direct_sum ~{Ab}~> B)
  (legs : ∀ i : nat, g ∘[Ab] integer_injection i ≈ h ∘[Ab] integer_injection i) :
  g ≈ h.
Proof.
  pose (D := icoprod_desc integer_direct_sum_coproduct
               (fun i => h ∘[Ab] integer_injection i)).
  transitivity (unique_obj D).
  - symmetry. apply (uniqueness D). exact legs.
  - apply (uniqueness D). intro i. reflexivity.
Qed.

(** An arrow sends each integer to its constant sequence. This tests
    product tupling independently of the finite-support source. *)
Example p538_diagonal_tuple (i : nat) (n : Z) :
  cmon_map (integer_tuple (B:=ZAb) (fun j => @id Ab ZAb)) n i ≈ n.
Proof. reflexivity. Qed.

Example p538_signed_diagonal (i : nat) :
  cmon_map infinite_can (cmon_map (integer_injection i) (-3)%Z) i ≈ (-3)%Z.
Proof.
  exact (can_matrix_diag (Z:=Ab_Zero) integer_copies Nat.eq_dec
           integer_direct_sum_coproduct integer_product_ump i (-3)%Z).
Qed.

Example p538_off_diagonal (i j : nat) (different : i <> j) (n : Z) :
  cmon_map infinite_can (cmon_map (integer_injection i) n) j ≈ 0%Z.
Proof.
  refine (transitivity (can_matrix_off (Z:=Ab_Zero) integer_copies Nat.eq_dec
            integer_direct_sum_coproduct integer_product_ump i j different n) _).
  exact (ab_zero_mor_value (integer_copies i) (integer_copies j) n).
Qed.

Example p538_coordinates_separate (s t : carrier (cmon_setoid integer_direct_sum))
  (H : ∀ i, cmon_map infinite_can s i ≈ cmon_map infinite_can t i) :
  s ≈ t.
Proof. exact (ab_monic_injective infinite_can infinite_can_monic s t H). Qed.

(** A right inverse would have to lift the all-ones sequence. *)
Example p538_no_section (g : integer_product ~{Ab}~> integer_direct_sum) :
  infinite_can ∘[Ab] g ≈ @id Ab integer_product → False.
Proof.
  intro H. exact (infinite_can_misses_ones (cmon_map g integer_ones) (H integer_ones)).
Qed.

Example p538_no_epi_image (H : Epic
  (can_matrix (Z:=Ab_Zero) integer_copies Nat.eq_dec
    integer_direct_sum_coproduct integer_product_ump)) : False.
Proof. exact (infinite_can_not_epic H). Qed.
