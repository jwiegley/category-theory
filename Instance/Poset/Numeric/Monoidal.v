Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.ZArith.ZArith.
Require Import Stdlib.Reals.Rdefinitions.
Require Import Stdlib.Reals.Raxioms.
Require Import Stdlib.Reals.RIneq.
Require Import Stdlib.micromega.Lra.
Require Import Stdlib.micromega.Lia.
Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Structure.Monoidal.Symmetric.
Require Import Category.Structure.Monoidal.Preorder.Weak.
Require Import Category.Structure.Monoidal.Preorder.
Require Import Category.Structure.Monoidal.Preorder.OrderedMonoid.
Require Import Category.Functor.Structure.Monoidal.Preorder.
Require Import Category.Instance.Proset.
Require Import Category.Instance.Poset.Numeric.
Require Import Category.Instance.Reals.Monoidal.
Require Import Category.Instance.Nat.Monoidal.

(** * Inclusion and floor as monoidal monotones

    Fong and Spivak, Seven Sketches, Example 2.42 (printed p. 56). The
    inclusion of (ℕ, ≤, 0, +) in (ℝ, ≤, 0, +) is a strict monoidal
    monotone, and floor is lax but not strong: at x = y = 1/2 the two
    floors sum to 0 while the floor of the sum is 1.

    The bases are the existing ones: [Nat_Add_MonoidalPreorder] of
    Instance/Nat/Monoidal.v and [Reals_Additive_MonoidalPreorder]. Both monotones are instances of the
    records of Functor/Structure/Monoidal/Preorder.v.

    DEVIATION FROM THE BOOK. The book writes floor as a map ℝ → ℕ, but ℝ
    contains negative numbers. Floor is stated here into (ℤ, ≤, 0, +),
    where it is lax on all of ℝ. The ℕ-valued clamp [floorN] is not lax
    on all of ℝ: [clamped_floor_not_lax] refutes it at -1 and 3/2. On
    nonnegative reals the book's inequality does hold in ℕ
    ([floorN_superadditive_nonneg]).

    AXIOMS. [R] is the standard library's classical real line. Four
    constants are closed under the global context: [Z_Add_OrderedMonoid],
    [Z_Add_MonoidalPreorder], [Z_add_weak] and [nat_add_base]. The other
    fourteen carry [ClassicalDedekindReals.sig_forall_dec] and
    [functional_extensionality_dep], as recorded in doc/AXIOMS.md. This
    file adds no axiom of its own. *)

Definition Z_Add_OrderedMonoid : OrderedCommutativeMonoid Z_PreOrder :=
  {| ocm_unit := 0%Z; ocm_op := Z.add;
     ocm_monotone_left := fun x y z h => proj1 (Z.add_le_mono_r x y z) h;
     ocm_unit_left := Z.add_0_l;
     ocm_assoc := fun x y z => eq_sym (Z.add_assoc x y z);
     ocm_comm := Z.add_comm |}.

Definition Z_Add_MonoidalPreorder : SymmetricMonoidalPreorder Z_PreOrder :=
  OrderedMonoid_SymmetricMonoidalPreorder Z_Add_OrderedMonoid.

Definition reals_add_weak : WeakSymmetricMonoidalPreorder R_PreOrder :=
  strict_to_weak Reals_Additive_MonoidalPreorder.
Definition nat_add_base : WeakSymmetricMonoidalPreorder Nat.le_preorder :=
  strict_to_weak Nat_Add_MonoidalPreorder.
Definition Z_add_weak : WeakSymmetricMonoidalPreorder Z_PreOrder :=
  strict_to_weak Z_Add_MonoidalPreorder.

(** The inclusion of ℕ in ℝ is strict. *)
Definition nat_into_R_strict_monotone :
  StrictMonoidalMonotone nat_add_base reals_add_weak.
Proof.
  refine {| stm_map := INR |}.
  - intros x y h; apply le_INR, h.
  - reflexivity.
  - intros x y; cbn; symmetry; apply plus_INR.
Defined.

(** Floor, valued in ℤ. *)
Definition floorZ (x : R) : Z := (up x - 1)%Z.

Lemma floorZ_spec (x : R) : (IZR (floorZ x) <= x < IZR (floorZ x) + 1)%R.
Proof.
  unfold floorZ. rewrite minus_IZR.
  destruct (archimed x). lra.
Qed.

Lemma floorZ_unique (x : R) (n : Z) :
  (IZR n <= x < IZR n + 1)%R -> floorZ x = n.
Proof.
  intro h. pose proof (floorZ_spec x) as k.
  assert (floorZ x < n + 1)%Z by (apply lt_IZR; rewrite plus_IZR; lra).
  assert (n < floorZ x + 1)%Z by (apply lt_IZR; rewrite plus_IZR; lra).
  lia.
Qed.

Lemma floorZ_monotone (x y : R) : (x <= y)%R -> (floorZ x <= floorZ y)%Z.
Proof.
  intro h. pose proof (floorZ_spec x). pose proof (floorZ_spec y).
  assert (floorZ x < floorZ y + 1)%Z by (apply lt_IZR; rewrite plus_IZR; lra).
  lia.
Qed.

Definition floor_lax_monotone : MonoidalMonotone reals_add_weak Z_add_weak.
Proof.
  refine {| mm_map := floorZ |}.
  - exact floorZ_monotone.
  - cbn. rewrite (floorZ_unique 0 0); [reflexivity|simpl; lra].
  - intros x y; cbn.
    pose proof (floorZ_spec x). pose proof (floorZ_spec y).
    pose proof (floorZ_spec (x + y)).
    assert (floorZ x + floorZ y < floorZ (x + y) + 1)%Z
      by (apply lt_IZR; rewrite !plus_IZR; lra).
    lia.
Defined.

Lemma floorZ_half : floorZ (/ 2) = 0%Z.
Proof. apply floorZ_unique; simpl; lra. Qed.

Lemma floorZ_two_halves : floorZ (/ 2 + / 2) = 1%Z.
Proof. apply floorZ_unique; simpl; lra. Qed.

Theorem floor_not_strong (f : StrongMonoidalMonotone reals_add_weak Z_add_weak) :
  (forall x, f x = floorZ x) -> False.
Proof.
  intro e. pose proof (proj2 (smm_tensor _ _ f (/ 2) (/ 2))%R) as h.
  cbn in h. rewrite !e, floorZ_half, floorZ_two_halves in h. lia.
Qed.

(** Floor clamped into ℕ is not lax on all of ℝ. *)
Definition floorN (x : R) : nat := Z.to_nat (floorZ x).

Theorem clamped_floor_not_lax (f : MonoidalMonotone reals_add_weak nat_add_base) :
  (forall x, f x = floorN x) -> False.
Proof.
  intro e. pose proof (mm_tensor _ _ f (-1) (3 / 2))%R as h.
  cbn in h. rewrite !e in h. unfold floorN in h.
  rewrite (floorZ_unique (-1) (-1)), (floorZ_unique (3 / 2) 1),
    (floorZ_unique (-1 + 3 / 2) 0) in h by (simpl; lra).
  cbn in h. lia.
Qed.

(** On nonnegative reals the ℕ-valued comparison of the book holds. *)
Lemma floorN_superadditive_nonneg (x y : R) :
  (0 <= x)%R -> (0 <= y)%R -> (floorN x + floorN y <= floorN (x + y))%nat.
Proof.
  intros hx hy. unfold floorN.
  pose proof (floorZ_monotone 0 x hx) as kx.
  pose proof (floorZ_monotone 0 y hy) as ky.
  rewrite (floorZ_unique 0 0) in kx, ky by (simpl; lra).
  pose proof (mm_tensor _ _ floor_lax_monotone x y) as h. cbn in h.
  lia.
Qed.

(** Floor after the inclusion is the identity. *)
Lemma floorZ_INR (n : nat) : floorZ (INR n) = Z.of_nat n.
Proof. apply floorZ_unique. rewrite <- INR_IZR_INZ. lra. Qed.
