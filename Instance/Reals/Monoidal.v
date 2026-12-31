Require Import Stdlib.Reals.Rdefinitions.
Require Import Stdlib.Reals.Raxioms.
Require Import Stdlib.Reals.RIneq.
Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Functor.Bifunctor.
Require Import Category.Structure.Monoidal.Symmetric.
Require Import Category.Structure.Monoidal.Preorder.
Require Import Category.Instance.Proset.
Require Import Category.Instance.Poset.Numeric.
Require Import Category.Structure.Monoidal.Preorder.OrderedMonoid.

(** * The reals under addition as a symmetric monoidal preorder

    Fong and Spivak, Seven Sketches, Example 2.4 (printed p. 42):
    (ℝ, ≤, 0, +). The carrier and its order are [R_PreOrder] and
    [R_Proset] of Instance/Poset/Numeric.v; the structure is an instance of
    the recipe in Structure/Monoidal/Preorder/OrderedMonoid.v.

    AXIOMS. Every constant here carries the standard library's
    [ClassicalDedekindReals.sig_forall_dec] and
    [functional_extensionality_dep], inherited from the classical real
    line as recorded for Instance/Poset/Numeric.v in doc/AXIOMS.md. This
    file adds no axiom of its own. *)

Definition Reals_Additive_OrderedMonoid : OrderedCommutativeMonoid R_PreOrder :=
  {| ocm_unit := 0%R; ocm_op := Rplus;
     ocm_monotone_left := fun x y z h => Rplus_le_compat_r z x y h;
     ocm_unit_left := Rplus_0_l; ocm_assoc := Rplus_assoc;
     ocm_comm := Rplus_comm |}.

Definition Reals_Additive_MonoidalPreorder : SymmetricMonoidalPreorder R_PreOrder :=
  OrderedMonoid_SymmetricMonoidalPreorder Reals_Additive_OrderedMonoid.

Definition Reals_Additive_SymmetricMonoidal : @SymmetricMonoidal R_Proset :=
  OrderedMonoid_SymmetricMonoidal Reals_Additive_OrderedMonoid.

(** Example 2.4, clause by clause. *)
Lemma reals_add_monotone (x y z w : R) :
  (x <= y)%R -> (z <= w)%R -> (x + z <= y + w)%R.
Proof. exact (@smp_monotone _ _ _ Reals_Additive_MonoidalPreorder x y z w). Qed.

Lemma reals_add_unit (x : R) : (0 + x = x)%R /\ (x + 0 = x)%R.
Proof.
  split; [exact (@smp_unit_left _ _ _ Reals_Additive_MonoidalPreorder x)
         |exact (@smp_unit_right _ _ _ Reals_Additive_MonoidalPreorder x)].
Qed.

Lemma reals_add_assoc (x y z : R) : ((x + y) + z = x + (y + z))%R.
Proof. exact (@smp_assoc _ _ _ Reals_Additive_MonoidalPreorder x y z). Qed.

Lemma reals_add_comm (x y : R) : (x + y = y + x)%R.
Proof. exact (@smp_comm _ _ _ Reals_Additive_MonoidalPreorder x y). Qed.

Example reals_tensor_unit :
  (@I _ Reals_Additive_SymmetricMonoidal,
   fun x y : R => (x ⨂[Reals_Additive_SymmetricMonoidal] y)%object)
  = (0%R, Rplus) := eq_refl.
