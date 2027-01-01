Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Logic.Eqdep_dec.
Require Import Category.Lib.
Require Import Category.Lib.Setoid.Propositional.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Functor.Bifunctor.
Require Import Category.Construction.Comma.Special.
Require Import Category.Instance.Sets.
Require Import Category.Instance.CMon.
Require Import Category.Instance.Discrete.
Require Import Category.Instance.Proset.
Require Import Category.Instance.Proset.Order.
Require Import Category.Structure.Thin.
Require Import Category.Structure.Monoidal.Strict.
Require Import Category.Structure.Monoidal.Symmetric.
Require Import Category.Structure.Monoidal.Preorder.
Require Import Category.Instance.Discrete.Monoidal.

(** The tensor acts by congruence even before any monoid or thinness laws. *)
Example discrete_tensor_map {A : Type} (op : A -> A -> A) (x x' y y' : A)
    (f : x ~{DiscreteCat A}~> x') (g : y ~{DiscreteCat A}~> y') :
    @bimap _ _ _ (DiscreteCat_tensor op) x x' y y' f g ≈
    discrete_monotone op x x' y y' f g.
Proof. reflexivity. Qed.

(** Addition on the discrete order, not the usual order on naturals. *)
Definition discrete_addition : SymmetricMonoidalPreorder (discrete_PreOrder nat) :=
  Discrete_SymmetricMonoidalPreorder 0%nat Nat.add Nat.add_0_l
    (fun x y z => eq_sym (Nat.add_assoc x y z)) Nat.add_comm.

Example discrete_addition_no_step :
  (0%nat ~{Proset (discrete_PreOrder nat)}~> 1%nat) -> False.
Proof. discriminate. Qed.

Example discrete_addition_unit : @I _ (smp_symmetric discrete_addition) = 0%nat := eq_refl.
Example discrete_addition_tensor (x y : nat) :
  (x ⨂[smp_strict discrete_addition] y)%object = (x + y)%nat := eq_refl.

(** Riehl (e) on [DiscreteCat] itself, with no global proof irrelevance. *)
Local Definition nat_thin : Thin (DiscreteCat nat) := UIP_dec Nat.eq_dec.

Definition discrete_addition_symmetric : @SymmetricMonoidal (DiscreteCat nat) :=
  DiscreteCat_SymmetricMonoidal discrete_addition nat_thin.
Definition discrete_addition_strict : @StrictMonoidal (DiscreteCat nat) :=
  DiscreteCat_StrictMonoidal discrete_addition nat_thin.

Example discrete_addition_shared_base :
  @braided_is_monoidal _ (@symmetric_is_braided _ discrete_addition_symmetric) =
  @strict_is_monoidal _ discrete_addition_strict := eq_refl.
Example discrete_addition_commutative : StrictTensorCommutative discrete_addition_strict :=
  DiscreteCat_commutative discrete_addition nat_thin.
Example discrete_category_unit : @I _ discrete_addition_symmetric = 0%nat := eq_refl.
Example discrete_category_tensor (x y : nat) :
  (x ⨂[discrete_addition_symmetric] y)%object = (x + y)%nat := eq_refl.

(** The setoid construction keeps both operations on representatives. *)
Example discrete_setoid_unit (M : CMonObject) :
  @I _ (CMon_discrete_symmetric M) = cmon_zero M := eq_refl.
Example discrete_setoid_tensor (M : CMonObject) (x y : carrier (cmon_setoid M)) :
  (x ⨂[CMon_discrete_symmetric M] y)%object = cmon_plus M x y := eq_refl.

(** A tag invisible to the setoid is copied from the left summand. The
    braiding exists, but its endpoints are not equal as representatives. *)
Local Definition same_number (x y : nat * bool) : Prop := fst x = fst y.

Local Definition tagged_setoid : SetoidObject.
Proof.
  refine {| carrier := (nat * bool)%type;
            is_setoid := {| equiv := same_number; setoid_equiv := _ |} |}.
  constructor; unfold same_number; congruence.
Defined.

Definition tagged_addition : CMonObject.
Proof.
  refine {| cmon_setoid := tagged_setoid;
            cmon_zero := (0%nat, false);
            cmon_plus := fun x y => ((fst x + fst y)%nat, snd x);
            cmon_prop := @PropEquiv_of_relation _ (is_setoid tagged_setoid)
              same_number (fun _ _ h => h) (fun _ _ h => h) |}.
  - intros x x' f y y' g. exact (f_equal2 Nat.add f g).
  - intros x y z. symmetry. apply Nat.add_assoc.
  - intros x y. apply Nat.add_comm.
  - intros x. reflexivity.
Defined.

Definition tagged_symmetric : @SymmetricMonoidal (DiscreteSetoidCat (is_setoid tagged_setoid)) :=
  CMon_discrete_symmetric tagged_addition.

Example tagged_braid : @equiv _ (is_setoid tagged_setoid) (3%nat, false) (3%nat, true) :=
  @braid _ tagged_symmetric (1%nat, false) (2%nat, true).

Example tagged_no_Leibniz_braid :
  ((cmon_plus tagged_addition (1%nat, false) (2%nat, true))
    ~{DiscreteCat (carrier tagged_setoid)}~>
   (cmon_plus tagged_addition (2%nat, true) (1%nat, false))) -> False.
Proof. discriminate. Qed.
