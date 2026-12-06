Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Skeleton.
Require Import Category.Instance.Sets.
Require Import Category.Structure.Thin.
Require Import Category.Structure.Terminal.
Require Import Category.Structure.Initial.
Require Import Category.Structure.Cartesian.
Require Import Category.Structure.Cocartesian.
Require Import Category.Structure.Cartesian.Closed.
Require Import Category.Structure.Lattice.
Require Import Category.Structure.HeytingAlgebra.

(** * From a thin bicartesian closed category to a Heyting algebra

    With ordinary equality on objects, antisymmetry says exactly that
    isomorphic objects are equal ([Skeletal]).  For objects already given
    as a setoid, the corresponding condition is that their equivalence
    agrees with isomorphism.  This form also applies to propositions under
    logical equivalence and does not change their identity type. *)
Section Recover.
Context {C : Category} {T : @Terminal C} {I : @Initial C}
        {P : @Cartesian C} {J : @Cocartesian C} (thin : Thin C).
Context (S : Setoid (obj[C]))
        (compare : ∀ x y : C, @equiv _ S x y ↔ x ≅ y).

Local Definition iso_of_object_equiv {x y : C} (e : @equiv _ S x y) : x ≅ y :=
  match compare x y with (f, _) => f e end.
Local Definition object_equiv_of_iso {x y : C} (i : x ≅ y) : @equiv _ S x y :=
  match compare x y with (_, g) => g i end.

Definition thin_bicartesian_lattice : SetoidLattice.
Proof using C I J P S T compare thin.
  unshelve refine {| sl_setoid := {| carrier := obj[C]; is_setoid := S |};
    sl_bot := 0%object; sl_join := @Coprod C J;
    sl_top := 1%object; sl_meet := @product_obj C P |}.
  - intros x y e z w d. apply object_equiv_of_iso, coprod_respects_iso;
      now apply iso_of_object_equiv.
  - intros x y e z w d. apply object_equiv_of_iso, prod_respects_iso;
      now apply iso_of_object_equiv.
  - intros; apply object_equiv_of_iso, coprod_assoc.
  - intros; apply object_equiv_of_iso, coprod_comm.
  - intros; apply object_equiv_of_iso, coprod_zero_l.
  - intros; apply object_equiv_of_iso, prod_assoc.
  - intros; apply object_equiv_of_iso, prod_comm.
  - intros; apply object_equiv_of_iso, prod_one_l.
  - intros a b. apply object_equiv_of_iso. exact (thin_iso thin exl (id △ inl)).
  - intros a b. apply object_equiv_of_iso. exact (thin_iso thin (id ▽ exl) inl).
Defined.

(** Lattice order recovers the given hom, in both directions with its
    actual witness.  No elimination from an inhabited hom into Type. *)
Lemma thin_lattice_order_hom (x y : C) :
  lattice_le thin_bicartesian_lattice x y ↔ (x ~> y).
Proof.
  split.
  - intro e. exact (exr ∘ from (iso_of_object_equiv e)).
  - intro f. exact (object_equiv_of_iso (thin_iso thin exl (id △ f))).
Defined.

Context {E : @Closed C P}.

Definition BiCCC_setoid_HeytingAlgebra : HeytingAlgebra.
Proof using C E I J P S T compare thin.
  unshelve refine {| hey_lattice := thin_bicartesian_lattice;
    hey_impl := @exponent_obj C P E |}.
  intros x y z. destruct (thin_lattice_order_hom (x × y) z) as [out into].
  destruct (thin_lattice_order_hom x (z ^ y)) as [out' into'].
  split; [intro h; exact (into' (curry (out h)))|
          intro h; exact (into (uncurry (out' h)))].
Defined.
End Recover.

(** The poset reading, without choosing an object setoid: mutual
    entailment gives an isomorphism by thinness, and skeletality gives
    Leibniz equality of its objects. *)
Definition skeletal_object_equiv {C : Category} (anti : Skeletal C) (x y : C) :
  (x = y) ↔ x ≅ y.
Proof. split; [intros []; apply iso_id|apply anti]. Defined.

Definition BiCCC_thin_HeytingAlgebra {C : Category} {T : @Terminal C}
  {I : @Initial C} {P : @Cartesian C} {J : @Cocartesian C} {E : @Closed C P}
  (thin : Thin C) (anti : Skeletal C) : HeytingAlgebra.
Proof.
  (* Use identity elimination for the discrete object setoid.  The stdlib
     symmetry and transitivity proofs in [eq_Setoid] cap the object level
     at their global universes; [Skeletal C] has no such bound. *)
  assert (laws : Equivalence (@eq (obj[C]))).
  { constructor; [intro x; reflexivity|intros x y []; reflexivity|intros x y z [] f; exact f]. }
  exact (@BiCCC_setoid_HeytingAlgebra C T I P J thin
    {| equiv := @eq (obj[C]); setoid_equiv := laws |} (skeletal_object_equiv anti) E).
Defined.
