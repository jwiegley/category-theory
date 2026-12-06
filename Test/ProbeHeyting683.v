Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Skeleton.
Require Import Category.Theory.Adjunction.
Require Import Category.Structure.Terminal.
Require Import Category.Structure.Initial.
Require Import Category.Structure.Cartesian.
Require Import Category.Structure.Cocartesian.
Require Import Category.Structure.Cartesian.Closed.
Require Import Category.Structure.Thin.
Require Import Category.Structure.Lattice.
Require Import Category.Structure.BooleanAlgebra.
Require Import Category.Structure.HeytingAlgebra.
Require Import Category.Structure.HeytingAlgebra.Category.
Require Import Category.Structure.HeytingAlgebra.FromCategory.
Require Import Category.Structure.HeytingAlgebra.Subtraction.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Bool.
Require Import Category.Instance.Props.
Require Import Category.Instance.Props.Heyting.

(** #683.  Go from an algebra to its category and back using exactly its
    object setoid.  All five chosen operations are recovered on the nose;
    this is not equality of the records that carry their proofs. *)
Definition p683_roundtrip (H : HeytingAlgebra) : HeytingAlgebra :=
  @BiCCC_setoid_HeytingAlgebra (LatticeCategory H) (Lattice_Terminal H)
    (Lattice_Initial H) (Lattice_Cartesian H) (Lattice_Cocartesian H)
    (lattice_category_thin H) (is_setoid H) (lattice_object_equiv_iso H)
    (HeytingAlgebra_BiCCC H).

Example p683_operations (H : HeytingAlgebra) (x y : carrier H) :
  let R := p683_roundtrip H in
  (sl_top R, sl_bot R, sl_meet R x y, sl_join R x y, hey_impl R x y) =
  (sl_top H, sl_bot H, sl_meet H x y, sl_join H x y, hey_impl H x y) := eq_refl.

(** Check the other direction with *given* morphisms, not with inhabited
    homs.  For the strict poset reading the underlying order is meet equality. *)
Section Skeletal.
Context {C : Category} {T : @Terminal C} {I : @Initial C} {P : @Cartesian C}
  {J : @Cocartesian C} {E : @Closed C P} (thin : Thin C) (anti : Skeletal C).
Let H := BiCCC_thin_HeytingAlgebra thin anti.

Example p683_strict_order (x y : C) : lattice_le H x y ↔ (x ~> y).
Proof.
  change ((x × y = x) ↔ (x ~> y)).
  exact (@thin_lattice_order_hom C T I P J thin (is_setoid H)
    (skeletal_object_equiv anti) x y).
Qed.
End Skeletal.

(** Non-symmetric endpoints: transpose the left projection inside the
    category built from the proposition algebra, then read the actual
    implication from the resulting inequality. *)
Example p683_deduction (p q : Prop) : p → q → p.
Proof.
  destruct (props_heyting_order p (q → p)) as [out _]; apply out.
  exact (@curry (LatticeCategory Props_Heyting) (Lattice_Cartesian Props_Heyting)
    (HeytingAlgebra_BiCCC Props_Heyting) p q p exl).
Qed.

Example p683_swap_premises (p q : Prop) (h : p → ~ q) : q → ~ p.
Proof.
  destruct (props_heyting_order p (hey_not Props_Heyting q)) as [_ into].
  destruct (props_heyting_order q (hey_not Props_Heyting p)) as [out _].
  exact (out (hey_contrapose Props_Heyting p q (into h))).
Qed.

(** Read the adjunctions on actual inferences: pairing, case analysis,
    weakening to truth and elimination from falsehood. *)
Example p683_meet_rule (p q r : Prop) (f : r → p) (g : r → q) : r → p /\ q :=
  to (@adj _ _ _ _ props_meet_adj r (p,q)) (f,g).

Example p683_join_rule (p q r : Prop) (f : p → r) (g : q → r) : p \/ q → r :=
  from (@adj _ _ _ _ props_join_adj (p,q) r) (f,g).

Example p683_bounds (p : Prop) : (p → True) /\ (False → p) :=
  @conj (p → True) (False → p) (@unit _ _ _ _ props_top_adj p)
    (@counit _ _ _ _ props_bottom_adj p).

(** Meet with false cannot have a left adjoint, even in the Boolean
    two-element lattice.  Subtraction by false nevertheless exists there. *)
Example p683_no_left_to_meet_false : LeftAdjointToMeet Two_Boolean false → False.
Proof.
  destruct (left_adjoint_to_meet_iff_top Two_Boolean false) as [necessary _].
  intro adj; discriminate (necessary adj).
Qed.

Example p683_left_to_meet_true : LeftAdjointToMeet Two_Boolean true.
Proof.
  destruct (left_adjoint_to_meet_iff_top Two_Boolean true) as [_ sufficient].
  apply sufficient; reflexivity.
Defined.

Example p683_subtract (a p : bool) :
  @cohey_sub _ (Boolean_subtraction Two_Boolean) a p = andb a (negb p).
Proof. now destruct a, p. Qed.

Example p683_subtract_transpose :
  lattice_le Two_Boolean (@cohey_sub _ (Boolean_subtraction Two_Boolean) true true) false.
Proof.
  destruct (@cohey_transposition _ (Boolean_subtraction Two_Boolean) true true false)
    as [_ into]; apply into; reflexivity.
Qed.

(** Closed universe contexts: the order laws do not impose extra global
    ceilings, nor force the object and proof universes to coincide. *)
Definition p683_negation_at@{o p q | o <= q, p <= q}
  (H : HeytingAlgebra@{o p q}) (a : carrier H) :
  lattice_le H a (hey_not H (hey_not H a)) := hey_not_not H a.

Definition p683_closed_at@{o p q e | o <= q, p <= q, p < e}
  (H : HeytingAlgebra@{o p q}) :
  @Closed@{o p e} (LatticeCategory H) (Lattice_Cartesian H) := HeytingAlgebra_BiCCC H.

Definition p683_skeletal_at@{o h e t | o <= t, h <= t, h < e}
  {C : Category@{o h h}} {T : @Terminal C} {I : @Initial C}
  {P : @Cartesian C} {J : @Cocartesian C} {E : @Closed@{o h e} C P}
  (thin : Thin@{t o h} C) (anti : Skeletal C) : HeytingAlgebra@{o h t} :=
  BiCCC_thin_HeytingAlgebra thin anti.

Definition p683_subtraction_at@{o p q e | o <= p, p <= q, p < e}
  (B : BooleanAlgebra@{o p q}) : CoHeytingSubtraction B := Boolean_subtraction@{o p q e} B.

(** The skeletal converse uses the discrete object setoid without imposing
    a carrier ceiling. The old one-universe spelling is its diagonal. *)
Definition p683_discrete_at@{o p |} (A : Type@{o}) : Setoid@{o p} A :=
  eq_Setoid_at A.

Example p683_discrete_diagonal@{o |} (A : Type@{o}) :
  eq_Setoid_at@{o o} A = eq_Setoid@{o} A := eq_refl.

(** Where the stdlib equality laws form, keep their computation on variable
    proofs. Matching on the first equality instead of the second in
    transitivity would preserve the diagonal above but break this conversion. *)
Local Definition legacy_equality_laws@{o p} (A : Type@{o}) : @Equivalence@{o p} A (@eq A) :=
  @Build_Equivalence@{o p} A (@eq A)
    (@eq_Reflexive A) (@eq_Symmetric A) (@eq_Transitive A).

Example p683_eq_laws_compatible@{o p} (A : Type@{o}) :
  @Category.Lib.Setoid.eq_equivalence@{o p} A = legacy_equality_laws@{o p} A := eq_refl.

Example p683_eq_setoid_compatible@{o} (A : Type@{o}) :
  eq_Setoid@{o} A = Build_Setoid@{o o} A (@eq A) (legacy_equality_laws@{o o} A) := eq_refl.
