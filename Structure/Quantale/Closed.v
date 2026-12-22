Require Import Category.Lib.
Require Import Category.Instance.Proset.Limit.
Require Import Category.Instance.Pos.AFT.
Require Import Category.Structure.Monoidal.Preorder.
Require Import Category.Structure.Monoidal.Preorder.Closed.
Require Import Category.Structure.Monoidal.Preorder.Closed.Calculus.
Require Import Category.Structure.Quantale.
Require Import Stdlib.Classes.RelationClasses.
Require Import Stdlib.Relations.Relation_Definitions.

(** * Quantales by distributivity

    Fong and Spivak, Seven Sketches, Proposition 2.98 (p. 73).
    Fix the tensor before asking whether it has a residual. For each
    v we test preservation by the functor sending a to a ⊗ v. Symmetry
    gives the other orientation. Preservation concerns every least upper
    bound, not just a particular choice, including the empty join.

    For meet as tensor, this is the criterion of Structure/Frame.v:
    [frame_distrib] uses the other orientation and compares chosen joins
    by lattice equivalence, which is mutual order by antisymmetry in the
    setoid lattice. Uniqueness of joins up to mutual order and monotonicity
    give preservation of any representative. [frame_implication] is the
    same comprehension with meet in place of tensor. This comparison is
    mathematical: [SymmetricMonoidalPreorder] requires strict object laws,
    whereas the lattice laws hold up to setoid equivalence. Here no
    lattice, antisymmetry or cartesian tensor is required. As in Instance/Pos/AFT.v,
    the join and preservation index universes in the converse must contain
    the comprehension of elements of the carrier. *)
Section Recognition.
  Context {A : Type} {R : relation A} {P : PreOrder R}
          (D : SymmetricMonoidalPreorder P).

  Definition TensorDistributes : Type :=
    forall v : A, PreservesJoins P P (preorder_tensor_left D v).

  Definition closed_implies_distributive (H : ClosedMonoidalPreorder P D) :
    TensorDistributes :=
    fun v Ix d m h => tensor_preserves_join D H v d m h.

  Context (J : HasAllJoins R).

  (** The join exists even before assuming distributivity. *)
  Definition join_residual (v w : A) : A :=
    right_value P P (preorder_tensor_left D v) J w.

  Definition join_residual_lub (v w : A) :
    IsLUB R (fun x : {a : A & R (smp_tensor a v) w} => projT1 x)
      (join_residual v w) :=
    right_value_lub P P (preorder_tensor_left D v) J w.

  Definition join_residual_rule (H : TensorDistributes) (a v w : A) :
    R (smp_tensor a v) w <-> R a (join_residual v w) :=
    right_value_rule P P (preorder_tensor_left D v) J (H v) a w.

  Definition distributive_implies_closed (H : TensorDistributes) :
    ClosedMonoidalPreorder P D :=
    closed_monoidal_preorder P D join_residual (join_residual_rule H).

  Definition closed_iff_distributive :
    ClosedMonoidalPreorder P D ↔ TensorDistributes :=
    (closed_implies_distributive, distributive_implies_closed).

  Definition distributive_join_complete_is_quantale (H : TensorDistributes) :
    Quantale P := {|
      q_monoidal := D;
      q_closed := distributive_implies_closed H;
      q_joins := J
    |}.
End Recognition.

Definition quantale_implies_distributive {A : Type} {R : relation A}
    {P : PreOrder R} (Q : Quantale P) : TensorDistributes (@q_monoidal _ _ P Q) :=
  closed_implies_distributive _ (@q_closed _ _ P Q).

(** A quantale on the same preorder but with an unrelated tensor would
    not suffice. The equalities fix the two input data, not morphisms. *)
Definition quantale_iff_distributive {A : Type} {R : relation A}
    {P : PreOrder R} (D : SymmetricMonoidalPreorder P) (J : HasAllJoins R) :
    {Q : Quantale P & (@q_monoidal _ _ P Q = D) * (@q_joins _ _ P Q = J)}
      ↔ TensorDistributes D.
Proof.
  split.
  - intros [Q [E _]]. rewrite <- E. exact (quantale_implies_distributive Q).
  - intro H. exists (distributive_join_complete_is_quantale D J H).
    split; reflexivity.
Defined.
