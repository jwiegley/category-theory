Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Skeleton.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Adjunction.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Powerset.
Require Import Category.Instance.One.
Require Import Category.Instance.Props.
Require Import Category.Functor.Diagonal.
Require Import Category.Functor.Product.Internal.
Require Import Category.Structure.Cartesian.
Require Import Category.Structure.Cartesian.Closed.
Require Import Category.Structure.Cartesian.Closed.Adjunction.
Require Import Category.Structure.Thin.
Require Import Category.Structure.HeytingAlgebra.
Require Import Category.Structure.HeytingAlgebra.FromCategory.
Require Import Category.Adjunction.Diagonal.Product.
Require Import Category.Adjunction.Diagonal.Coproduct.
Require Import Category.Adjunction.Diagonal.Limit.

(** * The propositions under entailment (Awodey §9.4, Example 9.13)

    Thinness concerns proofs of an implication.  Antisymmetry on the
    objects, in contrast, identifies logically equivalent propositions.
    Use the existing mutual-implication setoid, not propositional
    extensionality: no equality of logically equivalent Coq types is needed. *)
Lemma Props_thin : Thin Props.
Proof. intros x y f g; exact I. Qed.

Lemma props_equiv_iso (p q : Prop) :
  @equiv _ (is_setoid Powerset_Prop_truth) p q ↔ p ≅[Props] q.
Proof.
  split; [intros [f g]; exact (thin_iso Props_thin f g)|
          intro i; exact (@conj (p → q) (q → p) (to i) (from i))].
Defined.

Lemma props_skeletal_iff_propext :
  Skeletal Props ↔ (∀ p q : Prop, (p <-> q) → p = q).
Proof.
  split.
  - intros anti p q e. destruct (props_equiv_iso p q) as [to_iso _].
    exact (anti p q (to_iso e)).
  - intros ext p q i. apply ext; exact (@conj (p → q) (q → p) (to i) (from i)).
Qed.

Definition Props_Heyting : HeytingAlgebra :=
  @BiCCC_setoid_HeytingAlgebra Props Props_Terminal Props_Initial
    Props_Cartesian Props_Cocartesian Props_thin (is_setoid Powerset_Prop_truth)
    props_equiv_iso Props_Closed.

Lemma props_heyting_order (p q : Prop) : lattice_le Props_Heyting p q ↔ (p → q).
Proof.
  exact (@thin_lattice_order_hom Props Props_Terminal Props_Initial
    Props_Cartesian Props_Cocartesian Props_thin (is_setoid Powerset_Prop_truth)
    props_equiv_iso p q).
Defined.

(** The bounds are the two adjoints of erasure.  Conjunction is right
    adjoint to the diagonal, disjunction is left adjoint to it, and
    implication is right adjoint to conjunction with a fixed proposition. *)
Definition props_top_adj : Erase Props ⊣ @Diagonal Props _1 True :=
  Terminal_Erase_Adjunction Props_Terminal.

Definition props_bottom_adj : @Diagonal Props _1 False ⊣ Erase Props :=
  Initial_Erase_Adjunction Props_Initial.

Definition props_meet_adj : Diagonal_Product Props ⊣ ×(Props) :=
  Diagonal_Product_Adjunction Props.

Definition props_join_adj : +(Props) ⊣ Diagonal_Product Props :=
  Diagonal_Coproduct_Adjunction Props.

Definition props_impl_adj (p : Prop) :
  @Prod_Functor Props Props_Cartesian p ⊣ @Exp_Functor Props _ Props_Closed p :=
  @Curry_Adjunction Props _ Props_Closed p.

(** Exercise 7: applying the counit evaluates the implication on the
    supplied proof of its premise.  Read the proof term at an argument, rather than comparing arrows
    in the trivial hom-setoid. *)
Definition props_modus_ponens (p q : Prop) : ((p → q) /\ p) → q :=
  @counit _ _ _ _ (props_impl_adj p) q.

Example props_modus_ponens_at (p q : Prop) (v : (p → q) /\ p) :
  props_modus_ponens p q v = (proj1 v) (proj2 v) := eq_refl.
