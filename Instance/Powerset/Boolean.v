(** * Boolean connectives as adjoints on a powerset

    Mac Lane, [Categories for the Working Mathematician], 2nd ed., §IV.5,
    p. 96: on subsets ordered by inclusion, union is left adjoint and
    intersection right adjoint to the diagonal. For a fixed subset [Q],
    intersection [Q ∩ −] is left adjoint to [¬Q ∪ −].

    The diagonal adjunctions and the relative implication [Q ⇒ −] are
    constructive on all respectful Prop-valued subsets. Complement here
    means pointwise negation; the Boolean step is identifying implication
    with the union, not forming the complement. The material adjunction
    holds exactly when [∀ x, Q x \/ ~ Q x]. This is a disjunction in
    [Prop], not a decision procedure for membership. Propositional
    excluded middle supplies it for every [Q]; no classical axiom is assumed. *)
Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Adjunction.
Require Import Category.Construction.Product.
Require Import Category.Functor.Diagonal.
Require Import Category.Functor.Product.Internal.
Require Import Category.Functor.Bifunctor.Partial.
Require Import Category.Adjunction.Diagonal.Product.
Require Import Category.Adjunction.Diagonal.Coproduct.
Require Import Category.Adjunction.Opposite.
Require Import Category.Theory.Equivalence.Colimit.
Require Import Category.Structure.Cartesian.
Require Import Category.Structure.Cartesian.Closed.Adjunction.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Powerset.
Require Import Category.Instance.Powerset.
Require Import Category.Instance.Powerset.BooleanAlgebra.
Require Import Category.Instance.Powerset.Closed.
Require Import Category.Instance.Powerset.Quantifier.

Section Adjoints.
Universes o u.
Context {X : SetoidObject@{o o}}.
Local Abbreviation U := (Subsets@{o u} X).
Local Abbreviation S := (carrier (Powerset_Prop_obj X)).
Local Abbreviation C := (@Subsets_Cartesian X).

Definition powerset_intersection : U ∏ U ⟶ U := @InternalProductFunctor U C.
Definition powerset_union : U ∏ U ⟶ U :=
  @InternalCoproductFunctor U (@Subsets_Cocartesian X).

Definition powerset_meet_adjunction : Diagonal_Product U ⊣ powerset_intersection :=
  @Diagonal_Product_Adjunction U C.
Definition powerset_join_adjunction : powerset_union ⊣ Diagonal_Product U :=
  @Diagonal_Coproduct_Adjunction U (@Subsets_Cocartesian X).

Section FixedSubset.
Context (Q : S).

Definition powerset_intersect_with : U ⟶ U := Partial_r powerset_intersection Q.
Definition powerset_implies : U ⟶ U := @Exp_Functor U C (@Powerset_Closed X) Q.

(** The book fixes the first factor; currying fixes the second. The
    product symmetry switches them. Thinness proves only its naturality. *)
Definition powerset_relative_adjunction : powerset_intersect_with ⊣ powerset_implies.
Proof.
  refine (adjunction_along_left_iso _ (@Curry_Adjunction U C (@Powerset_Closed X) Q)).
  exists (fun P => @prod_comm U C Q P). intros; exact I.
Defined.

(** ** Material implication *)
Definition powerset_union_complement : U ⟶ U :=
  Partial_r powerset_union (subset_complement Q).

Definition powerset_material_iso (decQ : ∀ x, Q x \/ ~ Q x) :
  powerset_implies ≈ powerset_union_complement.
Proof.
  exists (fun R => subsets_iso_of_equiv (subset_impl_complement_union Q decQ R)).
  intros; exact I.
Defined.

(** Transport the right adjoint across the comparison by applying
    left-adjoint transport in the opposite category. The resulting
    right functor sends [R] to the actual union [¬Q ∪ R]. *)
Definition powerset_implication_adjunction (decQ : ∀ x, Q x \/ ~ Q x) :
  powerset_intersect_with ⊣ powerset_union_complement :=
  @Opposite_Adjunction _ _ _ _ (adjunction_along_left_iso
    (Opposite_Functor_respects (symmetry (powerset_material_iso decQ)))
    (@Opposite_Adjunction _ _ _ _ powerset_relative_adjunction)).

(** Conversely, transposing [Q ∩ ⊤ ⊆ Q] gives [⊤ ⊆ ¬Q ∪ Q]. *)
Lemma powerset_implication_decides
  (A : powerset_intersect_with ⊣ powerset_union_complement) (x : carrier X) :
  Q x \/ ~ Q x.
Proof.
  pose proof (to (@adj _ _ _ _ A (@subset_top X) Q)
    (subset_meet_l Q (@subset_top X)) x (proj2 (subset_top_at x) I)) as hx.
  destruct (proj1 (subset_join_at (subset_complement Q) Q x) hx); [right|left]; assumption.
Qed.
End FixedSubset.
End Adjoints.

(** Evaluation, the forward leg of [subsets_one_Props : Subsets 1 ≅[Cat] Props],
    takes the three constructive operations to conjunction, disjunction
    and implication. Logical equivalence suffices; no equality of
    propositions or of categories is needed. *)
Section OnePoint.
Local Abbreviation E := subsets_one_to_Props.
Lemma powerset_one_connectives (P Q : carrier (Powerset_Prop_obj quant_one)) :
  (E (powerset_intersection (P,Q)) <-> E P /\ E Q) /\
  (E (powerset_union (P,Q)) <-> E P \/ E Q) /\
  (E (powerset_implies P Q) <-> (E P -> E Q)).
Proof.
  exact (conj (subset_meet_at P Q ttt)
           (conj (subset_join_at P Q ttt) (subset_impl_at P Q ttt))).
Qed.
End OnePoint.
