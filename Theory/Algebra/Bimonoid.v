Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Functor.Bifunctor.
Require Import Category.Construction.Opposite.
Require Import Category.Structure.Monoidal.
Require Import Category.Structure.Monoidal.Braided.
Require Import Category.Structure.Monoidal.Symmetric.
Require Import Category.Theory.Algebra.Monoid.
Require Import Category.Theory.Algebra.Comonoid.
Require Import Category.Theory.Algebra.Monoid.Hom.
Require Import Category.Theory.Algebra.Comonoid.Hom.
Require Import Category.Theory.Algebra.CommutativeMonoid.
Require Import Category.Theory.Algebra.CommutativeComonoid.
Require Import Category.Construction.Opposite.Monoidal.
Require Import Category.Structure.Monoidal.Braided.Proofs.

(** * Bicommutative bimonoids

    We use the convention of Seven Sketches §5.4: both structures
    are commutative. The unitors in the two middle laws are needed
    outside strict PROPs. These are the four interaction equations for
    the add/zero and copy/discard part of the matrix presentation. *)
Section Bimonoids.
Context {C : Category} `{S : @SymmetricMonoidal C}.

Class Bimonoid (X : C) : Type := {
  bim_monoid : CommutativeMonoid X;
  bim_comonoid : CommutativeComonoid X;
  bim_product :
    ccomon_delta bim_comonoid ∘ cmon_mu bim_monoid ≈
    bimap (cmon_mu bim_monoid) (cmon_mu bim_monoid) ∘ swap_inner X X X X ∘
    bimap (ccomon_delta bim_comonoid) (ccomon_delta bim_comonoid);
  bim_counit :
    ccomon_epsilon bim_comonoid ∘ cmon_mu bim_monoid ≈
    to (@unit_left C _ I) ∘ bimap (ccomon_epsilon bim_comonoid) (ccomon_epsilon bim_comonoid);
  bim_unit :
    ccomon_delta bim_comonoid ∘ cmon_eta bim_monoid ≈
    bimap (cmon_eta bim_monoid) (cmon_eta bim_monoid) ∘ from (@unit_left C _ I);
  bim_bit : ccomon_epsilon bim_comonoid ∘ cmon_eta bim_monoid ≈ id[I]
}.

Class BimonoidHom {X Y : C} (A : Bimonoid X) (B : Bimonoid Y) (f : X ~> Y) : Type := {
  bim_hom_monoid : MonoidHom (@cmon_monoid _ _ _ (@bim_monoid X A))
    (@cmon_monoid _ _ _ (@bim_monoid Y B)) f;
  bim_hom_comonoid : ComonoidHom (@ccomon_comonoid _ _ _ (@bim_comonoid X A))
    (@ccomon_comonoid _ _ _ (@bim_comonoid Y B)) f
}.
End Bimonoids.

Section BimonoidDuality.
Context {C : Category} `{S : @SymmetricMonoidal C} {X : C}.
Local Abbreviation Sop := (@Symmetric_op C S).
Lemma swap_inner_op :
  @swap_inner (C^op) Sop X X X X ≈[C] @swap_inner C S X X X X.
Proof.
  unfold swap_inner. cbn. rewrite !comp_assoc. reflexivity.
Qed.

Definition Bimonoid_to_op (B : @Bimonoid C S X) : @Bimonoid (C^op) Sop X.
Proof.
  refine (@Build_Bimonoid _ Sop X
    (CommutativeComonoid_to_op_Monoid (@bim_comonoid _ _ _ B))
    (CommutativeMonoid_to_op_Comonoid (@bim_monoid _ _ _ B)) _ _ _ _).
  - cbn. rewrite swap_inner_op, comp_assoc. exact (@bim_product _ _ _ B).
  - exact (@bim_unit _ _ _ B).
  - exact (@bim_counit _ _ _ B).
  - exact (@bim_bit _ _ _ B).
Defined.

Definition op_to_Bimonoid (B : @Bimonoid (C^op) Sop X) : @Bimonoid C S X.
Proof.
  refine (@Build_Bimonoid C S X
    (op_CommutativeComonoid_to_Monoid (@bim_comonoid _ _ _ B))
    (op_CommutativeMonoid_to_Comonoid (@bim_monoid _ _ _ B)) _ _ _ _).
  - pose proof (@bim_product _ _ _ B) as E.
    cbn in E. rewrite swap_inner_op, comp_assoc in E. exact E.
  - exact (@bim_unit _ _ _ B).
  - exact (@bim_counit _ _ _ B).
  - exact (@bim_bit _ _ _ B).
Defined.

Definition bimonoid_op_iff : @Bimonoid C S X ↔ @Bimonoid (C^op) Sop X :=
  (Bimonoid_to_op, op_to_Bimonoid).
End BimonoidDuality.
