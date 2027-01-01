Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Construction.Groupoid.
Require Import Category.Construction.Groupoid.Core.
Require Import Category.Construction.Product.
Require Import Category.Functor.Bifunctor.
Require Import Category.Structure.Groupoid.
Require Import Category.Structure.Monoidal.
Require Import Category.Structure.Monoidal.Strict.
Require Import Category.Structure.Monoidal.Braided.
Require Import Category.Structure.Monoidal.Symmetric.
Require Import Category.Construction.PROP.
Require Import Category.Construction.PROP.StrictPROP.
Require Import Category.Construction.PROP.Functor.
Require Import Category.Instance.FinSet.
Require Import Category.Instance.FinSet.Skeleton.
Require Import Category.Instance.FinSet.Monoidal.
Require Import Category.Instance.FinSet.PROP.
Local Open Scope nat_scope.

(** * Finite bijections (Seven Sketches, Example 5.6)

    The core retains all objects and exactly the invertible functions.
    Its vertex groups are the symmetric groups, with equality determined
    by pointwise agreement of the forward functions. The counting theorem
    of [Instance/FinSet/Skeleton.v] excludes all other homs. *)
Definition Bij := Groupoid FinSet.
Definition Perm (n : nat) := n ~{Bij}~> n.
Definition Perm_group (n : nat) := vertex_group (core_is_groupoid FinSet) n.
Definition Bij_Forget : Bij ⟶ FinSet := Groupoid_Forget FinSet.

Lemma Bij_index {m n : nat} (f : m ~{Bij}~> n) : m = n.
Proof. exact (FinSet_skeletal f). Qed.
Lemma Bij_empty {m n : nat} (different : m <> n) : (m ~{Bij}~> n) -> False.
Proof. intro f; exact (different (Bij_index f)). Qed.

(** Disjoint union acts on both directions of the bijections. To prove
    each law it suffices to check the forward direction in FinSet. *)
Local Definition sum_iso {a b c d : nat} (f : a ~{Bij}~> b) (g : c ~{Bij}~> d) :
    (a+c) ~{Bij}~> (b+d) := @bifunctor_respects FinSet FinSet FinSet
    (@tensor FinSet FinSet_Monoidal) (a,c) (b,d) (f,g).

Definition Bij_tensor : Bij ∏ Bij ⟶ Bij.
Proof.
  refine (@Build_Functor (Bij ∏ Bij) Bij (fun p => fst p + snd p)
    (fun p q fg => sum_iso (fst fg) (snd fg)) _ _ _).
  - intros p q f g H. apply to_equiv_implies_iso_equiv.
    exact (@bimap_respects FinSet FinSet FinSet (@tensor FinSet FinSet_Monoidal)
      (fst p) (fst q) (snd p) (snd q) (to (fst f)) (to (fst g)) (fst (fst H))
      (to (snd f)) (to (snd g)) (fst (snd H))).
  - intro p. apply to_equiv_implies_iso_equiv.
    exact (@bimap_id_id FinSet FinSet FinSet (@tensor FinSet FinSet_Monoidal) (fst p) (snd p)).
  - intros p q r f g. apply to_equiv_implies_iso_equiv.
    exact (@bimap_comp FinSet FinSet FinSet (@tensor FinSet FinSet_Monoidal)
      (fst p) (fst q) (fst r) (snd r) (snd p) (snd q)
      (to (fst f)) (to (fst g)) (to (snd f)) (to (snd g))).
Defined.

#[export] Instance Bij_Monoidal : @Monoidal Bij.
Proof.
  refine {| I := (0 : obj[Bij]); tensor := Bij_tensor;
            unit_left := fun x => core_iso (@unit_left FinSet FinSet_Monoidal x);
            unit_right := fun x => core_iso (@unit_right FinSet FinSet_Monoidal x);
            tensor_assoc := fun x y z => core_iso (@tensor_assoc FinSet FinSet_Monoidal x y z) |}.
  all: intros; apply to_equiv_implies_iso_equiv.
  - exact (@to_unit_left_natural FinSet FinSet_Monoidal x y (to g)).
  - exact (@from_unit_left_natural FinSet FinSet_Monoidal x y (to g)).
  - exact (@to_unit_right_natural FinSet FinSet_Monoidal x y (to g)).
  - exact (@from_unit_right_natural FinSet FinSet_Monoidal x y (to g)).
  - exact (@to_tensor_assoc_natural FinSet FinSet_Monoidal x y z w v u (to g) (to h) (to i)).
  - exact (@from_tensor_assoc_natural FinSet FinSet_Monoidal x y z w v u (to g) (to h) (to i)).
  - exact (@triangle_identity FinSet FinSet_Monoidal x y).
  - exact (@pentagon_identity FinSet FinSet_Monoidal x y z w).
Defined.

#[export] Instance Bij_BraidedMonoidal : @BraidedMonoidal Bij.
Proof.
  refine {| braided_is_monoidal := Bij_Monoidal;
            braid := fun x y => @Build_Isomorphism FinSet (x+y) (y+x)
              (@braid FinSet FinSet_BraidedMonoidal x y)
              (@braid FinSet FinSet_BraidedMonoidal y x)
              (@braid_invol FinSet FinSet_SymmetricMonoidal y x)
              (@braid_invol FinSet FinSet_SymmetricMonoidal x y) |}.
  - intros x y f z w g. apply to_equiv_implies_iso_equiv.
    exact (@braid_natural FinSet FinSet_BraidedMonoidal x y (to f) z w (to g)).
  - intros x y z. apply to_equiv_implies_iso_equiv.
    exact (@hexagon_identity FinSet FinSet_BraidedMonoidal x y z).
  - intros x y z. apply to_equiv_implies_iso_equiv.
    exact (@hexagon_identity_sym FinSet FinSet_BraidedMonoidal x y z).
Defined.

#[export] Instance Bij_SymmetricMonoidal : @SymmetricMonoidal Bij.
Proof.
  refine {| symmetric_is_braided := Bij_BraidedMonoidal |}.
  intros x y; apply to_equiv_implies_iso_equiv.
  exact (@braid_invol FinSet FinSet_SymmetricMonoidal x y).
Defined.

Local Lemma Bij_strict_cast {a b : nat} (e : a = b) (f : a ~{Bij}~> b)
    (H : to f ≈[FinSet] match e in _ = k return a ~{FinSet}~> k with eq_refl => id end) :
  f ≈[Bij] match e in _ = k return a ~{Bij}~> k with eq_refl => id end.
Proof. destruct e. apply to_equiv_implies_iso_equiv. exact H. Qed.

#[export] Instance Bij_StrictMonoidal : @StrictMonoidal Bij.
Proof.
  refine {| strict_is_monoidal := Bij_Monoidal;
            strict_assoc_obj := @strict_assoc_obj FinSet FinSet_StrictMonoidal;
            strict_unit_left_obj := @strict_unit_left_obj FinSet FinSet_StrictMonoidal;
            strict_unit_right_obj := @strict_unit_right_obj FinSet FinSet_StrictMonoidal |}.
  - intros x y z; apply Bij_strict_cast. exact (@strict_assoc_to FinSet FinSet_StrictMonoidal x y z).
  - intro x; apply Bij_strict_cast. exact (@strict_unit_left_to FinSet FinSet_StrictMonoidal x).
  - intro x; apply Bij_strict_cast. exact (@strict_unit_right_to FinSet FinSet_StrictMonoidal x).
Defined.

Definition Bij_PROP : PROP := {|
  prop_cat := Bij;
  prop_strict := Bij_StrictMonoidal;
  prop_symmetric := Bij_SymmetricMonoidal;
  prop_monoidal_coherence := eq_refl;
  prop_of_nat := fun n => n;
  prop_unit_zero := eq_refl;
  prop_tensor_plus := fun _ _ => eq_refl
|}.
#[export] Instance Bij_StrictPROP : @StrictPROP Bij_PROP.
Proof.
  refine {| prop_of_nat_bijective := _ |}; intro x.
  refine {| unique_obj := x; unique_property := eq_refl; uniqueness := _ |}.
  intros n E; symmetry; exact E.
Defined.

Definition Bij_Forget_PROP : PROPFunctor Bij_PROP FinSet_PROP.
Proof.
  refine (@Build_PROPFunctor Bij_PROP FinSet_PROP Bij_Forget (fun _ => eq_refl) _).
  intros a b c d f g i; reflexivity.
Defined.
