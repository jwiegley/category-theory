Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Dinatural.
Require Import Category.Theory.Dinatural.Natural.
Require Import Category.Theory.Profunctor.
Require Import Category.Functor.Hom.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Fun.
Require Import Category.Structure.Coend.
Require Import Category.Instance.Sets.Coend.
Require Import Category.Construction.Profunctor.Compose.
Require Import Category.Construction.Profunctor.Laws.

(** * Diagonals of transformations of endo-profunctors *)
Section Examples.
Context {C : Category}.

Definition Hom_dinat_id : @Dinatural C Sets (Hom C) (Hom C) := dinat_id.

Context (P : C ⇸ C).

Definition prof_unit_left_dinatural : @Dinatural C Sets (prof_compose prof_id P) P :=
  Transform_Dinatural (to (prof_unit_left_iso P)).

(** On the summand indexed by [m], the diagonal component acts on a
    pair consisting of an arrow [x → m] and an element of [P(m,x)] by
    the contravariant action of [P]. *)
Lemma prof_unit_left_dinatural_inj (x m : C) :
  ditransform[prof_unit_left_dinatural] (x:=x) ∘
    @coend_inj C Sets (prof_integrand prof_id P x x)
      (SetsCoend (prof_integrand prof_id P x x)) m ≈ lu_leg P x x m.
Proof. exact (lu_to_inj P x x m). Qed.
End Examples.
