Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Theory.Adjunction.
Require Import Category.Theory.Kan.Extension.
Require Import Category.Instance.Fun.
Require Import Category.Instance.One.
Require Import Category.Construction.Opposite.
Require Import Category.Structure.Cone.
Require Import Category.Structure.Limit.
Require Import Category.Structure.Limit.Preservation.
Require Import Category.Structure.Complete.
Require Import Category.Structure.Limit.Kan.Pointwise.
Require Import Category.Theory.Kan.Assembly.

(** * Existence of Kan extensions (Mac Lane §X.3 Corollary 2;
    Riehl §6.2 Corollary 6.2.7)

    Pointwiseness tests the canonical cone, not merely its vertex.
    At b the legs are ε_a ∘ R(f) for f : b → F a; dually the injections
    are L(f) ∘ η_a for f : F a → b. Use the actual counit and unit of
    the adjunctions, not the local transformations used to build them. *)
Section Pointwise.
Context {A B C : Category} (F : A ⟶ B).

Definition PointwiseRightKan (R : @RightKan A B F C) : Type :=
  ∀ (X : A ⟶ C) (b : B),
    IsLimitCone (@ran_ump_cone A B F C X (@Ran _ _ _ _ R X)
      (@counit _ _ _ _ (@ran_adjoint _ _ _ _ R) X) b).

Definition PointwiseLeftKan (L : @LeftKan A B F C) : Type :=
  ∀ (X : A ⟶ C) (b : B),
    IsColimitCocone (@lan_ump_cocone A B F C X (@Lan _ _ _ _ L X)
      (@unit _ _ _ _ (@lan_adjoint _ _ _ _ L) X) b).
End Pointwise.

(** The source objects and the homs of B fit in the shape universe s;
    B's objects need not. The shared hom level h is the one used by
    [Complete] for both diagram and codomain. Keep the level t of natural
    transformations separate: identifying it with s would also bound
    the objects of B by s when assembling the adjunction. *)
Section KanExistence.
Universes s h bo co ao t.
Constraint ao <= s.
Constraint s <= t.
Constraint bo <= t.
Constraint h <= s.
Context {A : Category@{ao h h}} {B : Category@{bo h h}}
        {C : Category@{co h h}} (F : A ⟶ B).

Section Right.
Context (K : @Complete@{s s h co} C).

Definition complete_local_ran (X : A ⟶ C) : LocalRightKan@{ao h bo h co h _ t t} F X :=
  @Pointwise_LocalRightKan A B F C X (fun b => K _ _).

Definition complete_right_kan : @RightKan A B F C :=
  right_kan_from_local F complete_local_ran.

Theorem complete_right_kan_pointwise : PointwiseRightKan F complete_right_kan.
Proof.
  intros X b.
  pose (lim := fun y => K _ (@ran_comma_diagram A B F C X y)).
  refine (limitcone_transport _ (limit_limitcone (lim b))).
  exists (@iso_id C (ran_obj X lim b)).
  intro x; destruct x as [[t a] f]; destruct t.
  etransitivity; [ apply id_right |].
  etransitivity.
  { apply compose_respects;
      [ exact (right_kan_from_local_counit F complete_local_ran X a) | reflexivity ]. }
  etransitivity; [ exact (ran_fmap_leg X lim f (@ran_id_obj A B F a)) |].
  exact (ran_leg_transport X lim (ttt, a) (id ∘ f) f (id_left f)).
Qed.
End Right.

Section Left.
Context (K : @Cocomplete@{s s h co} C).

Definition cocomplete_local_lan (X : A ⟶ C) : LocalLeftKan@{ao h bo h co h _ t t} F X :=
  @Pointwise_LocalLeftKan A B F C X (fun b => K _ _).

Definition cocomplete_left_kan : @LeftKan A B F C :=
  left_kan_from_local F cocomplete_local_lan.

Theorem cocomplete_left_kan_pointwise : PointwiseLeftKan F cocomplete_left_kan.
Proof.
  intros X b.
  pose (colim := fun y => K _ (@lan_comma_diagram A B F C X y)).
  refine (limitcone_transport _ (limit_limitcone (colim b))).
  exists (@iso_id (C^op) (lan_obj X colim b)).
  intro x; destruct x as [[a t] f]; destruct t.
  etransitivity; [ apply id_right |].
  etransitivity.
  { exact (compose_respects (lan_fmap X colim f) _ (reflexivity _)
      _ _ (left_kan_from_local_unit F cocomplete_local_lan X a)). }
  etransitivity; [ exact (lan_fmap_inj X colim f (@lan_id_obj A B F a)) |].
  exact (lan_inj_transport X colim (a, ttt) (f ∘ id) f (id_right f)).
Qed.
End Left.
End KanExistence.
