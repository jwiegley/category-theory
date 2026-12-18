Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Construction.Opposite.
Require Import Category.Functor.Opposite.
Require Import Category.Instance.Discrete.
Require Import Category.Structure.Cone.
Require Import Category.Structure.Limit.
Require Import Category.Structure.Limit.Preservation.
Require Import Category.Structure.Limit.Product.

(** * Weak limits and colimits (Mac Lane §X.2)

    A weak limiting cone supplies a mediator from each competing cone.
    It asserts neither uniqueness nor that the choices form a natural
    family. The dual shares the same definition in opposite categories. *)
Definition IsWeakLimit {J C : Category} {F : J ⟶ C} (N : Cone F) : Type :=
  ∀ M : Cone F, { u : vertex_obj[M] ~{C}~> vertex_obj[N] &
    ∀ j : J, cone_leg N j ∘ u ≈ cone_leg M j }.

Definition IsWeakColimit {J C : Category} {F : J ⟶ C} (N : Cocone F) : Type :=
  @IsWeakLimit (J^op) (C^op) (F^op) N.

Definition WeakLimit {J C : Category} (F : J ⟶ C) : Type :=
  { N : Cone F & IsWeakLimit N }.

Definition WeakColimit {J C : Category} (F : J ⟶ C) : Type :=
  WeakLimit (F^op).

Definition weak_of_islimit {J C : Category} {F : J ⟶ C} {N : Cone F}
  (H : IsLimitCone N) : IsWeakLimit N :=
  fun M => (unique_obj (H M); unique_property (H M)).

Definition weak_limit_of_limit {J C : Category} {F : J ⟶ C}
  (L : Limit F) : WeakLimit F :=
  (@limit_cone _ _ _ L; weak_of_islimit (limit_limitcone L)).

Definition weak_colimit_of_colimit {J C : Category} {F : J ⟶ C}
  (L : Colimit F) : WeakColimit F :=
  weak_limit_of_limit L.

Definition WeakProduct {C : Category} {A : Type} (f : A → C) : Type :=
  WeakLimit (DiscreteCat_Functor f).

Definition WeakCoproduct {C : Category} {A : Type} (f : A → C) : Type :=
  WeakColimit (DiscreteCat_Functor f).

(* A family of injections is a cocone over the discrete functor. The
   opposite of the discrete shape reverses its equality witnesses. *)
Definition weak_family_cocone {C : Category} {A : Type} (f : A → C)
  (c : C) (iota : ∀ a, f a ~{C}~> c) : Cocone (DiscreteCat_Functor f).
Proof.
  refine (@Build_Cone _ (C^op) ((DiscreteCat_Functor f)^op) c
    (@Build_ACone _ (C^op) c ((DiscreteCat_Functor f)^op) iota _)).
  intros x y e. destruct e. exact (id_right (iota y)).
Defined.

Definition weak_product_factor {C : Category} {A : Type} {f : A → C}
  (P : WeakProduct f) {c : C} (pi : ∀ a, c ~{C}~> f a) :
  { u : c ~{C}~> vertex_obj[`1 P] &
    ∀ a, cone_leg (`1 P) a ∘ u ≈ pi a } :=
  `2 P (family_cone f c pi).

Definition weak_coproduct_factor {C : Category} {A : Type} {f : A → C}
  (P : WeakCoproduct f) {c : C} (iota : ∀ a, f a ~{C}~> c) :
  { u : vertex_obj[`1 P] ~{C}~> c &
    ∀ a, u ∘ cone_leg (`1 P) a ≈ iota a } :=
  `2 P (weak_family_cocone f c iota).
