Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Construction.Opposite.
Require Import Category.Structure.Initial.
Require Import Category.Structure.Pushout.
Require Import Category.Structure.Coequalizer.
Require Import Category.Structure.Pullback.Reduction.
Require Import Category.Structure.Limit.Product.Finite.
Require Export Category.Structure.Limit.Finite.

(** * Seven Sketches, Proposition 6.32

    [FinitelyCocomplete] already quantifies over every [FiniteCategory].
    Use the duality conversions rather than enumerating generating shapes
    again. The induction in the pushout construction is [fin_prod] in the
    opposite category: it folds the [fc_size] slots of [fl_ofam] and
    [fl_afam] from the initial object, using a pushout for each binary
    coproduct. The dual of [retract_product] removes repeated object
    slots. The final coequalizer imposes the arrow equations together.
    With finite coproducts supplied directly we can use them as given. *)

Definition FinitelyCocomplete_HasCoequalizers {C : Category}
  (H : @FinitelyCocomplete C) : HasCoequalizers C :=
  HasCoequalizers_of_HasEqualizers_op
    (FinitelyComplete_HasEqualizers (FinitelyCocomplete_FinitelyComplete_op H)).

Definition FinitelyCocomplete_HasFiniteCoproducts {C : Category}
  (H : @FinitelyCocomplete C) : HasFiniteCoproducts C :=
  Cocartesian_Initial_HasFiniteCoproducts
    (FinitelyComplete_Cartesian (FinitelyCocomplete_FinitelyComplete_op H))
    (FinitelyCocomplete_Initial H).

Definition finite_colimits_from_coequalizers_and_coproducts {C : Category}
  (E : HasCoequalizers C) (P : HasFiniteCoproducts C) : @FinitelyCocomplete C :=
  FinitelyComplete_op_FinitelyCocomplete
    (@finitely_complete_from_finite_products (C^op) P
      (HasEqualizers_op_of_HasCoequalizers E)).

Definition finite_colimits_from_initial_and_pushouts {C : Category}
  (I : @Initial C) (P : HasPushouts C) : @FinitelyCocomplete C :=
  finitely_cocomplete_of_pushouts_initial P I.

Theorem FinitelyCocomplete_iff_coequalizers_coproducts (C : Category) :
  @FinitelyCocomplete C ↔ (HasCoequalizers C * HasFiniteCoproducts C)%type.
Proof.
  split.
  - intro H. exact (FinitelyCocomplete_HasCoequalizers H,
                    FinitelyCocomplete_HasFiniteCoproducts H).
  - intros [E P]. exact (finite_colimits_from_coequalizers_and_coproducts E P).
Defined.

Definition pushouts_initial_of_coequalizers_coproducts {C : Category}
  (E : HasCoequalizers C) (P : HasFiniteCoproducts C) :
  (HasPushouts C * @Initial C)%type :=
  (@HasPushouts_of_Cocartesian_HasCoequalizers C
     (HasFiniteCoproducts_Cocartesian P) E, HasFiniteCoproducts_Initial P).

Theorem pushouts_initial_iff_coequalizers_coproducts (C : Category) :
  (HasPushouts C * @Initial C)%type ↔ (HasCoequalizers C * HasFiniteCoproducts C)%type.
Proof.
  split.
  - intros [P I]. exact (fst (FinitelyCocomplete_iff_coequalizers_coproducts C)
                           (finite_colimits_from_initial_and_pushouts I P)).
  - intros [E P]. exact (pushouts_initial_of_coequalizers_coproducts E P).
Defined.
