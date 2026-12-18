Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Adjunction.
Require Import Category.Structure.Initial.
Require Import Category.Structure.Terminal.
Require Import Category.Instance.Sets.
Require Import Category.Functor.Representable.
Require Import Category.Theory.Universal.Element.
Require Import Category.Theory.Universal.Arrow.
Require Import Category.Adjunction.Representability.

(** * Bénabou's collage (Mac Lane §X.1 Exercise 5)

    Adjoin an object with arrows to each old object [c] given by [K c].
    It has one endomorphism and receives no arrows from old objects.
    The only new composition law with two old objects is the action of
    [K]. A universal element of [K] is exactly a universal arrow from the
    adjoined object to the old-object inclusion, which already has such
    an arrow at every old object.

    This is the setoid-valued collage for a profunctor out of the unit.
    The separately planned enriched construction is #818, at
    [Construction/Enriched/Profunctor/Collage.v]. *)
Section Benabou.
Context {C : Category} (K : C ⟶ Sets).

Definition collage_hom (a b : option C) : SetoidObject :=
  match a, b with
  | Some x, Some y => {| carrier := x ~{C}~> y; is_setoid := @homset C x y |}
  | None, Some y => K y
  | Some _, None => @initial_obj Sets Sets_Initial
  | None, None => @terminal_obj Sets Sets_Terminal
  end.

Definition collage_id (a : option C) : collage_hom a a :=
  match a with Some x => @id C x | None => ttt end.

Definition collage_comp {a b c : option C}
  (f : collage_hom b c) (g : collage_hom a b) : collage_hom a c.
Proof.
  destruct a as [a|], b as [b|], c as [c|]; simpl in *; try contradiction.
  - exact (f ∘[C] g).
  - exact (fmap[K] f g).
  - exact f.
  - exact ttt.
Defined.

Definition Collage : Category.
Proof using Type K.
  unshelve refine (@Build_Category' (option C) (fun a b => carrier (collage_hom a b))
    (fun a b => is_setoid (collage_hom a b)) collage_id (@collage_comp) _ _ _ _).
  - intros [a|] [b|] [c|] f f' Hf g g' Hg; simpl in *; try contradiction.
    + exact (compose_respects f f' Hf g g' Hg).
    + transitivity (fmap[K] f' g).
      * exact (@fmap_respects _ _ K b c f f' Hf g).
      * exact (proper_morphism (fmap[K] f') g g' Hg).
    + exact Hf.
    + reflexivity.
  - intros [a|] [b|] f; simpl in *; try contradiction.
    + exact (id_left f).
    + exact (@fmap_id _ _ K b f).
    + destruct f; reflexivity.
  - intros [a|] [b|] f; simpl in *; try contradiction.
    + exact (id_right f).
    + reflexivity.
    + destruct f; reflexivity.
  - intros [a|] [b|] [c|] [d|] f g h; simpl in *; try contradiction.
    + exact (comp_assoc f g h).
    + symmetry; exact (@fmap_comp _ _ K b c d f g h).
    + reflexivity.
    + reflexivity.
    + reflexivity.
Defined.

Definition collage_point : Collage := None.
Definition collage_incl : C ⟶ Collage.
Proof.
  refine (@Build_Functor C Collage (@Some C) (fun _ _ f => f) _ _ _).
  - intros x y f g H; exact H.
  - intro x; reflexivity.
  - intros x y z f g; reflexivity.
Defined.

#[export] Instance collage_incl_full : Full collage_incl.
Proof. refine (@Build_Full C Collage collage_incl (fun _ _ f => f) _); reflexivity. Defined.

#[export] Instance collage_incl_faithful : Faithful collage_incl.
Proof. constructor; intros x y f g H; exact H. Qed.

Lemma collage_action {c d : C} (f : c ~{C}~> d)
  (u : collage_point ~{Collage}~> collage_incl c) :
  fmap[collage_incl] f ∘ u ≈ fmap[K] f u.
Proof. reflexivity. Qed.

Definition collage_old_universal (c : C) : UniversalArrow (collage_incl c) collage_incl.
Proof.
  refine (universal_arrow_from_UMP (collage_incl c) collage_incl c id _).
  intros d f. refine (Build_Unique _ _ _ f (symmetry (id_right f)) _).
  intros g Hg; transitivity (g ∘[C] id); [exact Hg|apply id_right].
Defined.

Definition collage_point_universal {r : C} (U : AUniversalElement K r) :
  UniversalArrow collage_point collage_incl.
Proof.
  apply (@ua_of_aua Collage C collage_point collage_incl r).
  refine (@Build_AUniversalArrow Collage C collage_point collage_incl r (@aue_elem C K r U) _).
  exact (@aue_universal C K r U).
Defined.

Definition collage_universal (R : Representable K) (x : Collage) :
  UniversalArrow x collage_incl :=
  match x as y return @UniversalArrow Collage C y collage_incl with
  | Some c => collage_old_universal c
  | None => collage_point_universal (AUniversalElement_of_UniversalElement
              (UniversalElement_of_Representable R))
  end.

Definition collage_left (R : Representable K) : Collage ⟶ C :=
  LeftAdjointFunctorFromUniversalArrows collage_incl (collage_universal R).

Definition collage_left_adjunction (R : Representable K) : collage_left R ⊣ collage_incl :=
  AdjunctionFromUniversalArrows collage_incl (collage_universal R).

Example collage_left_point (R : Representable K) :
  collage_left R collage_point = @repr_obj C K R := eq_refl.

Example collage_left_old (R : Representable K) (c : C) :
  collage_left R (collage_incl c) = c := eq_refl.

Definition collage_element_of_adjunction {F : Collage ⟶ C} (A : F ⊣ collage_incl) :
  AUniversalElement K (F collage_point).
Proof.
  pose (U := adj_unit_auniversal A collage_point).
  refine {| aue_elem := @universal_arrow _ _ _ _ _ U |}.
  exact (@universal_arrow_universal _ _ _ _ _ U).
Defined.

Definition collage_representation_of_adjunction {F : Collage ⟶ C} (A : F ⊣ collage_incl) :
  Representable K :=
  Representable_of_UniversalElement
    (UniversalElement_of_AUniversalElement (collage_element_of_adjunction A)).

Example collage_representation_obj {F : Collage ⟶ C} (A : F ⊣ collage_incl) :
  @repr_obj C K (collage_representation_of_adjunction A) = F collage_point := eq_refl.

Definition collage_representable_iff :
  Representable K ↔ (∃ F : Collage ⟶ C, F ⊣ collage_incl) :=
  (fun R => (collage_left R; collage_left_adjunction R),
   fun A => collage_representation_of_adjunction (`2 A)).
End Benabou.
