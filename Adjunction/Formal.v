Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Adjunction.
Require Import Category.Construction.Opposite.
Require Import Category.Construction.Comma.
Require Import Category.Construction.Comma.Limit.
Require Import Category.Functor.Opposite.
Require Import Category.Functor.Diagonal.
Require Import Category.Instance.One.
Require Import Category.Instance.Sets.
Require Import Category.Structure.Initial.
Require Import Category.Structure.Terminal.
Require Import Category.Structure.Cone.
Require Import Category.Structure.Limit.
Require Import Category.Structure.Limit.Preservation.
Require Import Category.Structure.Limit.Initial.
Require Import Category.Theory.Universal.Arrow.
Require Import Category.Theory.Universal.Arrow.Dual.
Require Import Category.Adjunction.Opposite.
Require Import Category.Adjunction.GAFT.
Require Import Category.Adjunction.Continuity.

(** * Mac Lane §X.1, Theorem 2: the formal adjoint criterion

    No solution set or completeness of A is needed. The only limits
    demanded are those of the projections out of the comma categories.
    Preservation concerns the image cones themselves. In the forward
    direction evaluate the projection at the unit. In the reverse
    direction [comma_limit] lifts the chosen limit to a limit of the
    identity, so Lemma 1 supplies the universal arrow. *)
Section FormalLeft.
Context {A X : Category} (G : A ⟶ X).
Definition under_projection (x : X) : (=(x) ↓ G) ⟶ A :=
  @comma_proj2 _ _ _ (=(x)) G.

Definition under_limits_of_adjunction {F : X ⟶ A} (H : F ⊣ G) (x : X) :
  Limit (under_projection x) :=
  initial_Limit (comma_initial_of_adjunction H x) (under_projection x).

Context (P : ContinuousFunctor G).
Definition formal_preserves_image : @PreservesImageLimit _ _ G :=
  fun J D L => P J D (@limit_cone _ _ _ L) (@ump_limits _ _ _ L).

(** [Gdiag Id] has the projection's legs but a different functor record. *)
Definition projected_identity_limit (x : X) (L : Limit (under_projection x)) :
  Limit (@Gdiag A X G x _ (@Id (=(x) ↓ G))).
Proof.
  pose (D := @Gdiag A X G x _ (@Id (=(x) ↓ G))).
  refine (@Build_Limit _ _ _ (@Build_Cone _ _ D vertex_obj[L]
    (@Build_ACone _ _ _ D (cone_leg L) (fun i j f => cone_leg_coh L f))) _).
  intro N; exact (@ump_limits _ _ _ L (@Build_Cone _ _ (under_projection x) vertex_obj[N]
    (@Build_ACone _ _ _ (under_projection x) (cone_leg N) (fun i j f => cone_leg_coh N f)))).
Defined.

Definition under_identity_limit (x : X) (L : Limit (under_projection x)) :
  Limit (@Id (=(x) ↓ G)) :=
  @comma_limit A X G x formal_preserves_image _ (@Id (=(x) ↓ G)) (projected_identity_limit x L).

Definition formal_universal_arrow (x : X) (L : Limit (under_projection x)) :
  UniversalArrow x G :=
  {| arrow_initial := Initial_from_IsInitialObj
      (initial_of_identity_limit (under_identity_limit x L)) |}.

Context (L : ∀ x, Limit (under_projection x)).
Definition formal_left : X ⟶ A :=
  LeftAdjointFunctorFromUniversalArrows G (fun x => formal_universal_arrow x (L x)).
Definition formal_left_adjunction : formal_left ⊣ G :=
  AdjunctionFromUniversalArrows G (fun x => formal_universal_arrow x (L x)).

Example formal_left_obj (x : X) : formal_left x = vertex_obj[L x] := eq_refl.

Lemma formal_left_transpose (x : X) (a : A) (g : x ~> G a) :
  from (@adj _ _ _ _ formal_left_adjunction x a) g ≈
    cone_leg (@limit_cone _ _ _ (L x)) ((ttt,a); g).
Proof.
  apply (uniqueness (@ump_universal_arrows _ _ x G (formal_universal_arrow x (L x)) a g)).
  symmetry. exact (@phi_commutes _ _ G x formal_preserves_image _
    (@Id (=(x) ↓ G)) (projected_identity_limit x (L x)) ((ttt,a);g)).
Qed.
End FormalLeft.

Definition formal_left_iff {A X : Category} (G : A ⟶ X) :
  (∃ F : X ⟶ A, F ⊣ G) ↔ ContinuousFunctor G ∧ (∀ x, Limit (under_projection G x)).
Proof.
  split.
  - intros [F H]; exact (right_adjoint_Continuous H, under_limits_of_adjunction G H).
  - intros [P L]; exact (formal_left G P L; formal_left_adjunction G P L).
Defined.

(** * The dual criterion (Exercise 1)

    The index of the colimit is the ordinary comma [F ↓ =(x)].
    A cone in the opposite has the unit coordinate on the other side;
    interchange the coordinates and reverse the square proof. *)
Section FormalRight.
Context {A X : Category} (F : A ⟶ X).
Definition over_projection (x : X) : (F ↓ =(x)) ⟶ A :=
  @comma_proj1 _ _ _ F (=(x)).

Definition over_colimits_of_adjunction {G : X ⟶ A} (H : F ⊣ G) (x : X) :
  Colimit (over_projection x) :=
  terminal_Colimit (couniversal_arrow_terminal
    (@universal_arrow_of_adjunction (A^op) (X^op) (G^op) (F^op)
      (Opposite_Adjunction F G H) x)) (over_projection x).

Local Abbreviation U := (Opposite_Functor F).
Local Abbreviation Q x := (@under_projection (A^op) (X^op) U x).
Local Abbreviation K x := ((over_projection x)^op)%functor.

Definition over_as_under (x : X) (N : Cocone (over_projection x)) : Cone (Q x).
Proof.
  refine (@Build_Cone _ _ (Q x) vertex_obj[N]
    (@Build_ACone _ _ _ (Q x) (fun j => cone_leg N ((snd (`1 j),ttt); `2 j)) _)).
  intros i j f.
  exact (@cone_leg_coh _ _ _ N ((snd (`1 i),ttt); `2 i) ((snd (`1 j),ttt); `2 j)
    ((snd (`1 f),ttt); symmetry (`2 f))).
Defined.

Definition under_as_over (x : X) (N : Cone (Q x)) : Cocone (over_projection x).
Proof.
  refine (@Build_Cone _ _ (K x) vertex_obj[N]
    (@Build_ACone _ _ _ (K x) (fun j => cone_leg N ((ttt,fst (`1 j)); `2 j)) _)).
  intros i j f.
  exact (@cone_leg_coh _ _ _ N ((ttt,fst (`1 i)); `2 i) ((ttt,fst (`1 j)); `2 j)
    ((ttt,fst (`1 f)); symmetry (`2 f))).
Defined.

Definition over_colimit_as_under_limit (x : X) (L : Colimit (over_projection x)) :
  Limit (Q x).
Proof.
  refine (@Build_Limit _ _ _ (over_as_under x (@limit_cone _ _ _ L)) _).
  intro N; pose (m := @ump_limits _ _ _ L (under_as_over x N)).
  refine (Build_Unique _ _ _ (unique_obj m) _ _).
  - intros [[[] a] g]; exact (unique_property m ((a,ttt);g)).
  - intros u hu; apply (uniqueness m); intros [[a []] g]; exact (hu ((ttt,a);g)).
Defined.

Context (P : CocontinuousFunctor F).
Definition formal_op_continuous : @ContinuousFunctor (A^op) (X^op) U.
Proof using Type P.
  intros J D N HN M.
  exact (P (J^op)%category (D^op)%functor N HN
    (@cone_op_comp_inv (J^op) A X (D^op) F M)).
Defined.

Context (L : ∀ x, Colimit (over_projection x)).
Definition formal_couniversal_arrow (x : X) : CouniversalArrow x F :=
  @formal_universal_arrow (A^op) (X^op) U formal_op_continuous x
    (over_colimit_as_under_limit x (L x)).

Definition formal_right : X ⟶ A :=
  RightAdjointFunctorFromCouniversalArrows F formal_couniversal_arrow.
Definition formal_right_adjunction : F ⊣ formal_right :=
  AdjunctionFromCouniversalArrows F formal_couniversal_arrow.

Example formal_right_obj (x : X) : formal_right x = vertex_obj[L x] := eq_refl.

Lemma formal_right_transpose (a : A) (x : X) (g : F a ~> x) :
  to (@adj _ _ _ _ formal_right_adjunction a x) g ≈
    cone_leg (@limit_cone _ _ _ (L x)) ((a,ttt); g).
Proof.
  exact (@formal_left_transpose (A^op) (X^op) U formal_op_continuous
    (fun y => over_colimit_as_under_limit y (L y)) x a g).
Qed.
End FormalRight.

Definition formal_right_iff {A X : Category} (F : A ⟶ X) :
  (∃ G : X ⟶ A, F ⊣ G) ↔ CocontinuousFunctor F ∧ (∀ x, Colimit (over_projection F x)).
Proof.
  split.
  - intros [G H]; exact (left_adjoint_Cocontinuous H, over_colimits_of_adjunction F H).
  - intros [P L]; exact (formal_right F P L; formal_right_adjunction F P L).
Defined.
