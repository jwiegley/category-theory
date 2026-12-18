Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Theory.Adjunction.
Require Import Category.Instance.Fun.
Require Import Category.Theory.Universal.Arrow.
Require Import Category.Theory.Universal.Arrow.Dual.
Require Import Category.Theory.Kan.Extension.

(** * Assembling local Kan extensions (Riehl §6.1 Proposition 6.1.6)

    The local extension of one diagram is a universal or couniversal
    arrow for precomposition. A choice at each diagram gives a global
    adjoint without any pointwiseness or size hypothesis. *)
Section KanAssembly.
Context {A B C : Category} (F : A ⟶ B).
Local Abbreviation I := (@Induced A B F C).

Definition local_lan_arrow {X : A ⟶ C} (L : LocalLeftKan F X) :
  @UniversalArrow [A,C] [B,C] X I :=
  @universal_arrow_from_UMP [A,C] [B,C] X I (@LocalLan _ _ F C X L)
    (@lan_transform _ _ F C X L) (@ump_lan _ _ F C X L).

Definition local_ran_arrow {X : A ⟶ C} (R : LocalRightKan F X) :
  @CouniversalArrow [A,C] [B,C] X I :=
  @couniversal_arrow_from_UMP [A,C] [B,C] X I (@LocalRan _ _ F C X R)
    (@ran_transform _ _ F C X R) (@ump_ran _ _ F C X R).

Definition local_lan_of_arrow {X : A ⟶ C} (U : @UniversalArrow [A,C] [B,C] X I) :
  LocalLeftKan F X :=
  {| LocalLan := @arrow_obj [A,C] [B,C] X I U;
     lan_transform := @arrow [A,C] [B,C] X I U;
     ump_lan := @ump_universal_arrows [A,C] [B,C] X I U |}.

Definition local_ran_of_arrow {X : A ⟶ C} (U : @CouniversalArrow [A,C] [B,C] X I) :
  LocalRightKan F X :=
  {| LocalRan := coarrow_obj U;
     ran_transform := coarrow U;
     ump_ran := @ump_couniversal_arrows [A,C] [B,C] X I U |}.

Definition left_kan_from_local (L : ∀ X : A ⟶ C, LocalLeftKan F X) :
  @LeftKan A B F C :=
  {| Lan := LeftAdjointFunctorFromUniversalArrows I (fun X => local_lan_arrow (L X));
     lan_adjoint := AdjunctionFromUniversalArrows I (fun X => local_lan_arrow (L X)) |}.

Definition right_kan_from_local (R : ∀ X : A ⟶ C, LocalRightKan F X) :
  @RightKan A B F C :=
  {| Ran := RightAdjointFunctorFromCouniversalArrows I (fun X => local_ran_arrow (R X));
     ran_adjoint := AdjunctionFromCouniversalArrows I (fun X => local_ran_arrow (R X)) |}.

Lemma left_kan_from_local_unit (L : ∀ X : A ⟶ C, LocalLeftKan F X) (X : A ⟶ C) :
  @unit _ _ _ _ (@lan_adjoint _ _ _ _ (left_kan_from_local L)) X
    ≈ @lan_transform _ _ F C X (L X).
Proof.
  change ((fmap[I] id ∘[ [A,C] ] @lan_transform _ _ F C X (L X))
    ≈ @lan_transform _ _ F C X (L X)).
  rewrite fmap_id; exact (@id_left [A,C] _ _ (@lan_transform _ _ F C X (L X))).
Qed.

Lemma right_kan_from_local_counit (R : ∀ X : A ⟶ C, LocalRightKan F X) (X : A ⟶ C) :
  @counit _ _ _ _ (@ran_adjoint _ _ _ _ (right_kan_from_local R)) X
    ≈ @ran_transform _ _ F C X (R X).
Proof. exact (counit_couniversal I (fun Y => local_ran_arrow (R Y)) X). Qed.
End KanAssembly.
