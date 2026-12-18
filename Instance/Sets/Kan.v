Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Theory.Adjunction.
Require Import Category.Theory.Kan.Extension.
Require Import Category.Theory.Universal.Arrow.
Require Import Category.Adjunction.Representability.
Require Import Category.Construction.Opposite.
Require Import Category.Construction.Fractions.Adjunction.
Require Import Category.Functor.Opposite.
Require Import Category.Functor.Hom.
Require Import Category.Functor.Hom.Yoneda.
Require Import Category.Instance.Fun.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Complete.
Require Import Category.Instance.Sets.Cocomplete.
Require Import Category.Structure.Limit.Kan.Existence.

(** * Restriction of set-valued functors

    Fong and Spivak §3.4.3: left and right pushforward share the same
    restriction functor. The two witnesses are the existing constructions
    of limits and colimits of setoids, at small shapes. Source and target
    object levels can independently lie below the hom level. *)
Section Migration.
Universes u v ao bo.
Constraint u < v.
Constraint ao <= u.
Constraint bo <= u.
Context {A : Category@{ao u u}} {B : Category@{bo u u}} (F : A ⟶ B).
Local Abbreviation S := Sets@{u v}.

Definition sets_left_kan : @LeftKan A B F S :=
  cocomplete_left_kan F Sets_Cocomplete.

Definition sets_right_kan : @RightKan A B F S :=
  complete_right_kan F Sets_Complete.

Definition sets_adjoint_triple :
  AdjointTriple (@Lan _ _ _ _ sets_left_kan) (@Induced A B F S)
                (@Ran _ _ _ _ sets_right_kan) :=
  {| triple_left := @lan_adjoint _ _ _ _ sets_left_kan;
     triple_right := @ran_adjoint _ _ _ _ sets_right_kan |}.
End Migration.

(** Awodey §9.6 Corollary 9.17. The action of F on homs exhibits
    Y_B(F a) as universal from Y_A(a) to restriction along F^op:
    by Yoneda both factorizations are determined at the identity.
    Compare this universal arrow with the unit of any left adjoint.
    This comparison inherits [Yoneda_Lemma]'s pin: both object levels
    equal the hom level; the triple above has no such restriction. *)
Section YonedaComparison.
Universes u v.
Constraint u < v.
Context {A B : Category@{u u u}} (F : A ⟶ B).
Local Abbreviation S := Sets@{u v}.
Local Abbreviation PA := [A^op, S].
Local Abbreviation PB := [B^op, S].
Local Abbreviation I := (@Induced (A^op) (B^op) (F^op) S).
Local Abbreviation YA := (Curried_CoHom A : A ⟶ PA).
Local Abbreviation YB := (Curried_CoHom B : B ⟶ PB).

#[local] Obligation Tactic := idtac.
Program Definition yoneda_restriction (a : A) : YA a ~{PA}~> I (YB (F a)) :=
  {| transform := fun x => {| morphism := fun f => fmap[F] f |} |}.
Next Obligation. intros a x f g E; exact (@fmap_respects A B F x a f g E). Qed.
Next Obligation. intros a x y f g; symmetry; exact (@fmap_comp A B F y x a g f). Qed.
Next Obligation. intros a x y f g; exact (@fmap_comp A B F y x a g f). Qed.

Definition yoneda_restriction_universal (a : A) :
  @UniversalArrow PA PB (YA a) I.
Proof.
  refine (@universal_arrow_from_UMP PA PB (YA a) I (YB (F a))
    (yoneda_restriction a) _).
  intros P α.
  pose (e := Yoneda_Lemma A (I P) a).
  pose (d := Yoneda_Lemma B P (F a)).
  exists (from d (to e α)).
  - exact (symmetry (iso_from_to e α)).
  - intros β H.
    transitivity (from d (to d β)); [| exact (iso_from_to d β) ].
    apply proper_morphism.
    etransitivity; [ exact (H a id) |].
    exact (proper_morphism (transform[β] (F a)) _ _ (@fmap_id A B F a)).
Defined.

Context (L : @LeftKan (A^op) (B^op) (F^op) S).
Local Abbreviation T := (@Lan _ _ _ _ L).
Local Abbreviation H := (@lan_adjoint _ _ _ _ L).

Definition lan_yoneda_at (a : A) : T (YA a) ≅[PB] YB (F a) :=
  universal_arrow_iso (@adj_unit_universal PA PB T I H (YA a))
    (yoneda_restriction_universal a).

Lemma lan_yoneda_transpose (a : A) :
  to (lan_yoneda_at a) ≈ from (@adj PB PA T I H (YA a) (YB (F a))) (yoneda_restriction a).
Proof.
  apply (ua_med_unique (@adj_unit_universal PA PB T I H (YA a))
    (yoneda_restriction_universal a)).
  etransitivity; [ symmetry; exact (@to_adj_unit PB PA T I H _ _
    (from (@adj PB PA T I H (YA a) (YB (F a))) (yoneda_restriction a))) |].
  exact (iso_to_from (@adj PB PA T I H (YA a) (YB (F a))) (yoneda_restriction a)).
Qed.

Lemma lan_yoneda_natural {a b : A} (f : a ~> b) :
  to (lan_yoneda_at b) ∘[PB] fmap[T] (fmap[YA] f)
    ≈ fmap[YB] (fmap[F] f) ∘[PB] to (lan_yoneda_at a).
Proof.
  rewrite !lan_yoneda_transpose.
  etransitivity; [ symmetry; exact (@from_adj_nat_l PB PA T I H _ _ _
    (yoneda_restriction b) (fmap[YA] f)) |].
  etransitivity; [| exact (@from_adj_nat_r PB PA T I H _ _ _
    (fmap[YB] (fmap[F] f)) (yoneda_restriction a)) ].
  apply proper_morphism. intros x g. exact (@fmap_comp A B F x a b f g).
Qed.

Definition lan_yoneda : T ◯ YA ≅[[A, PB]] YB ◯ F.
Proof.
  apply equiv_iso. exists lan_yoneda_at.
  intros a b f.
  rewrite <- comp_assoc.
  etransitivity; [| apply compose_respects; [ reflexivity | exact (lan_yoneda_natural f) ] ].
  rewrite comp_assoc, iso_from_to, id_left. reflexivity.
Defined.
End YonedaComparison.

Definition sets_lan_yoneda {A B : Category} (F : A ⟶ B) :=
  lan_yoneda F (sets_left_kan (F^op)).
