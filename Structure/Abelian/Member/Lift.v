Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Morphisms.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Additive.
Require Import Category.Structure.Preadditive.
Require Import Category.Structure.AbCategory.
Require Import Category.Structure.Equalizer.Difference.
Require Import Category.Structure.Abelian.
Require Import Category.Structure.Abelian.Exact.
Require Import Category.Structure.Abelian.Member.

(** * Lifting representatives after epic refinement

    A lift of a representative may require an epic change of domain. This
    is exactly the common-refinement rule of [member_exact_at], expressed
    so that two successive changes of domain can be composed explicitly. *)
Section LocalLifts.
Context {C : Category} {A : Abelian C}.
Definition LocalLift {a b z : C} (f : a ~> b) (y : z ~> b) :=
  ∃ (t : C) (p : t ~> z) (x : t ~> a), Epic p ∧ f ∘ x ≈ y ∘ p.

Local Lemma lift_of_member {a b z : C} (f : a ~> b) (y : z ~> b) :
  (∃ x : Member a, member_map f x ≡ₘ member y) → LocalLift f y.
Proof.
  intros [x [t [u [p [_ [P E]]]]]]. exists t, p, (`2 x ∘ u).
  split; [exact P |]. rewrite comp_assoc. exact E.
Defined.

Lemma epic_local_lift {a b z : C} (f : a ~> b) (E : Epic f) (y : z ~> b) : LocalLift f y.
Proof using A. apply lift_of_member. exact (fst (member_epic_surjective f) E (member y)). Defined.

Lemma exact_at_local_lift {a b c : C} (f : a ~> b) (g : b ~> c) :
  ExactAt f g ↔ ((g ∘ f ≈ zero_mor) ∧
    (∀ (z : C) (y : z ~> b), g ∘ y ≈ zero_mor → LocalLift f y)).
Proof.
  split.
  - intro E. destruct (fst (member_exact_at f g) E) as [Z L]. split; [exact Z |].
    intros z y H. apply lift_of_member, L. exact (snd (member_map_zero_iff g (member y)) H).
  - intros [Z L]. apply (snd (member_exact_at f g)). split; [exact Z |].
    intros [z y] H. destruct (L z y (fst (member_map_zero_iff _ _) H)) as [t [p [x [P E]]]].
    exists (member x). exact (member_cover (member_map f (member x)) (member y) p P E).
Defined.

Lemma coker_local_lift {a b z : C} (f : a ~> b) (y : z ~> b) :
  abelian_coker f ∘ y ≈ zero_mor → LocalLift f y.
Proof.
  pose proof (snd (short_right_exact_iff_cokernel f _) (abelian_coker_is f)) as E.
  exact (snd (fst (exact_at_local_lift f _) (fst E)) z y).
Defined.

(** Subtract aligned representatives, never equivalence classes of members. *)
Lemma ab_difference_killed {z a b : C} (g : a ~> b) (x y : z ~> a) :
  g ∘ x ≈ g ∘ y → g ∘ ab_difference x y ≈ zero_mor.
Proof.
  intro E. rewrite ab_difference_postcompose. transitivity (@pzero C (@additive_preadditive C abelian_additive) z b);
    [exact (snd (ab_difference_zero_iff (A := Additive_AbEnriched abelian_additive) _ _) E) | apply pzero_zero_mor].
Qed.
Lemma ab_difference_unchanged {z a b : C} (g : a ~> b) (x y : z ~> a) :
  g ∘ y ≈ zero_mor → g ∘ ab_difference x y ≈ g ∘ x.
Proof.
  intro E. rewrite ab_difference_postcompose, E, <- (@pzero_zero_mor C (@additive_preadditive C abelian_additive) _ z b).
  unfold ab_difference. now rewrite abneg_pzero, padd_zero_right.
Qed.
End LocalLifts.
