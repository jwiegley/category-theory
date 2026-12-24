(** * The covariant power set is lax symmetric monoidal *)

Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Structure.Terminal.
Require Import Category.Structure.Initial.
Require Import Category.Structure.Cartesian.
Require Import Category.Structure.Monoidal.Cartesian.
Require Import Category.Functor.Product.Internal.
Require Import Category.Functor.Construction.Product.
Require Import Category.Functor.Structure.Monoidal.
Require Import Category.Functor.Structure.Monoidal.Braided.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Cartesian.
Require Import Category.Instance.Sets.Powerset.

(* Fong and Spivak, Seven Sketches in Compositionality, §6.4.1, printed
   p. 204, Definition 6.68, Example 6.69 and Exercise 6.70 (#871).

   We use the endofunctor [Powerset_Prop] of Instance/Sets/Powerset.v:
   subsets are respectful [Prop]-valued predicates at carrier level [o]
   with [Set < o], and direct-image membership is truncated. We eliminate
   truncations only into propositions, without choice, classical logic or
   functional extensionality. The proof-relevant [Powerset] instead raises
   the carrier universe; [Compose] in [ap_functor_nat] requires a common hom
   universe. Both monoidal structures here are the cartesian [CC_Monoidal]. *)

Definition Powerset_unit : 1 ~{Sets}~> Powerset_Prop 1.
Proof.
  unshelve refine {| morphism := fun _ => {| morphism := fun _ => True |} |}.
  - intros u v H; split; trivial.
  - intros x y H z; split; trivial.
Defined.

Definition Powerset_product (S T : Sets) :
  Powerset_Prop S × Powerset_Prop T ~{Sets}~> Powerset_Prop (S × T).
Proof.
  unshelve refine (@Build_SetoidMorphism
    _ (is_setoid (Powerset_Prop S × Powerset_Prop T)%object)
    _ (is_setoid (Powerset_Prop (S × T)))
    (fun p => @Build_SetoidMorphism _ (is_setoid (S × T)%object)
      Prop (is_setoid Powerset_Prop_truth)
      (fun z => fst p (fst z) /\ snd p (snd z)) _) _).
  - intros [x y] [x' y'] [Hx Hy].
    destruct (proper_morphism (fst p) x x' Hx),
             (proper_morphism (snd p) y y' Hy).
    split; intros [Ha Hb]; split; auto.
  - intros [A B] [A' B'] [HA HB] [x y].
    destruct (HA x), (HB y).
    split; intros [Ha Hb]; split; auto.
Defined.

(** Exercise 6.70: the image of a rectangle under [f × g] is the
    rectangle of the two images. The reverse direction combines the two
    witnesses inside the truncation. *)
Definition Powerset_product_nat :
  ×(Sets) ◯ Powerset_Prop ∏⟶ Powerset_Prop ⟹ Powerset_Prop ◯ ×(Sets).
Proof.
  unshelve refine (@Build_Transform' _ _ _ _ _ _).
  { intro p; exact (Powerset_product (fst p) (snd p)). }
  intros [S T] [S' T'] [f g] [A B] [x' y']; split.
  - intro H; hnf in H; apply H; intros [[x y] [[Ha Hb] [Hf Hg]]]; split.
    + apply Powerset_squash_intro; exists x; exact (Ha, Hf).
    + apply Powerset_squash_intro; exists y; exact (Hb, Hg).
  - intros [H K]; hnf in H, K.
    apply H; intros [x [Ha Hf]]; apply K; intros [y [Hb Hg]].
    apply Powerset_squash_intro; exists (x, y); exact (conj Ha Hb, (Hf, Hg)).
Defined.

#[export] Instance Powerset_LaxMonoidalFunctor :
  @LaxMonoidalFunctor Sets Sets CC_Monoidal CC_Monoidal Powerset_Prop.
Proof.
  refine (@Build_LaxMonoidalFunctor Sets Sets CC_Monoidal CC_Monoidal
            Powerset_Prop Powerset_unit Powerset_product_nat _ _ _).
  - intros S [u A] x; split.
    + intro Ha; apply Powerset_squash_intro; exists (u, x).
      split; [split; [exact Logic.I | exact Ha] | reflexivity].
    + intro H; hnf in H; apply H; intros [[v y] [[_ Ha] Hy]].
      exact (proj1 (proper_morphism A y x Hy) Ha).
  - intros S [A u] x; split.
    + intro Ha; apply Powerset_squash_intro; exists (x, u).
      split; [split; [exact Ha | exact Logic.I] | reflexivity].
    + intro H; hnf in H; apply H; intros [[y v] [[Ha _] Hy]].
      exact (proj1 (proper_morphism A y x Hy) Ha).
  - intros S T U [[A B] C] [x [y z]]; split.
    + intro H; hnf in H; apply H.
      intros [[[x' y'] z'] [[[Ha Hb] Hc] [Hx [Hy Hz]]]].
      exact (conj (proj1 (proper_morphism A x' x Hx) Ha)
             (conj (proj1 (proper_morphism B y' y Hy) Hb)
                   (proj1 (proper_morphism C z' z Hz) Hc))).
    + intros [Ha [Hb Hc]]; apply Powerset_squash_intro; exists ((x, y), z).
      split; [exact (conj (conj Ha Hb) Hc) | reflexivity].
Defined.

#[export] Instance Powerset_BraidedLaxMonoidalFunctor :
  @BraidedLaxMonoidalFunctor Sets Sets CC_BraidedMonoidal CC_BraidedMonoidal
    Powerset_Prop.
Proof.
  refine (@Build_BraidedLaxMonoidalFunctor Sets Sets CC_BraidedMonoidal
            CC_BraidedMonoidal Powerset_Prop Powerset_LaxMonoidalFunctor _).
  intros S T [A B] [y x]; split.
  - intro H; hnf in H; apply H; intros [[x' y'] [[Ha Hb] [Hy Hx]]].
    exact (conj (proj1 (proper_morphism B y' y Hy) Hb)
                (proj1 (proper_morphism A x' x Hx) Ha)).
  - intros [Hb Ha]; apply Powerset_squash_intro; exists (x, y).
    split; [exact (conj Ha Hb) | reflexivity].
Defined.

Definition Powerset_SymmetricLaxMonoidalFunctor :
  @SymmetricLaxMonoidalFunctor Sets Sets CC_SymmetricMonoidal
    CC_SymmetricMonoidal Powerset_Prop := Powerset_BraidedLaxMonoidalFunctor.

(** The diagonal on a two-element set contains both diagonal points but
    not the mixed pair forced by any rectangle containing those points. *)
Local Abbreviation Two := (Powerset_Prop_fin_object 2 : obj[Sets]).

Definition Powerset_diagonal : carrier (Powerset_Prop (Two × Two)).
Proof.
  unshelve refine (@Build_SetoidMorphism _ (is_setoid (Two × Two)%object)
    _ (is_setoid Powerset_Prop_truth) (fun p => fst p = snd p) _).
  intros [x y] [x' y'] [Hx Hy].
  split; intro H.
  - exact (eq_trans (eq_sym Hx) (eq_trans H Hy)).
  - exact (eq_trans Hx (eq_trans H (eq_sym Hy))).
Defined.

Lemma Powerset_diagonal_not_product
  (p : carrier (Powerset_Prop Two × Powerset_Prop Two)%object) :
  Powerset_product Two Two p ≈ Powerset_diagonal → False.
Proof.
  destruct p as [A B]; intro H.
  destruct (proj2 (H (Fin.F1, Fin.F1)) eq_refl) as [Ha _].
  destruct (proj2 (H (Fin.FS Fin.F1, Fin.FS Fin.F1)) eq_refl) as [_ Hb].
  exact (fin2_0_ne_1 (proj1 (H (Fin.F1, Fin.FS Fin.F1)) (conj Ha Hb))).
Qed.

Theorem Powerset_lax_not_strong :
  IsIsomorphism (@lax_ap _ _ _ _ _ Powerset_LaxMonoidalFunctor Two Two) → False.
Proof.
  intros [r Hr _].
  exact (Powerset_diagonal_not_product (r Powerset_diagonal)
           (Hr Powerset_diagonal)).
Qed.

(** The former [ap_assoc] field of [LaxMonoidalFunctor] would require this
    impossible isomorphism even without specifying the comparison maps.
    At [(1, 0, 0)] the left side distinguishes the full and empty subsets
    of [1], while all subsets on the right are equivalent. *)
Local Definition empty_subset (S : Sets) : carrier (Powerset_Prop S).
Proof.
  unshelve refine {| morphism := fun _ => False |}.
  intros x y H; split; trivial.
Defined.

Lemma Powerset_no_ap_assoc_iso :
  (Powerset_Prop 1 × Powerset_Prop 0) × Powerset_Prop 0
    ≅[Sets] Powerset_Prop (1 × (0 × 0)) → False.
Proof.
  intro e.
  pose (p := ((Powerset_unit ttt, empty_subset 0), empty_subset 0)).
  pose (q := ((empty_subset 1, empty_subset 0), empty_subset 0)).
  assert (H : to e p ≈ to e q) by (intros [u [v w]]; split; contradiction).
  assert (K : p ≈ q).
  { transitivity (from e (to e p)); [symmetry; exact (iso_from_to e p) |].
    transitivity (from e (to e q)); [exact (proper_morphism (from e) _ _ H) |].
    exact (iso_from_to e q). }
  exact (proj1 (fst (fst K) ttt) Logic.I).
Qed.

Corollary Powerset_no_MonoidalFunctor :
  @MonoidalFunctor Sets Sets CC_Monoidal CC_Monoidal Powerset_Prop → False.
Proof.
  intro F.
  exact (Powerset_no_ap_assoc_iso (@ap_iso_assoc _ _ _ _ _ F 1 0 0)).
Qed.
