Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Morphisms.
Require Import Category.Theory.Subobject.
Require Import Category.Theory.Subobject.Quotient.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Additive.
Require Import Category.Structure.Kernel.
Require Import Category.Structure.Abelian.
Require Import Category.Structure.Abelian.Image.

Section CoimageConsumers.
Context {C : Category} `{A : @Abelian C} {x y : C} (f : x ~> y).

(* The quotient's target and its leg are the specified choices, not the
   existing image object and its epi mediator under different names. *)
Example p544_chosen_projection :
  (quot_epi (abelian_coimage_quotient f) : x ~> abelian_coker_obj (abelian_kernel f))
  ≈ abelian_coker (abelian_kernel f).
Proof. reflexivity. Qed.

Example p544_quotient_ump {z : C} (h : x ~> z)
  (Hh : h ∘ abelian_kernel f ≈ zero_mor) :
  ∃ k : quot_cod (abelian_coimage_quotient f) ~> z,
    (k ∘ quot_epi (abelian_coimage_quotient f) ≈ h) ∧
    (∀ k', k' ∘ quot_epi (abelian_coimage_quotient f) ≈ h → k' ≈ k).
Proof.
  pose proof (cokernel_desc (abelian_coimage_is f) h Hh) as D.
  exists (unique_obj D); split; [exact (unique_property D) |].
  intros k' Hk; symmetry; exact (uniqueness D k' Hk).
Qed.

(* Travel from the chosen quotient to the existing image inclusion,
   and use the inverse to transport any map out of the quotient. *)
Example p544_three_legs :
  sub_mono (abelian_image_subobject f) ∘
    (to (abelian_coimage_image_iso f) ∘ quot_epi (abelian_coimage_quotient f)) ≈ f.
Proof. rewrite comp_assoc; apply abelian_coimage_image_factorization. Qed.

Example p544_inverse_descent {z : C} (k : abelian_coimage_obj f ~> z) :
  (k ∘ from (abelian_coimage_image_iso f)) ∘ abelian_image_med f
  ≈ k ∘ abelian_coimage f.
Proof.
  rewrite <- comp_assoc.
  apply compose_respects; [reflexivity | apply abelian_coimage_image_inverse_comm].
Qed.

Example p544_unique_bridge (a b : abelian_coimage_obj f ~> abelian_image_obj f)
  (Ha : abelian_image f ∘ (a ∘ abelian_coimage f) ≈ f)
  (Hb : abelian_image f ∘ (b ∘ abelian_coimage f) ≈ f) : a ≈ b.
Proof.
  transitivity (to (abelian_coimage_image_iso f)).
  - apply abelian_coimage_image_unique; rewrite <- comp_assoc; exact Ha.
  - symmetry; apply abelian_coimage_image_unique; rewrite <- comp_assoc; exact Hb.
Qed.

Section OtherFactorization.
Context {u v : C} (e : x ~> u) (m : v ~> y) (He : Epic e) (Hm : Monic m).

(* Use an independently supplied invertible arrow. Recover that very
   arrow, not just an abstract isomorphism between the middle objects. *)
Example p544_supplied_arrow (t : u ~> v) (Ht : IsIsomorphism t)
  (H : (m ∘ t) ∘ e ≈ f) :
  ∃ (q : u ≅ abelian_coimage_obj f) (j : v ≅ abelian_image_obj f),
    (to q ∘ e ≈ abelian_coimage f) ∧ (abelian_image f ∘ to j ≈ m) ∧
    (t ≈ from j ∘ (to (abelian_coimage_image_iso f) ∘ to q)).
Proof using A C He Hm e f m u v x y.
  assert (Hf : m ∘ (t ∘ e) ≈ f) by (rewrite comp_assoc; exact H).
  destruct (abelian_coimage_image_recognition f e (IsIsoToIso t Ht) m He Hm Hf)
    as [q [j [Hq [Hj Ht']]]].
  exists q, j; split; [exact Hq |]; split; [exact Hj |].
  transitivity (from j ∘ (to j ∘ t)).
  - symmetry; rewrite comp_assoc, iso_from_to; apply id_left.
  - apply compose_respects; [reflexivity | symmetry; exact Ht'].
Qed.

(* Read the identifications as actual factorizations in the two
   preorders, including their opposite variance for quotient maps. *)
Example p544_recognized_orders (t : u ≅ v) (Hf : m ∘ (to t ∘ e) ≈ f) :
  quot_le (abelian_coimage_quotient f) (mk_quot e He) ∧
  sub_le (abelian_image_subobject f) (@Build_SubObj C y v m Hm).
Proof.
  destruct (abelian_coimage_image_legs f e t m He Hm Hf) as [Hq Hj].
  split.
  - exact (snd ((fst (quot_equiv_iff_mutual _ _)) Hq)).
  - exact (snd ((fst (sub_equiv_iff_mutual _ _)) Hj)).
Qed.
End OtherFactorization.
End CoimageConsumers.

(* Identity outer legs give an unconditional factorization of any
   isomorphism. The comparison square must still remember its forward map. *)
Example p544_invertible_input {C : Category} `{A : @Abelian C} {x y : C}
  (t : x ≅ y) :
  ∃ (q : x ≅ abelian_coimage_obj (to t)) (j : y ≅ abelian_image_obj (to t)),
    (to q ≈ abelian_coimage (to t)) ∧
    (abelian_image (to t) ∘ to j ≈ @id C y) ∧
    (to (abelian_coimage_image_iso (to t)) ∘ to q ≈ to j ∘ to t).
Proof.
  assert (H : @id C y ∘ (to t ∘ @id C x) ≈ to t)
    by (rewrite id_right; apply id_left).
  destruct (abelian_coimage_image_recognition (to t) (@id C x) t (@id C y)
              (iso_to_epic (@iso_id C x)) (iso_to_monic (@iso_id C y)) H)
    as [q [j [Hq [Hj Ht]]]].
  exists q, j; split.
  - transitivity (to q ∘ @id C x); [symmetry; apply id_right | exact Hq].
  - split; assumption.
Qed.
