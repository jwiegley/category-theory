Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Morphisms.
Require Import Category.Theory.Morphisms.Classes.
Require Import Category.Theory.Subobject.
Require Import Category.Theory.Subobject.Quotient.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Additive.
Require Import Category.Structure.Equalizer.Fork.
Require Import Category.Structure.Kernel.
Require Import Category.Structure.Factorization.
Require Import Category.Structure.Abelian.

(** * Coimage and image in an abelian category

    Mac Lane, CWM, §VIII.3; Riehl, Category Theory in Context, §E.5.
    The coimage projection is the chosen cokernel of the kernel, not the
    already constructed epi onto the image. Those two epis coequalize the
    same pair universally, which determines the comparison between them. *)

Section Coimage.
Context {C : Category} `{A : @Abelian C}.

Definition abelian_coimage_obj {x y : C} (f : x ~> y) : C :=
  abelian_coker_obj (abelian_kernel f).

Definition abelian_coimage {x y : C} (f : x ~> y) :
  x ~> abelian_coimage_obj f :=
  abelian_coker (abelian_kernel f).

Definition abelian_coimage_is {x y : C} (f : x ~> y) :
  IsCokernel (abelian_kernel f) (abelian_coimage f) :=
  abelian_coker_is (abelian_kernel f).

Lemma abelian_coimage_epic {x y : C} (f : x ~> y) : Epic (abelian_coimage f).
Proof. exact (cokernel_epic (abelian_coimage_is f)). Qed.

Definition abelian_coimage_quotient {x y : C} (f : x ~> y) : QuotObj x :=
  mk_quot (abelian_coimage f) (abelian_coimage_epic f).

Definition abelian_image_subobject {x y : C} (f : x ~> y) : SubObj y :=
  {| sub_mono := abelian_image f; sub_is_monic := abelian_image_monic f |}.

(* The monic image inclusion does not change which arrows the epi kills.
   Thus the actual kernel leg of f is also a kernel of its image mediator. *)
Lemma abelian_image_med_kernel {x y : C} (f : x ~> y) :
  IsKernel (abelian_image_med f) (abelian_kernel f).
Proof.
  unshelve refine {| fork_eq := _ |}.
  - rewrite zero_mor_right.
    apply (@monic C _ _ (abelian_image f) (abelian_image_monic f)).
    rewrite comp_assoc, (abelian_image_med_comm f).
    rewrite (kernel_comp_zero (abelian_kernel_is f)).
    symmetry; apply zero_mor_left.
  - intros z h Hh.
    apply (kernel_desc (abelian_kernel_is f) h).
    rewrite <- (abelian_image_med_comm f), <- comp_assoc.
    rewrite Hh, zero_mor_right.
    apply zero_mor_left.
Defined.

Definition abelian_image_med_is_cokernel {x y : C} (f : x ~> y) :
  IsCokernel (abelian_kernel f) (abelian_image_med f) :=
  cokernel_of_any_kernel
    (abelian_epic_is_cokernel (abelian_image_med f) (image_mediator_epic f))
    (abelian_image_med_kernel f).

Definition abelian_coimage_image_descent {x y : C} (f : x ~> y) :
  ∃! u : abelian_coimage_obj f ~> abelian_image_obj f,
    u ∘ abelian_coimage f ≈ abelian_image_med f :=
  cokernel_desc (abelian_coimage_is f) (abelian_image_med f)
    (cokernel_comp_zero (abelian_image_med_is_cokernel f)).

Definition abelian_coimage_image_iso {x y : C} (f : x ~> y) :
  abelian_coimage_obj f ≅ abelian_image_obj f.
Proof.
  pose proof (abelian_coimage_image_descent f) as F.
  pose proof (cokernel_desc (abelian_image_med_is_cokernel f) (abelian_coimage f)
                (cokernel_comp_zero (abelian_coimage_is f))) as G.
  unshelve refine {| to := unique_obj F; from := unique_obj G |}.
  - apply (@epic C _ _ (abelian_image_med f) (image_mediator_epic f)).
    rewrite <- comp_assoc, (unique_property G), (unique_property F).
    symmetry; apply id_left.
  - apply (@epic C _ _ (abelian_coimage f) (abelian_coimage_epic f)).
    rewrite <- comp_assoc, (unique_property F), (unique_property G).
    symmetry; apply id_left.
Defined.

Lemma abelian_coimage_image_comm {x y : C} (f : x ~> y) :
  to (abelian_coimage_image_iso f) ∘ abelian_coimage f ≈ abelian_image_med f.
Proof. exact (unique_property (abelian_coimage_image_descent f)). Qed.

Lemma abelian_coimage_image_inverse_comm {x y : C} (f : x ~> y) :
  from (abelian_coimage_image_iso f) ∘ abelian_image_med f ≈ abelian_coimage f.
Proof.
  rewrite <- (abelian_coimage_image_comm f), comp_assoc, iso_from_to.
  apply id_left.
Qed.

Lemma abelian_coimage_image_factorization {x y : C} (f : x ~> y) :
  (abelian_image f ∘ to (abelian_coimage_image_iso f)) ∘ abelian_coimage f ≈ f.
Proof.
  rewrite <- comp_assoc, (abelian_coimage_image_comm f).
  apply abelian_image_med_comm.
Qed.

Lemma abelian_coimage_image_unique {x y : C} (f : x ~> y)
  (u : abelian_coimage_obj f ~> abelian_image_obj f)
  (Hu : (abelian_image f ∘ u) ∘ abelian_coimage f ≈ f) :
  u ≈ to (abelian_coimage_image_iso f).
Proof.
  apply (@epic C _ _ (abelian_coimage f) (abelian_coimage_epic f)).
  apply (@monic C _ _ (abelian_image f) (abelian_image_monic f)).
  rewrite !comp_assoc, Hu.
  symmetry; apply abelian_coimage_image_factorization.
Qed.

(* Compare the two epi-mono factorizations after absorbing t into the
   supplied epi. Transport the resulting image comparison back across
   t and the canonical isomorphism to get the quotient comparison. *)
Theorem abelian_coimage_image_recognition {x y u v : C} (f : x ~> y)
  (e : x ~> u) (t : u ≅ v) (m : v ~> y) (He : Epic e) (Hm : Monic m)
  (Hf : m ∘ (to t ∘ e) ≈ f) :
  ∃ (q : u ≅ abelian_coimage_obj f) (j : v ≅ abelian_image_obj f),
    (to q ∘ e ≈ abelian_coimage f) ∧ (abelian_image f ∘ to j ≈ m) ∧
    (to (abelian_coimage_image_iso f) ∘ to q ≈ to j ∘ to t).
Proof.
  pose (F := Build_Factorization C x y f (@EpiClass C) (@MonoClass C)
            v (to t ∘ e) (epi_compose (iso_to_epic t) He) m Hm Hf).
  destruct (factorization_unique (O:=Abelian_OFS) F (abelian_factorization f))
    as [j [Hje Hjm]].
  change (to j ∘ (to t ∘ e) ≈ abelian_image_med f) in Hje.
  change (abelian_image f ∘ to j ≈ m) in Hjm.
  exists (iso_compose (iso_sym (abelian_coimage_image_iso f)) (iso_compose j t)), j.
  split.
  - change ((from (abelian_coimage_image_iso f) ∘ (to j ∘ to t)) ∘ e
            ≈ abelian_coimage f).
    rewrite <- (comp_assoc (from (abelian_coimage_image_iso f)) (to j ∘ to t) e).
    rewrite <- (comp_assoc (to j) (to t) e).
    transitivity (from (abelian_coimage_image_iso f) ∘ abelian_image_med f).
    + apply compose_respects; [reflexivity | exact Hje].
    + apply abelian_coimage_image_inverse_comm.
  - split; [exact Hjm |].
    change (to (abelian_coimage_image_iso f) ∘
            (from (abelian_coimage_image_iso f) ∘ (to j ∘ to t)) ≈ to j ∘ to t).
    rewrite comp_assoc, iso_to_from.
    apply id_left.
Qed.

Corollary abelian_coimage_image_legs {x y u v : C} (f : x ~> y)
  (e : x ~> u) (t : u ≅ v) (m : v ~> y) (He : Epic e) (Hm : Monic m)
  (Hf : m ∘ (to t ∘ e) ≈ f) :
  (mk_quot e He ≈ abelian_coimage_quotient f) ∧
  (@Build_SubObj C y v m Hm ≈ abelian_image_subobject f).
Proof.
  destruct (abelian_coimage_image_recognition f e t m He Hm Hf)
    as [q [j [Hq [Hj _]]]].
  split.
  - apply (snd (quot_equiv_iff_iso _ _)).
    exists q; exact Hq.
  - exists j; exact Hj.
Qed.

End Coimage.
