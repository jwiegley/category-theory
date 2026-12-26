Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Morphisms.
Require Import Category.Theory.Morphisms.Classes.
Require Import Category.Structure.Pullback.
Require Import Category.Structure.Coequalizer.
Require Import Category.Structure.Factorization.
Require Import Category.Structure.Regular.
Require Import Category.Structure.Topos.Factorization.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Image.
Require Import Category.Instance.Sets.Factorization.
Require Import Category.Instance.FinSet.
Require Import Category.Instance.FinSet.Classifier.
Require Import Category.Instance.FinSet.Topos.
Require Import Category.Instance.FinSet.Subobject.
Require Import Category.Instance.FinSet.QuotObj.
Require Import Category.Instance.FinSet.Skeleton.

(** * Computing the epi-mono factorization at FinSet

    The default [Topos_OFS] uses the general coequalizers obtained by
    monadicity. Even the middle object of the identity on 1 does not
    reduce to 1 by conversion there. We run the same construction with
    the counted image as the kernel-pair quotient, and compare the two
    choices by an isomorphism commuting with both legs. *)

Definition FinSet_Topos_Regular : Regular FinSet :=
  @Topos_Regular FinSet FinSet_Topos.

Definition FinSet_Topos_OFS : OFS (@EpiClass FinSet) (@MonoClass FinSet) :=
  @Topos_OFS FinSet FinSet_Topos.

(* Ranking gives the quotient; a cofork descends by evaluating it on
   the preimage found by finite search. The kernel pair ensures that
   choosing this representative does not change the cofork's value. *)
Definition finset_image_kernel_coeq {m n : nat} (f : m ~{FinSet}~> n) :
  IsCoequalizer (pullback_fst _ _ (kernel_pair f))
                (pullback_snd _ _ (kernel_pair f))
                (finset_image_obj f) (finset_image_factor f).
Proof.
  pose (K := kernel_pair f).
  pose (e := finset_image_factor f : m ~{FinSet}~> finset_image_obj f).
  pose (s := finset_image_witness f : finset_image_obj f ~{FinSet}~> m).
  constructor.
  - apply (monic (Monic := finset_image_monic f)).
    rewrite !comp_assoc, (finset_image_commutes f).
    exact (pullback_commutes _ _ K).
  - intros z h Hh.
    assert (D : (h ∘ s) ∘ e ≈ h).
    { assert (Hse : f ∘ (s ∘ e) ≈ f ∘ id).
      { assert (Hs : f ∘ s ≈ finset_image_mono f)
          by exact (finset_image_witness_eq f).
        rewrite comp_assoc, Hs, id_right; exact (finset_image_commutes f). }
      destruct (ump_pullbacks _ _ K _ (s ∘ e) id Hse) as [k [H1 H2] _].
      rewrite <- comp_assoc, <- H1, comp_assoc.
      transitivity ((h ∘ pullback_snd _ _ K) ∘ k).
      - apply compose_respects; [exact Hh | reflexivity].
      - rewrite <- comp_assoc, H2; cat. }
    refine {| unique_obj := h ∘ s; unique_property := D |}.
    intros d Hd; apply (epic (Epic := finset_coimage_epic f)).
    transitivity h; [exact D | now symmetry].
Defined.

Definition FinSet_Regular : Regular FinSet :=
  @topos_regular_with FinSet FinSet_Topos (fun _ _ f =>
    (finset_image_obj f; (finset_image_factor f; finset_image_kernel_coeq f))).

Definition FinSet_OFS : OFS (@EpiClass FinSet) (@MonoClass FinSet) :=
  @topos_ofs_with FinSet FinSet_Topos FinSet_Regular.

Section Comparison.
Context {m n : nat} (f : m ~{FinSet}~> n).

Definition finset_factorization := ofs_factor (OFS := FinSet_OFS) f.

Theorem finset_topos_image_unique :
  let F := ofs_factor (OFS := FinSet_Topos_OFS) f in
  ∃ i : fact_mid F ≅[FinSet] fact_mid finset_factorization,
    (to i ∘ fact_e F ≈ fact_e finset_factorization) ∧
    (fact_m finset_factorization ∘ to i ≈ fact_m F).
Proof.
  exact (factorization_unique (O := FinSet_Topos_OFS)
          (ofs_factor (OFS := FinSet_Topos_OFS) f) finset_factorization).
Qed.

(* The same finite map and its computed factors in Sets, via the canonical
   setoids. This compares the counted quotient with the sigma image. *)
Definition finset_factorization_in_sets :
    Factorization (fin_map f) EpiClass MonoClass.
Proof.
  pose (F := finset_factorization).
  refine (@Build_Factorization Sets _ _ (fin_map f) EpiClass MonoClass
    (fin_setoid (fact_mid F)) (fin_map (fact_e F)) _
    (fin_map (fact_m F)) _ (fact_comm F)).
  - apply surjective_implies_epic.
    exact (snd (finset_epic_iff_surjective _) (fact_e_in F)).
  - apply (fst (injectivity_is_monic _)).
    exact (snd (finset_monic_iff_injective _) (fact_m_in F)).
Defined.

Corollary finset_sets_image_unique :
  ∃ i : Sets_Image (fin_map f) ≅[Sets] fin_setoid (fact_mid finset_factorization),
    (to i ∘ Sets_Image_epi (fin_map f) ≈ fin_map (fact_e finset_factorization)) ∧
    (fin_map (fact_m finset_factorization) ∘ to i ≈ Sets_Image_mono (fin_map f)).
Proof. exact (sets_image_unique (fin_map f) finset_factorization_in_sets). Qed.

End Comparison.

(* A non-injective, non-surjective map: 0 and 1 go to 0, 2 goes to 2. *)
Definition finset_skip_middle : 3%nat ~{FinSet}~> 3%nat :=
  fun i => if fin_eqb i (Fin.FS (Fin.FS Fin.F1) : Fin.t 3) then i else Fin.F1.

Example finset_factorization_size :
  fact_mid (finset_factorization finset_skip_middle) = 2%nat := eq_refl.

Example finset_factorization_epi :
  let e := fact_e (finset_factorization finset_skip_middle) in
  (e Fin.F1, e (Fin.FS Fin.F1), e (Fin.FS (Fin.FS Fin.F1))) =
  (Fin.F1, Fin.F1, Fin.FS Fin.F1) := eq_refl.

Example finset_factorization_mono :
  let m := fact_m (finset_factorization finset_skip_middle) in
  (m Fin.F1, m (Fin.FS Fin.F1)) = (Fin.F1, Fin.FS (Fin.FS Fin.F1)) := eq_refl.

(* In the sigma image these two representatives have different stored
   preimages, yet agree in the image setoid. *)
Example finset_sets_image_agreement :
  let e := fact_e (ofs_factor (OFS := Sets_OFS) (fin_map finset_skip_middle)) in
  e Fin.F1 ≈ e (Fin.FS Fin.F1) := eq_refl.
