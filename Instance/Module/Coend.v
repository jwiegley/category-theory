Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Algebra.Rig.
Require Import Category.Construction.Subcategory.
Require Import Category.Instance.Sets.
Require Import Category.Instance.FinSet.
Require Import Category.Instance.CMon.
Require Import Category.Instance.Ab.
Require Import Category.Instance.Mod.
Require Import Category.Instance.Mod.Free.
Require Import Category.Instance.Mod.FreeMonad.
Require Import Category.Structure.Coend.
Require Export Category.Instance.Module.Coend.BalancedCoend.
Require Export Category.Instance.Module.Coend.FiniteRank.
Require Export Category.Instance.Module.Coend.FreeCoend.

(** * Modules as coends (Mac Lane §IX.6)

    [module_tensor_coend] in BalancedCoend identifies the coend of the
    two additive actions with the balanced tensor. For Exercise 4 use
    [labelled_iso] on the skeletal category of nonempty finite ordinals
    and all functions. The argument also works with the empty ordinal
    included. [finite_rank_iso] identifies the covariant diagram's
    values with R^n; [finite_rank_fibre] computes its action there. *)
Definition nonempty_ordinals : Subcategory FinSet :=
  Build_Subcategory FinSet (fun n => (0 < n)%nat) (fun _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ _ _ _ _ => Logic.I) (fun _ _ => Logic.I).
Definition FinPositive := Sub FinSet nonempty_ordinals.
Definition positive_sets : FinPositive ⟶ Sets := OrdinalSets ◯ Incl FinSet nonempty_ordinals.
Definition singleton_ordinal : FinPositive := (1%nat; le_n 1%nat).

Section Free.
Universes h so.
Constraint Set < h.
Constraint h < so.
Context (R : RingObject@{h h h}) (X : Sets@{h so}).

Definition free_module_coend :
  coend_obj (labelled_coend R positive_sets X) ≅[RMod R] FreeMod R X :=
  labelled_iso R positive_sets X singleton_ordinal Fin.F1
    (fun n i => (((fun _ => i); Logic.I); fun _ => reflexivity i)).

Definition free_module_coend_all :
  coend_obj (labelled_coend R OrdinalSets X) ≅[RMod R] FreeMod R X :=
  labelled_iso R OrdinalSets X 1%nat Fin.F1
    (fun n i => ((fun _ => i); fun _ => reflexivity i)).

(** Reading the isomorphism on a tuple of labels and a coefficient
    vector gives the formal sum with those labels and coefficients. *)
Lemma free_module_coend_sum (n : FinPositive) (s : positive_sets n ~{Sets}~> X)
  (a : Fin.t (`1 n) → carrier (rig_setoid (ring_rig R))) :
  fv_eq (cmon_map (rm_hom (to free_module_coend))
          (cmon_map (rm_hom (labelled_leg R positive_sets X n s))
            (cmon_map (rm_hom (assemble R (`1 n))) a)))
        (fv_lc (fv_lc_map R s (coordinate_list R a))).
Proof.
  refine (fe_trans _ (evaluate_sum R positive_sets X n s (coordinate_list R a))).
  apply (proper_morphism (cmon_map (rm_hom (to free_module_coend)))).
  apply (proper_morphism (cmon_map (rm_hom (labelled_leg R positive_sets X n s)))).
  exact (assemble_list R a).
Qed.

(** The empty list also covers the zero element when X is empty and
    there is no nonempty tuple of labels. *)
Theorem free_module_coend_normal_form (t : carrier (coend_obj (labelled_coend R positive_sets X))) :
  ∃ l : list (fv_pair R X), t ≈ cmon_map (rm_hom (from free_module_coend)) (fv_lc l).
Proof.
  destruct (fv_normal_form (cmon_map (rm_hom (to free_module_coend)) t)) as [l e].
  exists l; refine (transitivity (symmetry (iso_from_to free_module_coend t)) _).
  exact (proper_morphism (cmon_map (rm_hom (from free_module_coend))) _ _ e).
Qed.
End Free.
