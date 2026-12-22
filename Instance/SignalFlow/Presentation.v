Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Algebra.Rig.
Require Import Category.Functor.Bifunctor.
Require Import Category.Structure.Monoidal.
Require Import Category.Construction.PROP.
Require Import Category.Construction.PROP.Term.
Require Import Category.Construction.PROP.Presentation.
Require Import Category.Construction.PROP.StrictPROP.
Require Import Category.Construction.PROP.Functor.
Require Import Category.Instance.Matr.
Require Import Category.Instance.Matr.PROP.
Require Import Category.Instance.SignalFlow.
Require Import Category.Instance.SignalFlow.Semantics.
Require Import Category.Instance.SignalFlow.Full.
Require Export Category.Instance.SignalFlow.Presentation.Equations.
Require Export Category.Instance.SignalFlow.Presentation.Linear.

(** * Seven Sketches, Theorem 5.60

    [separate_outputs] separates outputs, then restricts each column to the head
    and tail inputs. Hence the matrix determines the term modulo E_R.
    We can now choose the layered representative from Proposition 5.56.
    The shuffle is structural wiring between gains and sums; the three
    generator layers are comonoid, scalars and monoid. *)
Section MatrixPresentation.
Context (R : RigObject) `{L : RigCarrierLeibniz R}.
Local Abbreviation P := (SFPresented R).
Local Abbreviation D := (Mat_PROP R).
Local Abbreviation F := (@pf_functor P D (SF_semantics R)).
Local Abbreviation T := (Term (SFSig R)).

Corollary SF_presentation_sound {m n} (s t : T m n) :
  TermEqW (SFSMT R) s t → signal_matrix R s ≈[Mat R] signal_matrix R t.
Proof. exact (SF_soundness R s t). Qed.

Corollary SF_presentation_complete {m n} (s t : T m n) :
  signal_matrix R s ≈[Mat R] signal_matrix R t → TermEqW (SFSMT R) s t.
Proof. exact (@separate_outputs R L m n s t). Qed.

Definition SF_normal {m n} (A : Matrix R m n) : T m n :=
  T_comp (T_comp (T_comp (sums R m n) (shuffle R m n)) (amplifiers R m n A)) (fans R m n).

Theorem SF_normal_form {m n} (t : T m n) :
  TermEqW (SFSMT R) t (SF_normal (signal_matrix R t)).
Proof. apply SF_presentation_complete. symmetry. apply realize_roundtrip. Qed.

Lemma normal_section {m n} (A : Matrix R m n) :
  fmap[F] (SF_normal A) ≈[D] A.
Proof. exact (realize_roundtrip R A). Qed.

Definition SF_inverse : D ⟶ P.
Proof using L R.
  refine (@Build_Functor D P (fun n => n) (fun m n A => SF_normal A) _ _ _).
  - intros m n A B H. apply (@separate_outputs R L). rewrite !normal_section. exact H.
  - intro m. apply (@separate_outputs R L). rewrite normal_section, fmap_id. reflexivity.
  - intros m n p A B. apply (@separate_outputs R L).
    rewrite fmap_comp, !normal_section. reflexivity.
Defined.

Lemma normal_tensor {a b c d} (A : Matrix R a b) (B : Matrix R c d) :
  SF_normal (direct_sum R A B) ≈[P] T_tens (SF_normal A) (SF_normal B).
Proof.
  apply SF_presentation_complete.
  etransitivity; [exact (realize_roundtrip R (direct_sum R A B))|].
  symmetry. etransitivity; [apply signal_tensor|].
  exact (@bimap_respects (Mat R) (Mat R) (Mat R) (@tensor (Mat R) (Mat_Monoidal R))
    a b c d _ _ (realize_roundtrip R A) _ _ (realize_roundtrip R B)).
Qed.

Definition SF_inverse_PROP : PROPFunctor D P.
Proof using L R.
  refine (@Build_PROPFunctor D P SF_inverse (fun _ => eq_refl) _).
  intros a b c d A B.
  change (SF_normal (direct_sum R A B) ∘[P] (@id P (a+c)%nat) ≈[P]
    (@id P (b+d)%nat) ∘[P] T_tens (SF_normal A) (SF_normal B)).
  rewrite id_right, id_left. apply normal_tensor.
Defined.

Definition matrix_names : NamedPROP := Build_NamedPROP D (Mat_StrictPROP R).
Definition signal_names : NamedPROP := Build_NamedPROP P (StrictPROP_of_PresentedPROP (SFSMT R)).

Definition Mat_iso_SFPresented : matrix_names ≅[PROPCat] signal_names.
Proof using L R.
  refine (@Build_Isomorphism PROPCat matrix_names signal_names
    SF_inverse_PROP (SF_semantics R) _ _).
  - exists (fun _ => eq_refl). intros m n t. symmetry. exact (SF_normal_form t).
  - exists (fun _ => eq_refl). intros m n A. exact (normal_section A).
Defined.

Lemma normal_braid (a b : nat) :
  SF_normal (Mat_braid R a b) ≈[P] T_braid a b.
Proof.
  apply SF_presentation_complete. etransitivity; [exact (realize_roundtrip R _)|].
  symmetry. apply signal_braid.
Qed.
End MatrixPresentation.

Example Nat_matrix_presentation :
  matrix_names Nat_Rig ≅[PROPCat] signal_names Nat_Rig :=
  Mat_iso_SFPresented Nat_Rig.
