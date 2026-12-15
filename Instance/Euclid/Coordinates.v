Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Algebra.Rig.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Dinatural.
Require Import Category.Construction.Opposite.
Require Import Category.Construction.Product.
Require Import Category.Construction.Subcategory.
Require Import Category.Functor.Opposite.
Require Import Category.Instance.Sets.
Require Import Category.Instance.CMon.
Require Import Category.Instance.Ab.
Require Import Category.Instance.Rng.
Require Import Category.Instance.Mod.
Require Import Category.Instance.Matr.
Require Import Category.Instance.FdVect.
Require Import Category.Instance.FdVect.DoubleDual.

(** * A self-duality on form-preserving maps (Mac Lane §IX.4)

    [FdVectObject] already supplies coordinates. Declare that basis
    orthonormal, but do not require maps to preserve it: the condition
    on arrows is preservation of the form alone. In particular, maps
    need not be surjective. This is why the dual acts by precomposition,
    not by taking inverses as one could on a groupoid.

    The algebraic part works over any field. Positive definiteness is
    a separate property of the real specialization. *)
Section Form.
Context (F : FieldObject).
Local Abbreviation Vec := (fun V : FdVectObject F => carrier (cmon_setoid V)).

Definition coordinate_pairing (V : FdVectObject F) (x y : Vec V) :
  carrier (rig_setoid F) :=
  fin_sum (field_ring F) (fun i => rig_mul F (fdv_coord V x i) (fdv_coord V y i)).

Lemma coordinate_pairing_sym (V : FdVectObject F) (x y : Vec V) :
  coordinate_pairing V x y ≈ coordinate_pairing V y x.
Proof. apply fin_sum_respects; intro i; apply field_comm. Qed.

(** The existing coordinate isomorphism into the linear dual represents
    precisely this form. Both variables are linear: the first by the
    outer module map, the second by the functional it returns. *)
Lemma coordinate_riesz (V : FdVectObject F) (x y : Vec V) :
  cmon_map (rm_hom (cmon_map (rm_hom (to (fd_dual_pointwise_iso F V))) x)) y ≈
  coordinate_pairing V x y.
Proof. reflexivity. Qed.

#[export] Instance coordinate_pairing_respects (V : FdVectObject F) :
  Proper (equiv ==> equiv ==> equiv) (coordinate_pairing V).
Proof.
  intros x x' e y y' h; apply fin_sum_respects; intro i.
  apply rig_mul_respects; now apply fdv_coord_respects.
Qed.

Lemma coordinate_pairing_plus (V : FdVectObject F) (x y z : Vec V) :
  coordinate_pairing V x (cmon_plus V y z) ≈
  rig_add F (coordinate_pairing V x y) (coordinate_pairing V x z).
Proof. exact (cmon_map_plus (rm_hom (dual_of_coeffs F V (fdv_coord V x))) y z). Qed.

Lemma coordinate_pairing_smul (V : FdVectObject F) (x y : Vec V) (r : carrier (rig_setoid F)) :
  coordinate_pairing V x (rm_smul V r y) ≈ rig_mul F r (coordinate_pairing V x y).
Proof. exact (rm_map_smul (dual_of_coeffs F V (fdv_coord V x)) r y). Qed.

Definition PreservesPairing {V W : FdVectObject F} (f : V ~{FdVect F}~> W) :=
  ∀ x y, coordinate_pairing W (cmon_map (rm_hom f) x) (cmon_map (rm_hom f) y) ≈
         coordinate_pairing V x y.

Definition orthogonal_subcategory : Subcategory (FdVect F).
Proof.
  refine {| sobj := fun _ => True;
            shom := fun _ _ _ _ f => PreservesPairing f |}.
  - intros X Y Z _ _ _ f g hf hg x y.
    etransitivity; [apply hf|apply hg].
  - intros X _ x y; reflexivity.
Defined.

Definition OrthogonalSpaces : Category := Sub (FdVect F) orthogonal_subcategory.
Definition orthogonal_forget : OrthogonalSpaces ⟶ Vct_F F :=
  FdVect_Forget F ◯ Incl (FdVect F) orthogonal_subcategory.
Definition orthogonal_dual : OrthogonalSpaces^op ⟶ Vct_F F :=
  Dual F ◯ orthogonal_forget^op.

Definition orthogonal_riesz_iso (V : OrthogonalSpaces) :
  orthogonal_forget V ≅[Vct_F F] orthogonal_dual V := fd_dual_pointwise_iso F (`1 V).

(** Type 2: the source ignores the negative slot and the target the
    positive one. Evaluating the hexagon at [x,y] gives exactly
    [⟨f x, f y⟩ ≈ ⟨x,y⟩]. *)
Definition orthogonal_riesz_dinatural : @Dinatural OrthogonalSpaces (Vct_F F)
  (orthogonal_forget ◯ Snd) (orthogonal_dual ◯ Fst).
Proof.
  refine (@Build_Dinatural OrthogonalSpaces (Vct_F F)
    (orthogonal_forget ◯ Snd) (orthogonal_dual ◯ Fst)
    (fun V => to (orthogonal_riesz_iso V)) _).
  intros X Y f x y; exact (`2 f x y).
Defined.
End Form.
