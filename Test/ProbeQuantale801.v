Require Import Category.Lib.
Require Import Category.Instance.Proset.Limit.
Require Import Category.Instance.Quantale.Bool.
Require Import Category.Structure.Monoidal.Preorder.
Require Import Category.Structure.Monoidal.Preorder.Closed.
Require Import Category.Structure.Quantale.
Require Import Category.Structure.Quantale.Closed.
Require Import Stdlib.Classes.RelationClasses.
Require Import Stdlib.Relations.Relation_Definitions.

(** Check the actual fields of the reconstructed quantale, without
    assuming that the preorder is skeletal or the tensor is meet. *)
Section Readback.
  Context {A : Type} {R : relation A} {P : PreOrder R}
          (D : SymmetricMonoidalPreorder P) (J : HasAllJoins R)
          (H : TensorDistributes D).
  Let Q := distributive_join_complete_is_quantale D J H.

  Example recovered_tensor : @q_monoidal _ _ P Q = D := eq_refl.
  Example recovered_joins : @q_joins _ _ P Q = J := eq_refl.
  Example recovered_residual (v w : A) :
    @cmp_hom _ _ P D (@q_closed _ _ P Q) v w =
    projT1 (J {a : A & R (smp_tensor a v) w} (fun x => projT1 x)) := eq_refl.

  Definition recovered_preservation (v : A) (Ix : Type) (d : Ix → A) (m : A) :
    IsLUB R d m → IsLUB R (fun i => smp_tensor (d i) v) (smp_tensor m v) :=
    quantale_implies_distributive Q v Ix d m.
End Readback.

(** Forward preservation does not assume the existence of arbitrary
    Boolean joins. Only reconstruction takes #799's explicit hypothesis. *)
Definition bool_distributes : TensorDistributes bool_tensor :=
  closed_implies_distributive bool_tensor bool_closed.
Definition bool_reconstructed (wlem : forall P : Prop, (~P) + (~~P)) :=
  distributive_join_complete_is_quantale bool_tensor (bool_joins wlem) bool_distributes.
