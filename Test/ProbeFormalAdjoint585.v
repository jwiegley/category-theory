Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Adjunction.
Require Import Category.Structure.Cone.
Require Import Category.Structure.Limit.
Require Import Category.Structure.Limit.Preservation.
Require Import Category.Structure.Limit.Initial.
Require Import Category.Structure.Initial.
Require Import Category.Instance.Sets.
Require Import Category.Adjunction.Compose.
Require Import Category.Structure.Terminal.
Require Import Category.Theory.Universal.Arrow.Dual.
Require Import Category.Adjunction.GAFT.
Require Import Category.Adjunction.Opposite.
Require Import Category.Adjunction.Formal.

(* The restriction need not be the whole identity diagram. *)
Section Restriction.
Context {J C : Category} (F : J ⟶ C) (N : Cone (Id[C])).
Example restricted_initial (H : IsLimitCone (identity_cone_restrict F N)) :
  IsInitialObj vertex_obj[N] := initial_of_restricted_identity_cone F N H.
End Restriction.

Section Sizes.
Universes h a x.
Constraint h < a, a < x.
Context {A : Category@{a h h}} {X : Category@{x h h}} (G : A ⟶ X).
Definition left_sizes := formal_left_iff G.
Definition right_sizes := formal_right_iff G.
End Sizes.

(* Round trip through both directions of each criterion. For Id on Sets
   the chosen (co)limit apex computes to the original setoid. *)
Definition left_data := fst (formal_left_iff Id[Sets]) (Id[Sets]; Adjunction_Id).
Definition right_data := fst (formal_right_iff Id[Sets]) (Id[Sets]; Adjunction_Id).
Definition left_again := snd (formal_left_iff Id[Sets]) left_data.
Definition right_again := snd (formal_right_iff Id[Sets]) right_data.

Example left_apex (x : Sets) : (`1 left_again) x = x := eq_refl.
Example right_apex (x : Sets) : (`1 right_again) x = x := eq_refl.

Definition bool_const (b : bool) : bool_set ~{Sets}~> bool_set.
Proof. exists (fun _ => b); intros x y _; reflexivity. Defined.

Example left_leg (b : bool) :
  from (@adj _ _ _ _ (`2 left_again) bool_set bool_set) (bool_const b) ≈ bool_const b.
Proof.
  transitivity (cone_leg (snd left_data bool_set) ((ttt,bool_set); bool_const b)).
  - exact (formal_left_transpose Id[Sets] (fst left_data) (snd left_data)
      bool_set bool_set (bool_const b)).
  - intro z; reflexivity.
Qed.

Example right_leg (b : bool) :
  to (@adj _ _ _ _ (`2 right_again) bool_set bool_set) (bool_const b) ≈ bool_const b.
Proof.
  transitivity (cone_leg (snd right_data bool_set) ((bool_set,ttt); bool_const b)).
  - exact (formal_right_transpose Id[Sets] (fst right_data) (snd right_data)
      bool_set bool_set (bool_const b)).
  - pose (U := universal_arrow_of_adjunction (Opposite_Adjunction _ _ (@Adjunction_Id Sets)) bool_set).
    symmetry; exact (unique_property (ump_couniversal_arrows U (bool_const b))).
Qed.

Example distinct_maps : bool_const true ≈ bool_const false → False.
Proof. intro H; discriminate (H true). Qed.
