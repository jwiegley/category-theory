Require Import Category.Lib.
Require Import Category.Lib.TList.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Construction.Free.Quiver.
Require Import Category.Construction.Free.Quiver.Initial.
Require Import Category.Construction.Deloop.
Require Import Category.Structure.Groupoid.
Require Import Category.Instance.StrictCat.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Coq.Monoid.Free.
Require Import Category.Construction.Free.Quiver.Loop.
Require Category.Instance.WalkingIso.

(** #802: exercise the public statements from outside the implementation. *)
Section Levels.
Universes o h p.
Constraint o < h. Constraint h < p.
Context (G : Quiver@{o h p}) (x y : G).

Example free_iso_strict_levels (i : x ≅[FreeOnQuiver G] y) :
  { e : x = y & i ≈ match e in _ = z return x ≅[FreeOnQuiver G] z with
                    | eq_refl => iso_id
                    end } := free_iso_is_id i.
End Levels.

(* The quiver has paths in both directions. They become inverses only
   after the equations of the presentation are imposed. *)
Example no_free_walking_iso :
  WalkingIso.WI_A ≅[FreeOnQuiver WalkingIso.WIsoQuiver] WalkingIso.WI_B → False.
Proof. intro i. destruct (free_iso_is_id i) as [e _]. discriminate e. Qed.

Example presented_walking_iso :
  WalkingIso.WI_A ≅[WalkingIso.WalkingIso] WalkingIso.WI_B := WalkingIso.walking_iso.

Example loop_hom_forward (p : tt ~{FreeOnQuiver B138_loop}~> tt) :
  to loop_hom_nat_iso p = tlist_length p := eq_refl.
Example loop_hom_inverse (n : nat) :
  from loop_hom_nat_iso n ≈[FreeOnQuiver B138_loop] loop_power n.
Proof. reflexivity. Qed.

Example loop_cat_iso : FreeOnQuiver B138_loop ≅[StrictCat] Deloop Nat_Plus :=
  loop_free.
Example loop_monoid_iso :
  MonIso (hom_monoid (FreeOnQuiver B138_loop) tt) Nat_Plus := loop_monoid_nat_iso.
Example loop_word_iso : MonIso (hom_monoid (FreeOnQuiver B138_loop) tt)
  (coq_mon_object (FreeMon Datatypes.unit)) := loop_monoid_is_free_on_one_generator.

Example loop_zero : moniso_to loop_monoid_nat_iso (@id (FreeOnQuiver B138_loop) tt)
  = 0%nat := eq_refl.
Example loop_two_then_three :
  moniso_to loop_monoid_nat_iso (loop_power 3 ∘ loop_power 2) = 5%nat := eq_refl.
Example loop_letter :
  moniso_from loop_monoid_is_free_on_one_generator (insert Datatypes.unit tt)
    ≈[FreeOnQuiver B138_loop] tlist_singleton (B:=@edges B138_loop) tt.
Proof. reflexivity. Qed.

Example loop_only_identity (i : tt ≅[FreeOnQuiver B138_loop] tt) :
  i ≈ iso_id := loop_iso_is_id i.
Example loop_not_a_group : IsGroupoid (FreeOnQuiver B138_loop) → False :=
  loop_not_groupoid.
Example additive_nat_not_a_group : IsGroupoid (Deloop Nat_Plus) → False :=
  deloop_nat_not_groupoid.
