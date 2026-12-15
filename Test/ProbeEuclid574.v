Require Import Stdlib.Reals.Rdefinitions.
Require Import Stdlib.Reals.Raxioms.
Require Import Stdlib.Reals.RIneq.
Require Import Stdlib.micromega.Lra.
Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Dinatural.
Require Import Category.Construction.Product.
Require Import Category.Construction.Opposite.
Require Import Category.Instance.Sets.
Require Import Category.Instance.CMon.
Require Import Category.Instance.Ab.
Require Import Category.Instance.Mod.
Require Import Category.Instance.FdVect.
Require Import Category.Instance.Euclid.Coordinates.
Require Import Category.Instance.Euclid.
Require Import Category.Instance.Euclid.Dinatural.

(** The isometric inclusion [t ↦ (0,t)] is not onto. In particular
    [euclid_dual] must pull back along a noninvertible map. *)
Definition real_line : Euclid := (StdVect real_field 1; I).
Definition real_plane : Euclid := (StdVect real_field 2; I).

Local Open Scope R_scope.
Definition second_axis : real_line ~{Euclid}~> real_plane.
Proof.
  refine (mat_hom real_field (n:=1) (m:=2) (fin2 (fun _ => 0) (fun _ => 1)); _).
  intros x y; unfold coordinate_pairing; simpl; unfold mat_apply; simpl; nra.
Defined.

Example misses_first_axis (v : Fin.t 1 → R) :
  (cmon_map (rm_hom (fmap[euclid_forget] second_axis)) v ≈ fin2 1 0) → False.
Proof.
  intro e; specialize (e Fin.F1); simpl in e; unfold mat_apply in e; simpl in e; lra.
Qed.

Example plane_pairing (a b c d : R) :
  cmon_map (rm_hom (cmon_map (rm_hom
    (ditransform[euclid_riesz_dinatural] (x:=real_plane))) (fin2 a b))) (fin2 c d)
  ≈ a * c + b * d.
Proof. simpl; lra. Qed.

Example pull_back_plane (a b t : R) :
  cmon_map (rm_hom (cmon_map (rm_hom (fmap[euclid_dual] (op second_axis)))
    (cmon_map (rm_hom (to (euclid_riesz_iso real_plane))) (fin2 a b)))) (fun _ => t)
  ≈ b * t.
Proof. simpl; unfold mat_apply; simpl; nra. Qed.

(** A linear map need not preserve the form. In particular the zero
    endomorphism of the real line does not belong to the subcategory. *)
Example zero_not_isometry :
  PreservesPairing real_field (mat_hom real_field (n:=1) (m:=1) (fun _ _ => 0)) → False.
Proof.
  intro h; specialize (h (fun _ => 1) (fun _ => 1)).
  unfold coordinate_pairing in h; simpl in h; unfold mat_apply in h; simpl in h; lra.
Qed.

Example axis_hexagon :
  fmap[euclid_dual] (op second_axis) ∘ to (euclid_riesz_iso real_plane) ∘
  fmap[euclid_forget] second_axis ≈ to (euclid_riesz_iso real_line).
Proof. exact (euclid_riesz_pullback second_axis). Qed.

Example euclid_instance : @Dinatural Euclid (Vct_F real_field)
  (euclid_forget ◯ Snd) (euclid_dual ◯ Fst).
Proof. typeclasses eauto. Qed.
