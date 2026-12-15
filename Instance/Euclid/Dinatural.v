Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Dinatural.
Require Import Category.Construction.Opposite.
Require Import Category.Construction.Product.
Require Import Category.Instance.Sets.
Require Import Category.Instance.CMon.
Require Import Category.Instance.Ab.
Require Import Category.Instance.Mod.
Require Import Category.Instance.FdVect.
Require Import Category.Instance.Euclid.Coordinates.
Require Import Category.Instance.Euclid.

(** * Mac Lane §IX.4, the Euclidean example

    [κ_E x] is the functional [y ↦ ⟨x,y⟩]. For an isometric linear map
    [f : E → D] the law is [f* ∘ κ_D ∘ f ≈ κ_E], not an ordinary
    naturality square. The two projections make the variances explicit. *)
Definition euclid_forget : Euclid ⟶ Vct_F real_field := orthogonal_forget real_field.
Definition euclid_dual : Euclid^op ⟶ Vct_F real_field := orthogonal_dual real_field.

Definition euclid_riesz_iso (E : Euclid) :
  euclid_forget E ≅[Vct_F real_field] euclid_dual E :=
  orthogonal_riesz_iso real_field E.

#[export] Instance euclid_riesz_dinatural : @Dinatural Euclid (Vct_F real_field)
  (euclid_forget ◯ Snd) (euclid_dual ◯ Fst) := orthogonal_riesz_dinatural real_field.

Lemma euclid_riesz_component (E : Euclid) :
  ditransform[euclid_riesz_dinatural] (x:=E) ≈ to (euclid_riesz_iso E).
Proof. reflexivity. Qed.

Lemma euclid_riesz_pairing (E : Euclid) (x y : carrier (cmon_setoid (euclid_forget E))) :
  cmon_map (rm_hom (cmon_map (rm_hom (ditransform[euclid_riesz_dinatural] (x:=E))) x)) y ≈
  euclidean_inner (`1 E) x y.
Proof. exact (coordinate_riesz real_field (`1 E) x y). Qed.

Lemma euclid_riesz_pullback {E D : Euclid} (f : E ~> D) :
  fmap[euclid_dual] (op f) ∘ to (euclid_riesz_iso D) ∘ fmap[euclid_forget] f ≈
  to (euclid_riesz_iso E).
Proof. exact (@dinaturality _ _ _ _ euclid_riesz_dinatural E D f). Qed.
