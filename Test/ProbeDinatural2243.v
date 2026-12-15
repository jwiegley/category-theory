Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Dinatural.
Require Import Category.Theory.Dinatural.Natural.
Require Import Category.Theory.Dinatural.Examples.
Require Import Category.Construction.Opposite.
Require Import Category.Construction.Product.
Require Import Category.Construction.Deloop.
Require Import Category.Construction.Profunctor.Compose.
Require Import Category.Construction.Profunctor.Laws.
Require Import Category.Instance.Sets.Coend.
Require Import Category.Functor.Hom.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Fun.

(** The comparison itself does not require the common hom level of
    [nat_id] and [nat_compose]. *)
Section LargerTarget.
Universes o h d k.
Constraint h < k.
Context {C : Category@{o h h}} {D : Category@{d k k}} {F G : C^op ∏ C ⟶ D}.

Example diagonal_component (τ : F ⟹ G) (x : C) :
  ditransform[Transform_Dinatural τ] (x:=x) ≈ τ (x, x).
Proof. reflexivity. Qed.

Example diagonal_proper : Proper (equiv ==> equiv) (@Transform_Dinatural C D F G).
Proof. typeclasses eauto. Qed.
End LargerTarget.

Section Hom.
Context {C : Category} (x : C) (f : x ~> x).

Example hom_diagonal_identity : ditransform[Hom_dinat_id (C:=C)] (x:=x) f ≈ f.
Proof. exact (dinat_id_component (F:=Hom C) x f). Qed.

Local Abbreviation u := (prof_unit_left_iso (Hom C)).

Example hom_diagonal_roundtrip :
  ditransform[Transform_Dinatural (to u ∙ from u)] (x:=x) f ≈ f.
Proof.
  transitivity (ditransform[Hom_dinat_id (C:=C)] (x:=x) f).
  - exact (Transform_Dinatural_respects _ _ (iso_to_from u) x f).
  - apply hom_diagonal_identity.
Qed.

Example hom_diagonal_composite :
  ditransform[Transform_Dinatural (to u ∙ from u)] (x:=x) f ≈
  ditransform[prof_unit_left_dinatural (Hom C)] (x:=x) (transform[from u] (x, x) f).
Proof. exact (Transform_Dinatural_compose (to u) (from u) x f). Qed.
End Hom.

(** The unitor on the hom-profunctor of the one-object XOR category
    composes the two input arrows, rather than returning either one. *)
Local Abbreviation Xor := (Deloop Bool_Xor).
Example xor_diagonal (a b : bool) :
  ditransform[prof_unit_left_dinatural (Hom Xor)] (x:=ttt)
    (ci (prof_integrand prof_id (Hom Xor) ttt ttt) ttt (a, b)) ≈ xorb b a.
Proof. destruct a, b; reflexivity. Qed.
