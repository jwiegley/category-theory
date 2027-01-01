Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Structure.Dagger.

Generalizable All Variables.

(** * Unitary morphisms in a dagger category

    nLab:  https://ncatlab.org/nlab/show/unitary+morphism
    nLab:  https://ncatlab.org/nlab/show/dagger+category
    Paper: Abramsky, Coecke, "A categorical semantics of quantum
           protocols", LiCS 2004, arXiv:quant-ph/0402130, Definition 7.4
    Paper: Selinger, "Dagger compact closed categories and completely
           positive maps", ENTCS 170 (2007), Definition 2.3
    Paper: Heunen, Karvonen, "Limits in dagger categories", Theory and
           Applications of Categories 34 (2019), No. 18, Definition 2.3

    A morphism f : x ~> y is UNITARY when its dagger is a two-sided
    inverse: f† ∘ f ≈ id and f ∘ f† ≈ id.  Unitaries, rather than bare
    isomorphisms, are the notion of sameness that respects a dagger: in
    Hilbert spaces they are the inner-product-preserving isomorphisms,
    while an arbitrary invertible linear map need not be one.

    Because ≈ is Type-valued, [Unitary f] is data and not a proposition.
    [UnitaryHom] bundles a morphism with that data, and its setoid
    compares the underlying morphisms alone.

    Being unitary is a property of an isomorphism relative to the dagger:
    [unitary_iff_iso_dagger] says that f is unitary exactly when it is
    invertible with inverse ≈ f†.  In Rel the condition is automatic; see
    Instance/Rel/Unitary.v. *)

Section Unitary.

Context {C : Category}.
Context `{D : @DaggerCategory C}.

Class Unitary {x y : C} (f : x ~> y) := {
  unitary_left  : f† ∘ f ≈ id[x];
  unitary_right : f ∘ f† ≈ id[y]
}.

#[export] Instance Unitary_respects {x y : C} :
  Proper (equiv ==> iffT) (@Unitary x y).
Proof.
  assert (H : ∀ f g : x ~> y, f ≈ g → Unitary f → Unitary g).
  { intros f g E [L R]; constructor.
    - rewrite <- E; exact L.
    - rewrite <- E; exact R. }
  intros f g E; split; apply H; [ exact E | symmetry; exact E ].
Qed.

(** ** Unitaries and isomorphisms *)

Definition unitary_is_iso {x y : C} (f : x ~> y) (U : Unitary f) :
  IsIsomorphism f := {|
  two_sided_inverse := f†;
  is_right_inverse  := unitary_right;
  is_left_inverse   := unitary_left
|}.

Definition unitary_iso {x y : C} (f : x ~> y) (U : Unitary f) : x ≅ y := {|
  to   := f;
  from := f†;
  iso_to_from := unitary_right;
  iso_from_to := unitary_left
|}.

Lemma iso_dagger_unitary {x y : C} (i : x ≅ y) :
  from i ≈ (to i)† → Unitary (to i).
Proof.
  intro E; constructor; rewrite <- E.
  - apply iso_from_to.
  - apply iso_to_from.
Qed.

Lemma unitary_from {x y : C} (i : x ≅ y) :
  Unitary (to i) → from i ≈ (to i)†.
Proof.
  intro U.
  exact (comp_inverse_unique (to i) (from i) ((to i)†)
           (iso_to_from i) unitary_left).
Qed.

Theorem unitary_iff_iso_dagger {x y : C} (f : x ~> y) :
  Unitary f ↔ { I : IsIsomorphism f & @two_sided_inverse _ _ _ f I ≈ f† }.
Proof.
  split.
  - intro U; exists (unitary_is_iso f U); reflexivity.
  - intros [I E].
    exact (iso_dagger_unitary (IsIsoToIso f I) E).
Qed.

(** ** Closure under identity, composition and dagger *)

#[export] Instance unitary_id {x : C} : Unitary (id[x]).
Proof.
  constructor; rewrite dagger_id; apply id_left.
Qed.

#[export] Instance unitary_comp {x y z : C} (g : y ~> z) (f : x ~> y)
  (Ug : Unitary g) (Uf : Unitary f) : Unitary (g ∘ f).
Proof.
  constructor; rewrite dagger_compose.
  - rewrite <- comp_assoc, (comp_assoc (g†)), unitary_left, id_left.
    apply unitary_left.
  - rewrite <- comp_assoc, (comp_assoc f), unitary_right, id_left.
    apply unitary_right.
Qed.

Lemma unitary_dagger {x y : C} (f : x ~> y) : Unitary f → Unitary (f†).
Proof.
  intro U; constructor; rewrite dagger_involution.
  - apply unitary_right.
  - apply unitary_left.
Qed.

Lemma unitary_of_dagger {x y : C} (f : x ~> y) : Unitary (f†) → Unitary f.
Proof.
  intro U; apply unitary_dagger in U.
  rewrite dagger_involution in U; exact U.
Qed.

(** ** Moving a unitary across an equation

    UniMath's [unitary_inv_to_left], [unitary_inv_on_left],
    [unitary_inv_on_right] and [unitary_inv_to_right], under the same
    names.  UniMath composes in diagrammatic order, so its "left" factor
    is the right-hand operand of ∘ here. *)

Lemma unitary_inv_to_left {a b c : C}
  (f : a ~> b) (g : b ~> c) (h : a ~> c) :
  Unitary f → h ∘ f† ≈ g → h ≈ g ∘ f.
Proof.
  intros U E.
  rewrite <- E, <- comp_assoc, unitary_left, id_right; reflexivity.
Qed.

Lemma unitary_inv_on_left {a b c : C}
  (f : a ~> b) (g : b ~> c) (h : a ~> c) :
  Unitary g → h ≈ g ∘ f → f ≈ g† ∘ h.
Proof.
  intros U E.
  rewrite E, comp_assoc, unitary_left, id_left; reflexivity.
Qed.

Lemma unitary_inv_on_right {a b c : C}
  (f : a ~> b) (g : b ~> c) (h : a ~> c) :
  Unitary f → h ≈ g ∘ f → h ∘ f† ≈ g.
Proof.
  intros U E.
  rewrite E, <- comp_assoc, unitary_right, id_right; reflexivity.
Qed.

Lemma unitary_inv_to_right {a b c : C}
  (f : a ~> b) (g : b ~> c) (h : a ~> c) :
  Unitary g → f ≈ g† ∘ h → g ∘ f ≈ h.
Proof.
  intros U E.
  rewrite E, comp_assoc, unitary_right, id_left; reflexivity.
Qed.

(** ** Bundled unitaries *)

Record UnitaryHom (x y : C) := {
  unitary_hom : x ~> y;
  unitary_hom_unitary : Unitary unitary_hom
}.

Arguments unitary_hom {x y} _.
Arguments unitary_hom_unitary {x y} _.

#[export] Program Instance UnitaryHom_Setoid {x y : C} :
  Setoid (UnitaryHom x y) := {
  equiv := fun u v => unitary_hom u ≈ unitary_hom v
}.

#[export] Instance unitary_hom_respects {x y : C} :
  Proper (equiv ==> equiv) (@unitary_hom x y).
Proof. intros u v E; exact E. Qed.

Definition unitary_hom_iso {x y : C} (u : UnitaryHom x y) : x ≅ y :=
  unitary_iso (unitary_hom u) (unitary_hom_unitary u).

#[export] Instance unitary_hom_iso_respects {x y : C} :
  Proper (equiv ==> equiv) (@unitary_hom_iso x y).
Proof.
  intros u v E; split; simpl.
  - exact E.
  - apply dagger_respects; exact E.
Qed.

Definition unitary_hom_id {x : C} : UnitaryHom x x :=
  {| unitary_hom := id; unitary_hom_unitary := unitary_id |}.

Definition unitary_hom_comp {x y z : C}
  (g : UnitaryHom y z) (f : UnitaryHom x y) : UnitaryHom x z := {|
  unitary_hom := unitary_hom g ∘ unitary_hom f;
  unitary_hom_unitary :=
    unitary_comp _ _ (unitary_hom_unitary g) (unitary_hom_unitary f)
|}.

#[export] Instance unitary_hom_comp_respects {x y z : C} :
  Proper (equiv ==> equiv ==> equiv) (@unitary_hom_comp x y z).
Proof.
  intros g g' Eg f f' Ef; exact (compose_respects _ _ Eg _ _ Ef).
Qed.

Definition unitary_hom_dagger {x y : C} (u : UnitaryHom x y) :
  UnitaryHom y x := {|
  unitary_hom := (unitary_hom u)†;
  unitary_hom_unitary := unitary_dagger _ (unitary_hom_unitary u)
|}.

#[export] Instance unitary_hom_dagger_respects {x y : C} :
  Proper (equiv ==> equiv) (@unitary_hom_dagger x y).
Proof.
  intros u v E; exact (dagger_respects _ _ E).
Qed.

Lemma unitary_hom_dagger_involutive {x y : C} (u : UnitaryHom x y) :
  unitary_hom_dagger (unitary_hom_dagger u) ≈ u.
Proof. exact (dagger_involution (unitary_hom u)). Qed.

End Unitary.

Arguments UnitaryHom {C D} x y.
Arguments unitary_hom {C D x y} _.
Arguments unitary_hom_unitary {C D x y} _.
