Require Import Category.Lib.
Require Import Category.Lib.Setoid.Propositional.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Equivalence.
Require Import Category.Theory.Skeleton.
Require Import Category.Construction.Opposite.
Require Import Category.Construction.Comma.Special.
Require Import Category.Structure.Dagger.
Require Import Category.Structure.Discrete.
Require Import Category.Structure.Thin.
Require Import Category.Instance.Cat.
Require Import Category.Instance.StrictCat.
Require Import Category.Instance.Discrete.
Require Import Category.Instance.Discrete.Reconstruct.
Require Import Category.Instance.Proset.
Require Import Category.Instance.Proset.Order.

Generalizable All Variables.

(** * Dagger preorders are equivalence relations *)

(* Fong and Spivak, Seven Sketches in Compositionality, §1.2.3, p. 21:
   Example 1.72, Exercise 1.73 and Remark 1.74 (#767).

   The identity must be monotone INTO THE OPPOSITE. This reverses each
   arrow of the original preorder. By contrast [iso_equivalence] in
   Theory/Isomorphism.v relates objects with arrows BOTH ways (on a thin
   category, [thin_iso_iff_homs]); that symmetrization is an equivalence
   even when some arrows have no reverse.

   Two distinctions matter for the round trips:

   - [Setoid] permits Type-valued relations. [DiscreteSetoidCat] keeps all
     their witnesses as arrows, identifying parallel arrows by [≈]. For a
     Prop-valued order we also give the literal [Proset] presentation,
     reusing the axiom comparison of Instance/Proset/Order.v (#223).
   - The equality PREORDER identifies parallel equality proofs; [DiscreteCat]
     compares them strictly. We prove the preorder round trips without
     hypotheses on the carrier and give the exact UIP boundary of the
     [DiscreteCat] reading for thin categories below.

   Warning: [Enriched_Two_preorder] in Construction/Enriched/Two.v is a
   pair of implications without round trips. Do not cite it as an
   identification in the sense of Remark 1.74. *)

(** ** Example 1.72: identity on objects, not just self-duality *)

Definition DaggerPreorder (C : Category) :=
  Thin C ∧ (∃ F : C ⟶ C^op, ∀ x : C, F x = x).

(* A map into a thin category needs only the action on objects and arrows.
   This applies both to reversal and to the comparisons below. *)
Local Definition thin_map {C D : Category} (T : Thin D) (f : C → D)
  (m : ∀ x y : C, (x ~> y) → (f x ~> f y)) : C ⟶ D.
Proof.
  refine (@Build_Functor C D f m _ _ _).
  - intros x y g h _; apply T.
  - intro x; apply T.
  - intros x y z g h; apply T.
Defined.

Definition dagger_preorder_symmetric {C : Category} (D : DaggerPreorder C) :
  Symmetric (@hom C).
Proof.
  destruct D as [_ [F e]].
  intros x y f.
  rewrite <- (e x), <- (e y).
  exact (fmap[F] f).
Defined.

Definition symmetric_dagger_preorder {C : Category} (T : Thin C)
  (s : Symmetric (@hom C)) : DaggerPreorder C :=
  (T, (thin_map (Thin_Opposite T) (fun x : C => x) s ; fun _ => eq_refl)).

Definition dagger_iff_symmetric {A : Type} {R : A → A → Prop}
  (P : RelationClasses.PreOrder R) :
  DaggerPreorder (Proset P) ↔ RelationClasses.Symmetric R :=
  (dagger_preorder_symmetric, symmetric_dagger_preorder (proset_thin P)).

(* The involution and anti-composition laws come for free from thinness. *)
Definition dagger_preorder_dagger {C : Category} (D : DaggerPreorder C) :
  DaggerCategory C.
Proof.
  refine {| dagger := dagger_preorder_symmetric D |};
    repeat intro; apply (fst D).
Defined.

(** ** Example 1.72: the unsquashed correspondence *)

Definition dagger_preorder_setoid {C : Category} (D : DaggerPreorder C) :
  Setoid C := {|
  equiv := @hom C;
  setoid_equiv := {|
    Equivalence_Reflexive := @id C;
    Equivalence_Symmetric := dagger_preorder_symmetric D;
    Equivalence_Transitive := fun _ _ _ f g => g ∘ f
  |}
|}.

Definition setoid_dagger_preorder {A : Type} (S : Setoid A) :
  DaggerPreorder (DiscreteSetoidCat S) :=
  symmetric_dagger_preorder (DiscreteSetoidCat_thin S)
    (@Equivalence_Symmetric A _ (@setoid_equiv A S)).

(* Even the three equivalence operations come back. The stdlib
   [Equivalence] record has no primitive projections. *)
Lemma setoid_dagger_roundtrip {A : Type} (S : Setoid A) :
  dagger_preorder_setoid (setoid_dagger_preorder S) = S.
Proof. destruct S as [R [r s t]]; reflexivity. Qed.

Definition dagger_preorder_roundtrip {C : Category} (D : DaggerPreorder C) :
  C ≅[StrictCat] DiscreteSetoidCat (dagger_preorder_setoid D).
Proof.
  pose (S := dagger_preorder_setoid D).
  refine (@Build_Isomorphism StrictCat C (DiscreteSetoidCat S)
    (thin_map (DiscreteSetoidCat_thin S) (fun x : C => x) (fun _ _ f => f))
    (thin_map (fst D) (fun x : DiscreteSetoidCat S => x) (fun _ _ f => f)) _ _).
  - exists (fun _ => eq_refl); intros; exact I.
  - exists (fun _ => eq_refl); intros; apply (fst D).
Defined.

Lemma dagger_preorder_roundtrip_dagger {C : Category} (D : DaggerPreorder C)
  {x y : C} (f : x ~> y) :
  dagger_preorder_symmetric D x y f ≈
    dagger_preorder_symmetric (setoid_dagger_preorder (dagger_preorder_setoid D))
      x y f.
Proof. apply (fst D). Qed.

(** ** Example 1.72 at [Proset] *)

Definition dagger_proset_equivalence {A : Type} {R : A → A → Prop}
  (P : RelationClasses.PreOrder R) (D : DaggerPreorder (Proset P)) :
  RelationClasses.Equivalence R :=
  PreOrder_Symmetric_is_Equivalence R P (fst (dagger_iff_symmetric P) D).

(* [pequiv] names the Prop presentation of [equiv]. For a setoid
   obtained from [Proset P] below this is literally the original R. *)
Definition setoid_PreOrder {A : Type} {S : Setoid A} (E : PropEquiv S) :
  RelationClasses.PreOrder (@pequiv A S E) :=
  Equivalence_is_PreOrder _ (@pequiv_Equivalence_Prop A S E).

Definition setoid_proset_dagger {A : Type} {S : Setoid A} (E : PropEquiv S) :
  DaggerPreorder (Proset (setoid_PreOrder E)) :=
  snd (dagger_iff_symmetric (setoid_PreOrder E))
    (@RelationClasses.Equivalence_Symmetric A _ (@pequiv_Equivalence_Prop A S E)).

(* An arbitrary Prop presentation need only agree pointwise. *)
Definition setoid_proset_equiv {A : Type} {S : Setoid A} (E : PropEquiv S)
  (x y : A) :
  @equiv A (dagger_preorder_setoid (setoid_proset_dagger E)) x y ↔ @equiv A S x y :=
  (@pequiv_to A S E x y, @pequiv_from A S E x y).

(* In all three comparisons with a [Proset], both object maps are
   definitionally the identity; thinness gives the two strict laws. *)
Local Definition thin_proset_comparison {C : Category} (T : Thin C)
  {R : C → C → Prop} (P : RelationClasses.PreOrder R)
  (forward : ∀ x y : C, (x ~> y) → R x y)
  (backward : ∀ x y : C, R x y → (x ~> y)) : C ≅[StrictCat] Proset P.
Proof.
  refine (@Build_Isomorphism StrictCat C (Proset P)
    (thin_map (proset_thin P) (fun x : C => x) forward)
    (thin_map T (fun x : Proset P => x) backward) _ _).
  - exists (fun _ => eq_refl); intros; exact I.
  - exists (fun _ => eq_refl); intros; apply T.
Defined.

Definition setoid_proset_roundtrip {A : Type} {S : Setoid A} (E : PropEquiv S) :
  DiscreteSetoidCat S ≅[StrictCat] Proset (setoid_PreOrder E) :=
  thin_proset_comparison (DiscreteSetoidCat_thin S) (setoid_PreOrder E)
    (@pequiv_from A S E) (@pequiv_to A S E).

Definition dagger_proset_prop_equiv {A : Type} {R : A → A → Prop}
  (P : RelationClasses.PreOrder R) (D : DaggerPreorder (Proset P)) :
  PropEquiv (dagger_preorder_setoid D) :=
  @PropEquiv_of_relation A (dagger_preorder_setoid D) R
    (fun _ _ h => h) (fun _ _ h => h).

Definition dagger_proset_roundtrip {A : Type} {R : A → A → Prop}
  (P : RelationClasses.PreOrder R) (D : DaggerPreorder (Proset P)) :
  Proset P ≅[StrictCat] Proset (setoid_PreOrder (dagger_proset_prop_equiv P D)) :=
  thin_proset_comparison (proset_thin P) (setoid_PreOrder (dagger_proset_prop_equiv P D))
    (fun _ _ f => f) (fun _ _ f => f).

(** ** Exercise 1.73 *)

(* The reverse arrow supplies the missing half of antisymmetry. *)
Theorem skeletal_dagger_is_discrete {C : Category}
  (S : Skeletal C) (D : DaggerPreorder C) : Discrete C.
Proof.
  intros x y f.
  exists (S x y (thin_iso (fst D) f (dagger_preorder_symmetric D x y f))).
  apply (fst D).
Qed.

(** ** Remark 1.74: equality as a preorder *)

Definition set_discrete_preorder_roundtrip (A : Type) :
  obj[Proset (discrete_PreOrder A)] = A := eq_refl.

Lemma discrete_PreOrder_discrete (A : Type) :
  Discrete (Proset (discrete_PreOrder A)).
Proof. intros x y f; exists f; exact I. Qed.

Definition discrete_preorder_set_roundtrip {C : Category} (T : Thin C)
  (D : Discrete C) : C ≅[StrictCat] Proset (discrete_PreOrder C) :=
  thin_proset_comparison T (discrete_PreOrder C)
    (fun x y f => `1 (D x y f)) (@fmap _ _ (Discrete_Compare C)).

Definition skeletal_dagger_set {C : Category} (S : Skeletal C)
  (D : DaggerPreorder C) : C ≅[StrictCat] Proset (discrete_PreOrder C) :=
  discrete_preorder_set_roundtrip (fst D) (skeletal_dagger_is_discrete S D).

(** ** Remark 1.74 with the strict equality-proof homs of [DiscreteCat] *)

Definition set_DiscreteCat_roundtrip (A : Type) : obj[DiscreteCat A] = A := eq_refl.

(* The donor does not require thinness. Rigidity means that distinct
   equality proofs induce distinguishable transported identities. *)
Definition DiscreteCat_set_roundtrip {C : Category} (D : Discrete C)
  (R : DiscreteRigid C) : DiscreteCat C ≅[Cat] C :=
  iso_sym (Discrete_iso_Cat D R).

(* The remark's forward pointer: the two laws of any such Cat isomorphism
   are precisely the two natural isomorphisms of an equivalence. *)
Definition DiscreteCat_set_equivalence {C : Category} (D : Discrete C)
  (R : DiscreteRigid C) : EquivalenceOfCategories (Discrete_Compare C) :=
  Cat_Iso_to_Equivalence (DiscreteCat_set_roundtrip D R).

(* Even allowing an arbitrary Cat isomorphism, not necessarily one over
   the identity on objects, cannot evade UIP for a thin target. Its
   forward functor reflects ≈, which in [DiscreteCat] is strict. *)
Theorem discrete_preorder_DiscreteCat_iff_UIP {C : Category}
  (T : Thin C) (D : Discrete C) :
  (DiscreteCat C ≅[Cat] C) ↔ (∀ (x y : C) (p q : x = y), p = q).
Proof.
  split.
  - intros i x y p q.
    exact (@fmap_inj _ _ _ (Cat_Iso_to_Faithful i) x y p q (T _ _ _ _)).
  - intro uip; exact (DiscreteCat_set_roundtrip D (DiscreteRigid_UIP C uip)).
Qed.

(* Specialize to the donor's [Blurry A]: equality as the relation,
   all parallel proofs equivalent, as in the equality preorder. *)
Theorem DiscreteCat_set_roundtrip_forces_UIP
  (K : ∀ C : Category, Discrete C → DiscreteCat C ≅[Cat] C) :
  ∀ (A : Type) (x y : A) (p q : x = y), p = q.
Proof.
  intro A.
  exact (fst (@discrete_preorder_DiscreteCat_iff_UIP (Blurry A)
    (fun _ _ _ _ => I) (Blurry_Discrete A)) (K _ (Blurry_Discrete A))).
Qed.
