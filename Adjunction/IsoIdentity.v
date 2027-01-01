Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Theory.Adjunction.
Require Import Category.Construction.Opposite.
Require Import Category.Functor.Opposite.
Require Import Category.Adjunction.Opposite.
Require Import Category.Adjunction.FullFaithful.
Require Import Category.Construction.Reflective.FixedPoints.
Require Import Category.Construction.Subcategory.
Require Import Category.Theory.Equivalence.Adjoint.
Require Import Category.Adjunction.Compose.
Require Import Category.Construction.Deloop.
Require Import Category.Lib.Setoid.Propositional.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Propositional.Full.
Require Import Category.Instance.Fun.

Generalizable All Variables.

(** * Unit and counit invertible from an arbitrary isomorphism *)

(* nLab: https://ncatlab.org/nlab/show/adjoint+functor
   nLab: https://ncatlab.org/nlab/show/reflective+subcategory
   Mathlib: CategoryTheory/Monad/Adjunction.lean, [unitAsIsoOfIso] and
   [counitAsIsoOfIso]

   Let F ⊣ U.  If there is any natural isomorphism i : U ◯ F ≅ Id, related to
   the unit or not, then the unit is invertible; dually for the counit and
   F ◯ U ≅ Id.  The nLab page on reflective subcategories attributes this to
   Johnstone, "Sketches of an Elephant", Lemma A1.1.1.

   The monad structure of U ◯ F carried along i gives an endomorphism e of the
   identity functor and maps m x with m x ∘ e x ≈ id.  Naturality of e at m x
   makes the two commute, so e x is invertible, and the unit is e x followed
   by the inverse of i x.  The commutation is the one of Theory/Centre.v
   ([centre_commutes_at]), which asks both sides to be natural; only the
   naturality of e is used, so m is taken here as a bare family.

   The inverse of the unit at x is i x ∘ U (ε (F x)) ∘ i⁻¹ (U (F x))
   ([unit_iso_inverse]).

   The counit case is the unit case at [Opposite_Adjunction F U A], whose unit
   is the counit of A by conversion.  The isomorphism F ◯ U ≅ Id is carried to
   the opposite functor category componentwise ([iso_id_op]): [Id[C]^op] and
   [Id[C^op]] have the same data but are not convertible, so
   [Opposite_Transform] does not typecheck there. *)

(** ** Endomorphisms of the identity functor *)

Lemma id_endo_commutes {D : Category} (e : Id[D] ⟹ Id[D]) {x : D}
  (m : x ~> x) : transform[e] x ∘ m ≈ m ∘ transform[e] x.
Proof. symmetry; exact (naturality[e] x x m). Qed.

Definition id_endo_iso {D : Category} (e : Id[D] ⟹ Id[D]) {x : D}
  (m : x ~> x) (H : m ∘ transform[e] x ≈ id) :
  IsIsomorphism (transform[e] x).
Proof.
  refine {| two_sided_inverse := m |}.
  - now rewrite id_endo_commutes.
  - exact H.
Defined.

(* An endomorphism conjugate to the identity is the identity. *)
Lemma conjugate_id_cancel {D : Category} {a b : D} (p : a ~> b) (q : b ~> a)
  (h : a ~> a) (Hqp : q ∘ p ≈ id) (Hh : p ∘ (h ∘ q) ≈ id) : h ≈ id.
Proof.
  rewrite <- (id_left h), <- Hqp, <- (id_right (_ ∘ h)), <- Hqp.
  transitivity (q ∘ (p ∘ (h ∘ q)) ∘ p).
  - now rewrite !comp_assoc.
  - now rewrite Hh, id_right.
Qed.

Lemma transport_retraction {D : Category} {x a b : D}
  (p : a ~> x) (k : b ~> a) (r : a ~> b) (e q : x ~> a) (g : a ~> b)
  (N : r ∘ e ≈ g ∘ q) (T : k ∘ g ≈ id) (I : p ∘ q ≈ id) :
  p ∘ k ∘ r ∘ e ≈ id.
Proof.
  rewrite <- comp_assoc, N, <- comp_assoc, (comp_assoc k g q), T, id_left.
  exact I.
Qed.

Lemma cancel_middle {D : Category} {x a b : D}
  (k : a ~> x) (q : b ~> a) (p : a ~> b) (e : x ~> a)
  (Hqp : q ∘ p ≈ id) (H : k ∘ e ≈ id) : (k ∘ q) ∘ (p ∘ e) ≈ id.
Proof. now rewrite <- comp_assoc, (comp_assoc q p e), Hqp, id_left. Qed.

(** ** The unit *)

Section Unit.

Context {C D : Category} {F : D ⟶ C} {U : C ⟶ D}.
Context (A : F ⊣ U).

Notation "'η' x" := (@unit C D F U A x) (at level 9, only parsing).
Notation "'ε' x" := (@counit C D F U A x) (at level 9, only parsing).

Definition unit_transform : Id[D] ⟹ U ◯ F.
Proof using A.
  refine (Build_Transform' (F:=Id[D]) (G:=U ◯ F) (fun x => η x) _).
  intros x y f; exact (adj_unit_naturality A f).
Defined.

Context (i : U ◯ F ≅[Fun] Id[D]).

Lemma iso_id_to_from (x : D) :
  transform[to i] x ∘ transform[from i] x ≈ id[x].
Proof. exact (iso_to_from i x). Qed.

Lemma iso_id_from_to (x : D) :
  transform[from i] x ∘ transform[to i] x ≈ id[U (F x)].
Proof. rewrite (iso_from_to i x); simpl; cat. Qed.

(* The unit of the monad on the identity functor. *)
Definition transported_unit : Id[D] ⟹ Id[D] :=
  nat_compose (to i) unit_transform.

Definition unit_iso_inverse (x : D) : U (F x) ~> x :=
  transform[to i] x ∘ fmap[U] (ε (F x)) ∘ transform[from i] (U (F x)).

Lemma unit_iso_inverse_unit (x : D) : unit_iso_inverse x ∘ η x ≈ id.
Proof.
  assert (N : transform[from i] (U (F x)) ∘ η x
                ≈ fmap[U] (fmap[F] (η x)) ∘ transform[from i] x)
    by (symmetry; exact (naturality[from i] x (U (F x)) (η x))).
  assert (T : fmap[U] (ε (F x)) ∘ fmap[U] (fmap[F] (η x)) ≈ id).
  { rewrite <- fmap_comp, (@counit_fmap_unit C D F U A x).
    apply fmap_id. }
  exact (transport_retraction _ _ _ _ _ _ N T (iso_id_to_from x)).
Qed.

(* The multiplication of that monad is
   [unit_iso_inverse x ∘ transform[from i] x]. *)
Definition transported_unit_iso (x : D) :
  IsIsomorphism (transform[transported_unit] x).
Proof using A i.
  apply (id_endo_iso transported_unit
           (unit_iso_inverse x ∘ transform[from i] x)).
  exact (cancel_middle _ _ _ _ (iso_id_from_to x) (unit_iso_inverse_unit x)).
Defined.

Definition unit_iso_of_iso (x : D) : IsIsomorphism (η x).
Proof using A i.
  refine {| two_sided_inverse := unit_iso_inverse x |}.
  - apply (conjugate_id_cancel (transform[to i] x) (transform[from i] x)).
    + apply iso_id_from_to.
    + refine (Equivalence_Transitive _ _ _ _
                (@is_right_inverse _ _ _ _ (transported_unit_iso x))).
      simpl; now rewrite !comp_assoc.
  - apply unit_iso_inverse_unit.
Defined.

Lemma unit_iso_inverse_natural {x y : D} (f : x ~> y) :
  f ∘ unit_iso_inverse x ≈ unit_iso_inverse y ∘ fmap[U] (fmap[F] f).
Proof using A i.
  rewrite <- (id_right (unit_iso_inverse y ∘ _)).
  rewrite <- (@is_right_inverse _ _ _ _ (unit_iso_of_iso x)); simpl.
  rewrite comp_assoc, <- (comp_assoc _ _ (η x)).
  rewrite (adj_unit_naturality A f), comp_assoc.
  now rewrite unit_iso_inverse_unit, id_left.
Qed.

(* Mathlib's [unitAsIsoOfIso]. *)
Definition unit_as_iso_of_iso : Id[D] ≅[Fun] U ◯ F.
Proof using A i.
  unshelve refine (@Build_Isomorphism Fun Id[D] (U ◯ F)
                     unit_transform _ _ _).
  - exact (Build_Transform' (F:=U ◯ F) (G:=Id[D]) unit_iso_inverse
             (fun x y f => unit_iso_inverse_natural f)).
  - intro x; simpl.
    rewrite (@is_right_inverse _ _ _ _ (unit_iso_of_iso x)); cat.
  - intro x; simpl.
    rewrite unit_iso_inverse_unit; cat.
Defined.

Example unit_as_iso_of_iso_to (x : D) :
  transform[to unit_as_iso_of_iso] x = η x := eq_refl.
Example unit_as_iso_of_iso_from (x : D) :
  transform[from unit_as_iso_of_iso] x = unit_iso_inverse x := eq_refl.

(* Mathlib's [fullyFaithfulLOfCompIsoId]. *)
Corollary left_adjoint_fully_faithful_of_iso :
  (Functor.Full F * Functor.Faithful F)%type.
Proof using A i.
  exact (snd (@left_adjoint_fully_faithful_iff_unit_iso C D F U A)
           unit_iso_of_iso).
Defined.

(* Every object is a fixed point of the unit, and every F x one of the
   counit. *)
Definition UnitFixed_of_iso (x : D) : sobj D (UnitFixed A) x :=
  unit_iso_of_iso x.

Definition CounitFixed_of_unit_iso (x : D) : sobj C (CounitFixed A) (F x) :=
  counit_iso_of_unit_iso A x (unit_iso_of_iso x).

End Unit.

#[export] Instance transported_unit_Proper {C D : Category}
  {F : D ⟶ C} {U : C ⟶ D} (A : F ⊣ U) :
  Proper (equiv ==> equiv) (@transported_unit C D F U A).
Proof.
  intros i j [Hto _] x; simpl.
  apply compose_respects; [ exact (Hto x) | reflexivity ].
Qed.

#[export] Instance unit_iso_inverse_Proper {C D : Category}
  {F : D ⟶ C} {U : C ⟶ D} (A : F ⊣ U) (x : D) :
  Proper (equiv ==> equiv)
    (fun i : U ◯ F ≅[Fun] Id[D] => unit_iso_inverse A i x).
Proof.
  intros i j [Hto Hfrom]; unfold unit_iso_inverse.
  apply compose_respects; [ apply compose_respects | ].
  - exact (Hto x).
  - reflexivity.
  - exact (Hfrom (U (F x))).
Qed.

#[export] Instance unit_as_iso_of_iso_Proper {C D : Category}
  {F : D ⟶ C} {U : C ⟶ D} (A : F ⊣ U) :
  Proper (equiv ==> equiv) (@unit_as_iso_of_iso C D F U A).
Proof.
  intros i j H; split; intro x.
  - reflexivity.
  - exact (unit_iso_inverse_Proper A x i j H).
Qed.

(** ** The counit *)

(* An isomorphism of functors read in the opposite functor category. *)
Definition iso_id_op {C D : Category} {F : D ⟶ C} {U : C ⟶ D}
  (j : F ◯ U ≅[Fun] Id[C]) :
  Opposite_Functor F ◯ Opposite_Functor U ≅[Fun] Id[C^op].
Proof.
  unshelve refine (@Build_Isomorphism Fun
    (Opposite_Functor F ◯ Opposite_Functor U) Id[C^op]
    (@Build_Transform (C^op) (C^op)
       (Opposite_Functor F ◯ Opposite_Functor U) Id[C^op]
       (fun x => transform[from j] x)
       (fun x y f => @naturality_sym _ _ _ _ (from j) y x f)
       (fun x y f => naturality[from j] y x f))
    (@Build_Transform (C^op) (C^op) Id[C^op]
       (Opposite_Functor F ◯ Opposite_Functor U)
       (fun x => transform[to j] x)
       (fun x y f => @naturality_sym _ _ _ _ (to j) y x f)
       (fun x y f => naturality[to j] y x f)) _ _).
  - intro x; exact (iso_to_from j x).
  - intro x; exact (iso_from_to j x).
Defined.

#[export] Instance iso_id_op_Proper {C D : Category}
  {F : D ⟶ C} {U : C ⟶ D} :
  Proper (equiv ==> equiv) (@iso_id_op C D F U).
Proof.
  intros i j [Hto Hfrom]; split; intro x.
  - exact (Hfrom x).
  - exact (Hto x).
Qed.

Section Counit.

Context {C D : Category} {F : D ⟶ C} {U : C ⟶ D}.
Context (A : F ⊣ U).
Context (j : F ◯ U ≅[Fun] Id[C]).

Notation "'η' x" := (@unit C D F U A x) (at level 9, only parsing).
Notation "'ε' x" := (@counit C D F U A x) (at level 9, only parsing).

Definition counit_transform : F ◯ U ⟹ Id[C].
Proof using A.
  refine (Build_Transform' (F:=F ◯ U) (G:=Id[C]) (fun c => ε c) _).
  intros x y f; symmetry; exact (adj_counit_naturality A f).
Defined.

Definition counit_iso_inverse (c : C) : c ~> F (U c) :=
  transform[to j] (F (U c)) ∘ (fmap[F] (η (U c)) ∘ transform[from j] c).

(* The inverse is the one of the unit case, read in the opposite category. *)
Definition counit_iso_of_iso (c : C) : IsIsomorphism (ε c).
Proof using A j.
  pose (H := @unit_iso_of_iso (D^op) (C^op)
               (Opposite_Functor U) (Opposite_Functor F)
               (Opposite_Adjunction F U A) (iso_id_op j) c).
  unshelve refine (@Build_IsIsomorphism C (F (U c)) c (ε c)
                     (counit_iso_inverse c) _ _).
  - exact (@is_left_inverse _ _ _ _ H).
  - exact (@is_right_inverse _ _ _ _ H).
Defined.

Example counit_iso_of_iso_inverse (c : C) :
  @two_sided_inverse _ _ _ _ (counit_iso_of_iso c) = counit_iso_inverse c
  := eq_refl.

(* Mathlib's [counitAsIsoOfIso]. *)
Definition counit_as_iso_of_iso : F ◯ U ≅[Fun] Id[C].
Proof using A j.
  unshelve refine (@Build_Isomorphism Fun (F ◯ U) Id[C]
                     counit_transform _ _ _).
  - pose (N := from (@unit_as_iso_of_iso (D^op) (C^op)
                       (Opposite_Functor U) (Opposite_Functor F)
                       (Opposite_Adjunction F U A) (iso_id_op j))).
    exact (@Build_Transform C C Id[C] (F ◯ U) counit_iso_inverse
             (fun x y f => @naturality_sym _ _ _ _ N y x f)
             (fun x y f => @naturality _ _ _ _ N y x f)).
  - intro c; simpl.
    refine (Equivalence_Transitive _ _ _
              (@is_right_inverse _ _ _ _ (counit_iso_of_iso c)) _); cat.
  - intro c; simpl.
    refine (Equivalence_Transitive _ _ _
              (@is_left_inverse _ _ _ _ (counit_iso_of_iso c)) _); cat.
Defined.

Example counit_as_iso_of_iso_to (c : C) :
  transform[to counit_as_iso_of_iso] c = ε c := eq_refl.
Example counit_as_iso_of_iso_from (c : C) :
  transform[from counit_as_iso_of_iso] c = counit_iso_inverse c := eq_refl.

(* Mathlib's [fullyFaithfulROfCompIsoId]. *)
Corollary right_adjoint_fully_faithful_of_iso :
  (Functor.Full U * Functor.Faithful U)%type.
Proof using A j.
  exact (snd (@right_adjoint_fully_faithful_iff_counit_iso C D F U A)
           counit_iso_of_iso).
Defined.

Definition CounitFixed_of_iso (c : C) : sobj C (CounitFixed A) c :=
  counit_iso_of_iso c.

Definition UnitFixed_of_counit_iso (c : C) : sobj D (UnitFixed A) (U c) :=
  unit_iso_of_counit_iso A c (counit_iso_of_iso c).

End Counit.

#[export] Instance counit_iso_inverse_Proper {C D : Category}
  {F : D ⟶ C} {U : C ⟶ D} (A : F ⊣ U) (c : C) :
  Proper (equiv ==> equiv)
    (fun j : F ◯ U ≅[Fun] Id[C] => counit_iso_inverse A j c).
Proof.
  intros i j [Hto Hfrom]; unfold counit_iso_inverse.
  apply compose_respects; [ | apply compose_respects ].
  - exact (Hto (F (U c))).
  - reflexivity.
  - exact (Hfrom c).
Qed.

#[export] Instance counit_as_iso_of_iso_Proper {C D : Category}
  {F : D ⟶ C} {U : C ⟶ D} (A : F ⊣ U) :
  Proper (equiv ==> equiv) (@counit_as_iso_of_iso C D F U A).
Proof.
  intros i j H; split; intro c.
  - reflexivity.
  - exact (counit_iso_inverse_Proper A c i j H).
Qed.

(** ** The same from an equivalence of functors *)

Section Equiv.

Context {C D : Category} {F : D ⟶ C} {U : C ⟶ D}.
Context (A : F ⊣ U).

Definition unit_iso_of_equiv (E : U ◯ F ≈ Id[D]) (x : D) :
  IsIsomorphism (@unit C D F U A x) := unit_iso_of_iso A (equiv_iso E) x.

Definition unit_as_iso_of_equiv (E : U ◯ F ≈ Id[D]) : Id[D] ≅[Fun] U ◯ F :=
  unit_as_iso_of_iso A (equiv_iso E).

Definition counit_iso_of_equiv (E : F ◯ U ≈ Id[C]) (c : C) :
  IsIsomorphism (@counit C D F U A c) := counit_iso_of_iso A (equiv_iso E) c.

Definition counit_as_iso_of_equiv (E : F ◯ U ≈ Id[C]) : F ◯ U ≅[Fun] Id[C] :=
  counit_as_iso_of_iso A (equiv_iso E).

End Equiv.

(** ** Witnesses *)

(* On the group with two elements as a one-object category, the non-unit
   element is a natural automorphism of the identity functor.  It is not the
   unit of the identity adjunction, and the inverse computed for that unit is
   the unit element, not the twist. *)
Definition xor_twist : Id[Deloop Bool_Xor_Grp] ◯ Id[Deloop Bool_Xor_Grp]
                         ≅[Fun] Id[Deloop Bool_Xor_Grp].
Proof.
  pose (B := Deloop Bool_Xor_Grp).
  unshelve refine (@Build_Isomorphism (@Fun B B) (Id[B] ◯ Id[B]) Id[B]
    (@Build_Transform' B B (Id[B] ◯ Id[B]) Id[B] (fun _ => true) _)
    (@Build_Transform' B B Id[B] (Id[B] ◯ Id[B]) (fun _ => true) _) _ _).
  - intros x y f; now destruct f.
  - intros x y f; now destruct f.
  - intro x; reflexivity.
  - intro x; reflexivity.
Defined.

Example xor_twist_component :
  transform[to xor_twist] ttt = true := eq_refl.
Example xor_twist_unit :
  @unit _ _ _ _ (@Adjunction_Id (Deloop Bool_Xor_Grp)) ttt = false := eq_refl.
Example xor_twist_inverse :
  @two_sided_inverse _ _ _ _ (unit_iso_of_iso Adjunction_Id xor_twist ttt)
    = false := eq_refl.

(* The reflection of setoids into those with a propositional equivalence.  The
   isomorphism is given by the identity on carriers, without mentioning the
   counit. *)
Definition PropSets_trunc_Incl_iso :
  PropSets_trunc ◯ PropSets_Incl ≅[Fun] Id[PropSets].
Proof.
  unshelve refine (@Build_Isomorphism Fun
    (PropSets_trunc ◯ PropSets_Incl) Id[PropSets]
    (@Build_Transform' PropSets PropSets
       (PropSets_trunc ◯ PropSets_Incl) Id[PropSets] (fun X => _) _)
    (@Build_Transform' PropSets PropSets
       Id[PropSets] (PropSets_trunc ◯ PropSets_Incl) (fun X => _) _) _ _).
  - unshelve eexists; [ | exact I ].
    unshelve refine (@Build_SetoidMorphism _ _ _ _ (fun x => x) _).
    intros x y H; exact (@pequiv_elim_inhabited _ _ (projT2 X) x y H).
  - intros X Y f x; simpl; reflexivity.
  - unshelve eexists; [ | exact I ].
    unshelve refine (@Build_SetoidMorphism _ _ _ _ (fun x => x) _).
    intros x y H; exact (inhabits H).
  - intros X Y f x; simpl; exact (inhabits (reflexivity _)).
  - intros X x; simpl; reflexivity.
  - intros X x; simpl; exact (inhabits (reflexivity _)).
Defined.

Definition PropSets_counit_iso (X : PropSets) :
  IsIsomorphism (@counit _ _ _ _ PropSets_trunc_Incl X) :=
  counit_iso_of_iso PropSets_trunc_Incl PropSets_trunc_Incl_iso X.
