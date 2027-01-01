Require Import Category.Lib.
Require Import Category.Lib.Setoid.Propositional.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Skeleton.
Require Import Category.Construction.Comma.Special.
Require Import Category.Structure.Dagger.
Require Import Category.Structure.Discrete.
Require Import Category.Instance.Cat.
Require Import Category.Instance.StrictCat.
Require Import Category.Instance.Discrete.
Require Import Category.Instance.Discrete.Reconstruct.
Require Import Category.Instance.Proset.
Require Import Category.Instance.Proset.Order.
Require Import Category.Instance.Proset.Skeletal.
Require Import Category.Instance.Poset.Dagger.
From Stdlib Require Import Arith.PeanoNat Bool.Bool.

(** The symmetrization always exists, but the original order need not
    be reversible, even with skeletality. *)
Example le_symmetrization : Equivalence (@Isomorphism (Proset Nat.le_preorder)) :=
  @iso_equivalence (Proset Nat.le_preorder).

Example le_skeletal : Skeletal (Proset Nat.le_preorder) := Nat_le_Skeletal.

Example le_not_dagger : DaggerPreorder (Proset Nat.le_preorder) → False :=
  fun D => Nat.nle_succ_diag_l 0%nat
    (fst (dagger_iff_symmetric Nat.le_preorder) D 0%nat 1%nat (Nat.le_0_l 1%nat)).

(** Conversely a dagger need not be discrete. In this example the two
    distinct objects are related even after both conversions. *)
Definition all_dagger : DaggerPreorder (Proset (codiscrete_PreOrder bool)) :=
  snd (dagger_iff_symmetric (codiscrete_PreOrder bool)) (fun _ _ _ => I).

Example all_not_discrete : Discrete (Proset (codiscrete_PreOrder bool)) → False.
Proof. intro D; pose proof (`1 (D false true I)) as e; discriminate. Qed.

Example all_not_skeletal : Skeletal (Proset (codiscrete_PreOrder bool)) → False :=
  fun S => all_not_discrete (skeletal_dagger_is_discrete S all_dagger).

Example all_back :
  @equiv bool (dagger_preorder_setoid (setoid_proset_dagger
    (dagger_proset_prop_equiv (codiscrete_PreOrder bool) all_dagger))) false true := I.

(** Inspect the maps before comparing morphisms: every pair of parallel
    arrows in the target proset is equivalent. *)
Section Proset.
  Context {A : Type} {R : A → A → Prop} (P : RelationClasses.PreOrder R)
          (D : DaggerPreorder (Proset P)).
  Let S := dagger_preorder_setoid D.
  Let E := dagger_proset_prop_equiv P D.
  Let i := dagger_proset_roundtrip P D.

  Example actual_relation : @equiv A S = R := eq_refl.
  Example actual_equivalence : RelationClasses.Equivalence R :=
    dagger_proset_equivalence P D.
  Example reversed (x y : A) (r : R x y) : R y x := dagger_preorder_symmetric D x y r.
  Example presented_relation : @pequiv A S E = R := eq_refl.
  Example proset_on_equiv : @hom (Proset (setoid_PreOrder E)) = @equiv A S := eq_refl.
  Example restored_dagger : DaggerPreorder (Proset (setoid_PreOrder E)) :=
    setoid_proset_dagger E.
  Example to_object (x : A) : fobj[to i] x = x := eq_refl.
  Example from_object (x : A) : fobj[from i] x = x := eq_refl.
  Example forward (x y : A) (r : R x y) : R x y := @fmap _ _ (to i) x y r.
  Example backward (x y : A) (r : R x y) : R x y := @fmap _ _ (from i) x y r.
End Proset.

(** A genuinely Type-valued equivalence, not a Prop coerced to Type. *)
Definition tagged : Setoid bool := {|
  equiv := fun _ _ => bool;
  setoid_equiv := {|
    Equivalence_Reflexive := fun _ => true;
    Equivalence_Symmetric := fun _ _ => negb;
    Equivalence_Transitive := fun _ _ _ => orb
  |}
|}.

Example tagged_dagger : DaggerCategory (DiscreteSetoidCat tagged) :=
  dagger_preorder_dagger (setoid_dagger_preorder tagged).
Example tagged_reversal : Is_true (@dagger _ tagged_dagger false true false) := I.
Example tagged_restored :
  dagger_preorder_setoid (setoid_dagger_preorder tagged) = tagged :=
  setoid_dagger_roundtrip tagged.

Section Unsquashed.
  Context {C : Category} (D : DaggerPreorder C).
  Let i := dagger_preorder_roundtrip D.
  Example unsquashed_to (x : C) : fobj[to i] x = x := eq_refl.
  Example unsquashed_from (x : C) : fobj[from i] x = x := eq_refl.
  Example unsquashed_arrows {x y : C} (f : x ~> y) :
    fmap[from i] (fmap[to i] f) ≈ f := reflexivity f.
End Unsquashed.

(** Exercise 1.73 and the preorder round trips do not need object UIP. *)
Section Equality.
  Context (A : Type).
  Let P := discrete_PreOrder A.
  Let S : Skeletal (Proset P) :=
    snd (Proset_Skeletal_iff_Antisymmetric P) (fun _ _ e _ => e).
  Let D := snd (dagger_iff_symmetric P) (fun _ _ e => eq_sym e).
  Example equality_discrete : Discrete (Proset P) := skeletal_dagger_is_discrete S D.
  Example equality_set : obj[Proset P] = A := set_discrete_preorder_roundtrip A.
  Example equality_back : Proset P ≅[StrictCat] Proset (discrete_PreOrder (Proset P)) :=
    skeletal_dagger_set S D.
  Example equality_back_to (x : A) : fobj[to equality_back] x = x := eq_refl.
  Example equality_back_from (x : A) : fobj[from equality_back] x = x := eq_refl.
  Example equality_strict_needs_UIP (i : DiscreteCat A ≅[Cat] Proset P) :
    ∀ (x y : A) (p q : x = y), p = q :=
    fst (discrete_preorder_DiscreteCat_iff_UIP (proset_thin P) equality_discrete) i.
End Equality.

(** The strict equality-proof reading is inhabited too. *)
Example bool_reconstruction : DiscreteCat bool ≅[Cat] Proset (discrete_PreOrder bool) :=
  DiscreteCat_set_roundtrip (discrete_PreOrder_discrete bool)
    (DiscreteRigid_dec (Proset (discrete_PreOrder bool)) Bool.bool_dec).

Section Reconstruction.
  Context {C : Category} (D : Discrete C) (R : DiscreteRigid C).
  Let i := DiscreteCat_set_roundtrip D R.
  Example objects_back : obj[DiscreteCat C] = obj[C] := set_DiscreteCat_roundtrip C.
  Example category_back : to i ◯ from i ≈ Id[C] := iso_to_from i.
  Example discrete_back : from i ◯ to i ≈ Id[DiscreteCat C] := iso_from_to i.
End Reconstruction.
