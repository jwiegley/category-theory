Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Functor.Bifunctor.
Require Import Category.Structure.Monoidal.
Require Import Category.Structure.Monoidal.Braided.
Require Import Category.Structure.Monoidal.Symmetric.
Require Import Category.Functor.Structure.Monoidal.
Require Import Category.Functor.Structure.Monoidal.Braided.
Require Import Category.Functor.Opposite.
Require Import Category.Construction.Opposite.
Require Import Category.Construction.Opposite.Monoidal.
Require Import Category.Structure.Monoid.
Require Import Category.Theory.Algebra.Monoid.
Require Import Category.Theory.Algebra.Monoid.Hom.
Require Import Category.Theory.Algebra.Monoid.Product.
Require Import Category.Theory.Algebra.CommutativeMonoid.
Require Import Category.Theory.Algebra.Comonoid.

(** * Transport of internal monoids (Seven Sketches, Exercise 5.69)

    Part (2) needs only lax comparisons. The comparison square for
    braids is used solely to preserve commutativity. *)
Section Transport.
Context {C D : Category} `{MC : @Monoidal C} `{MD : @Monoidal D}.
Context (F : C ⟶ D) (L : @LaxMonoidalFunctor C D MC MD F).
Local Existing Instance L.

Lemma lax_ap_natural {a b c d : C} (f : a ~> b) (g : c ~> d) :
  lax_ap ∘ bimap (fmap[F] f) (fmap[F] g) ≈ fmap[F] (bimap f g) ∘ lax_ap.
Proof. exact (@naturality_sym _ _ _ _ (@ap_functor_nat _ _ _ _ _ L) (a,c) (b,d) (f,g)). Qed.

Lemma lax_left {a b c : C} (f : a ~> b) :
  lax_ap ∘ bimap (fmap[F] f) (id[F c]) ≈ fmap[F] (bimap f id[c]) ∘ lax_ap.
Proof. rewrite <- (fmap_id (Functor:=F) (x:=c)). apply lax_ap_natural. Qed.

Lemma lax_right {a b c : C} (f : a ~> b) :
  lax_ap ∘ bimap (id[F c]) (fmap[F] f) ≈ fmap[F] (bimap id[c] f) ∘ lax_ap.
Proof. rewrite <- (fmap_id (Functor:=F) (x:=c)). apply lax_ap_natural. Qed.

Definition Monoid_transport {x : C} (A : Monoid x) : Monoid (F x).
Proof using Type L.
  refine (@Build_Monoid D MD (F x) (fmap[F] mu[A] ∘ lax_ap)
    (fmap[F] eta[A] ∘ lax_pure) _ _ _).
  - rewrite bimap_comp_id_right, bimap_comp_id_left, !comp_assoc.
    rewrite <- (comp_assoc _ lax_ap (bimap (fmap[F] mu[A]) id)), lax_left.
    rewrite <- (comp_assoc _ lax_ap (bimap id (fmap[F] mu[A]))), lax_right.
    rewrite !comp_assoc, <- !fmap_comp, (@mu_assoc _ _ _ A), fmap_comp.
    rewrite <- !comp_assoc. apply compose_respects; [reflexivity|].
    rewrite !comp_assoc. apply lax_monoidal_assoc.
  - rewrite bimap_comp_id_right, comp_assoc, <- (comp_assoc _ lax_ap _), lax_left,
      comp_assoc, <- fmap_comp, (@mu_unit_left _ _ _ A).
    symmetry. apply lax_monoidal_unit_left.
  - rewrite bimap_comp_id_left, comp_assoc, <- (comp_assoc _ lax_ap _), lax_right,
      comp_assoc, <- fmap_comp, (@mu_unit_right _ _ _ A).
    symmetry. apply lax_monoidal_unit_right.
Defined.

Definition MonoidObject_transport {x : C} (A : @MonoidObject C MC x) :
    @MonoidObject D MD (F x) :=
  MonoidObject_of_Monoid (Monoid_transport (Monoid_of_MonoidObject A)).

Lemma MonoidHom_transport {x y : C} {A : Monoid x} {B : Monoid y} {f : x ~> y}
    (h : MonoidHom A B f) :
    MonoidHom (Monoid_transport A) (Monoid_transport B) (fmap[F] f).
Proof using Type L.
  destruct h as [P Q]. split; cbn [Monoid_transport mu eta].
  - rewrite comp_assoc, <- fmap_comp, P, fmap_comp, <- comp_assoc,
      <- lax_ap_natural, comp_assoc. reflexivity.
  - rewrite comp_assoc, <- fmap_comp, Q. reflexivity.
Qed.

Definition Mon_transport : @Mon C MC ⟶ @Mon D MD.
Proof using Type L.
  refine (@Build_Functor (@Mon C MC) (@Mon D MD)
    (fun X => (F (`1 X); Monoid_transport (`2 X)))
    (fun X Y f => (fmap[F] (`1 f); MonoidHom_transport (`2 f))) _ _ _).
  - intros X Y f g H. exact (@fmap_respects C D F _ _ _ _ H).
  - intro X. exact (@fmap_id C D F (`1 X)).
  - intros X Y Z f g. exact (@fmap_comp C D F _ _ _ (`1 f) (`1 g)).
Defined.
End Transport.

Section Commutative.
Context {C D : Category} `{SC : @SymmetricMonoidal C} `{SD : @SymmetricMonoidal D}.
Context (F : C ⟶ D) (B : @BraidedLaxMonoidalFunctor C D _ _ F).
Local Existing Instance B.

Definition CommutativeMonoid_transport {x : C} (A : CommutativeMonoid x) :
    CommutativeMonoid (F x).
Proof using Type B.
  refine (@Build_CommutativeMonoid D SD (F x)
    (Monoid_transport F (@braided_is_lax _ _ _ _ _ B) (@cmon_monoid _ _ _ A)) _).
  cbn [Monoid_transport mu]. rewrite <- comp_assoc, <- lax_braid_compat,
    comp_assoc, <- fmap_comp, (@mu_commutative_of_cmon _ _ _ A). reflexivity.
Defined.
End Commutative.

(** The dual comparison is oplax: its direction is lax on opposites. *)
Definition Comonoid_transport {C D : Category} `{MC : @Monoidal C} `{MD : @Monoidal D}
    (F : C ⟶ D)
    (L : @LaxMonoidalFunctor (C^op) (D^op) (@Monoidal_op C MC) (@Monoidal_op D MD) (F^op))
    {x : C} (A : @Comonoid C MC x) : @Comonoid D MD (F x) :=
  op_Monoid_to_Comonoid (Monoid_transport (F^op) L (Comonoid_to_op_Monoid A)).
