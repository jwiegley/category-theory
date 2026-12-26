(** * Preorder reflection and the inclusion of thin categories

    Fong and Spivak, Seven Sketches in Compositionality, §3.2.3, pp. 85–86.
    There are two readings of “at most one arrow” here.  [PreorderReflect]
    retains arrows but identifies all parallel ones by [≈].  This gives the
    left adjoint to the full inclusion of thin categories in [Cat], where
    uniqueness of a factorization means natural isomorphism of functors.
    This is not an inclusion of Instance/Ord.v's [Ord]: there maps are
    compared pointwise in the carrier setoid, not by mutual relatedness.

    For the literal order on objects use Structure/Thin.v's [thin_preorder]
    and [thin_PreOrder]: the relation [inhabited (x ~> y)] lives in [Prop],
    unlike Theory/Category.v's [hom_preorder], whose witnesses are arrows.
    Its [Proset] has the same objects and inhabited homs as the quotient,
    and is itself universal for maps to any [Proset], without choice. Only
    the passage back to actual arrows of the quotient uses [HomChoice]. *)

Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Adjunction.
Require Import Category.Theory.Universal.Arrow.
Require Import Category.Construction.Subcategory.
Require Import Category.Construction.Reflective.
Require Import Category.Construction.PreorderReflection.
Require Import Category.Structure.Thin.
Require Import Category.Instance.Cat.
Require Import Category.Instance.Proset.
Require Import Category.Instance.Proset.Order.
Require Import Stdlib.Classes.RelationClasses.

(** ** Truncation and comparison *)

Lemma reflect_parallel {C : Category} {x y : C} (f g : x ~> y) :
  fmap[Reflect C] f ≈ fmap[Reflect C] g.
Proof. apply preorder_reflect_thin. Qed.

Lemma preorder_reflection_order (C : Category) (x y : C) :
  inhabited (x ~{PreorderReflect C}~> y) <->
  inhabited (x ~{Proset (thin_PreOrder C)}~> y).
Proof.
  destruct (hom_preorder_Proset (thin_PreOrder C) x y); split; assumption.
Qed.

Definition preorder_reflection_comparison (C : Category) :
  PreorderReflect C ⟶ Proset (thin_PreOrder C) :=
  thin_to_Proset_Functor (PreorderReflect C).

Definition preorder_reflection_iso (C : Category) (ch : HomChoice C) :
  PreorderReflect C ≅[Cat] Proset (thin_PreOrder C) :=
  thin_Proset_iso (PreorderReflect_Thin C) ch.

(** A functor to a preorder sends an inhabited hom to a proof of the
    target relation. No witness is extracted into [Type]. *)
Section ProsetReflection.
Context {A : Type} {R : A → A → Prop} (P : PreOrder R).
Context {C : Category} (F : C ⟶ Proset P).

Program Definition proset_reflection_lift :
  Proset (thin_PreOrder C) ⟶ Proset P := {|
  fobj := fun x => F x;
  fmap := fun x y h => match h return R (F x) (F y) with
                       | inhabits f => fmap[F] f end
|}.

Theorem proset_reflection_universal :
  ∃! G : Proset (thin_PreOrder C) ⟶ Proset P,
    F ≈ G ◯ thin_to_Proset_Functor C.
Proof.
  unshelve eexists.
  - exact proset_reflection_lift.
  - exists (fun x => iso_id); intros; exact I.
  - intros G [i _]; exists i; intros; exact I.
Defined.
End ProsetReflection.

(** Even a [Cat] isomorphism with arbitrary object maps would let us
    choose arrows: go across in [Prop], back by the inverse functor,
    then conjugate by the components of the round trip. *)
Theorem preorder_reflection_iso_iff (C : Category) :
  (PreorderReflect C ≅[Cat] Proset (thin_PreOrder C)) ↔ HomChoice C.
Proof.
  split; [| exact (preorder_reflection_iso C)].
  intros i x y h.
  destruct (iso_from_to i) as [j _].
  exact (to (j y) ∘ fmap[from i]
    (fmap[proset_reflection_lift (thin_PreOrder C) (to i)] h) ∘ from (j x)).
Defined.

(** ** The full subcategory of thin categories *)

Definition Thin_Sub : Subcategory Cat :=
  @Build_Subcategory Cat Thin
    (fun _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ _ _ _ _ => I)
    (fun _ _ => I).

Definition ThinCat : Category := Sub Cat Thin_Sub.

Lemma Thin_Sub_Full : Category.Construction.Subcategory.Full Cat Thin_Sub.
Proof. intros x y ox oy f; exact I. Defined.

Definition preorder_reflection_obj (C : Category) : ThinCat :=
  (PreorderReflect C; PreorderReflect_Thin C).

(** In [Cat] the comparison of two factorizations supplies isomorphisms
    on objects, not equalities as in [ThinLift_unique]. They already have
    the right endpoints, and naturality follows from thinness. *)
Theorem preorder_reflection_universal (C : Category) :
  ∀ (D : ThinCat) (F : C ~{Cat}~> Incl Cat Thin_Sub D),
    ∃! G : preorder_reflection_obj C ~{ThinCat}~> D,
      F ≈ fmap[Incl Cat Thin_Sub] G ∘ Reflect C.
Proof.
  intros D F.
  unshelve eexists.
  - exact (ThinLift `2 D F; I).
  - exists (fun x => iso_id); intros; apply (`2 D).
  - intros G [i _]; exists i; intros; apply (`2 D).
Defined.

Definition preorder_reflection_arrow (C : Category) :
  @UniversalArrow Cat ThinCat C (Incl Cat Thin_Sub) :=
  @universal_arrow_from_UMP Cat ThinCat C (Incl Cat Thin_Sub)
    (preorder_reflection_obj C) (Reflect C) (preorder_reflection_universal C).

Definition PreorderReflector : Cat ⟶ ThinCat :=
  LeftAdjointFunctorFromUniversalArrows (Incl Cat Thin_Sub)
    preorder_reflection_arrow.

Definition preorder_reflection_adjunction :
  PreorderReflector ⊣ Incl Cat Thin_Sub :=
  AdjunctionFromUniversalArrows (Incl Cat Thin_Sub) preorder_reflection_arrow.

Definition Thin_Reflective_in_Cat : Reflective Thin_Sub :=
  @Build_Reflective Cat Thin_Sub Thin_Sub_Full
    PreorderReflector preorder_reflection_adjunction.

Definition PreorderReflectFunctor : Cat ⟶ Cat :=
  Incl Cat Thin_Sub ◯ PreorderReflector.

Example preorder_reflector_obj (C : Category) :
  PreorderReflectFunctor C = PreorderReflect C := eq_refl.

Lemma preorder_reflector_map {C D : Category} (F : C ⟶ D) :
  fmap[PreorderReflectFunctor] F ≈
  ThinLift (PreorderReflect_Thin D) (Reflect D ◯ F).
Proof.
  apply (uniqueness (@ump_universal_arrows Cat ThinCat C (Incl Cat Thin_Sub)
    (preorder_reflection_arrow C) (preorder_reflection_obj D) (Reflect D ◯ F))
    (ThinLift (PreorderReflect_Thin D) (Reflect D ◯ F); I)).
  exists (fun x => iso_id); intros; exact I.
Qed.

Lemma preorder_reflection_unit (C : Category) :
  @Category.Theory.Adjunction.unit _ _ _ _ preorder_reflection_adjunction C
    ≈ Reflect C.
Proof. apply fun_equiv_id_left. Qed.
