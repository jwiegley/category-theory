Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Functor.Bifunctor.
Require Import Category.Construction.Product.
Require Import Category.Functor.Construction.Product.
Require Import Category.Instance.Fun.
Require Import Category.Instance.StrictCat.
Require Import Category.Structure.Monoidal.
Require Import Category.Structure.Monoidal.Strict.
Require Import Category.Functor.Structure.Monoidal.
Require Import Category.Functor.Structure.Monoidal.Strict.
Require Import Category.Construction.Quotient.
Require Import Category.Construction.PROP.
Require Import Category.Construction.PROP.Signature.
Require Import Category.Construction.PROP.Instance.
Require Import Category.Construction.PROP.Interp.
Require Import Category.Construction.PROP.Universal.
Require Import Category.Construction.PROP.Presentation.
Require Import Category.Construction.PROP.StrictPROP.
Require Import Category.Construction.PROP.Tietze.
Require Import Stdlib.Arith.PeanoNat.

(** * PROP functors (Seven Sketches, Definition 5.11)

    The two laws concern the named objects and tensor of arrows. We
    write the tensor equation as a square with transported identities,
    equivalently a cast at both endpoints. No braid square is required.

    Strict monoidal functors need not fix the generator. Conversely
    fixing names already determines the unit object comparison, since
    the unit is named by zero. It does not identify an independently
    supplied unit comparison arrow with the transported identity:
    endomorphisms of zero need not be trivial. On strict PROPs we build
    canonical comparisons from casts, proving their coherence rather
    than assuming it. This does not assert strictness of arbitrary
    monoidal comparison data or the symmetry required by [interp_unique]. *)

(* Keep the hom levels distinct: for example, matrices over the
   naturals have small homs but predicates on row vectors do not.
   Without explicit levels Rocq identifies them during elaboration. *)
Definition FixesNames@{a b c d e f +} {C : PROP@{a b c}} {D : PROP@{d e f}}
    (F : C ⟶ D) :=
  forall n, F (@prop_of_nat C n) = @prop_of_nat D n.

Definition named_tensor_path@{a b c d e f +} {C : PROP@{a b c}} {D : PROP@{d e f}}
    (F : C ⟶ D) (e : FixesNames F) m n :
  (F (@prop_of_nat C m) ⨂[MP D] F (@prop_of_nat C n))%object =
  F (@prop_of_nat C m ⨂[MP C] @prop_of_nat C n)%object :=
  eq_trans (tensor_obj_eq D (e m) (e n))
    (eq_trans (@prop_tensor_plus D m n)
      (eq_sym (eq_trans (f_equal F (@prop_tensor_plus C m n)) (e (m+n)%nat)))).

Class PROPFunctor@{i j k l m n +} (C : PROP@{i j k}) (D : PROP@{l m n}) := {
  pf_functor :> C ⟶ D;
  pf_obj : FixesNames pf_functor;
  pf_tensor : forall a b c d (f : @prop_of_nat C a ~{C}~> @prop_of_nat C b)
      (g : @prop_of_nat C c ~{C}~> @prop_of_nat C d),
    fmap[pf_functor] (f ⨂[MP C] g) ∘ id_cast (named_tensor_path pf_functor pf_obj a c) ≈
    id_cast (named_tensor_path pf_functor pf_obj b d) ∘
      (fmap[pf_functor] f ⨂[MP D] fmap[pf_functor] g)
}.

Lemma pf_tensor_cast {C D : PROP} (G : PROPFunctor C D) a b c d
    (f : @prop_of_nat C a ~{C}~> @prop_of_nat C b)
    (g : @prop_of_nat C c ~{C}~> @prop_of_nat C d) :
  fmap[G] (f ⨂[MP C] g) ≈
  hom_cast (named_tensor_path G (@pf_obj C D G) a c)
           (named_tensor_path G (@pf_obj C D G) b d)
           (fmap[G] f ⨂[MP D] fmap[G] g).
Proof.
  rewrite hom_cast_decompose, <- (@pf_tensor C D G a b c d f g).
  rewrite <- comp_assoc, id_cast_inv_r, id_right. reflexivity.
Qed.

Definition strict_prop_dec (P : PROP) `{SP : @StrictPROP P} : ObjDecEq P.
Proof.
  intros x y. destruct (Nat.eq_dec (prop_index P x) (prop_index P y)) as [h|h].
  - left. exact (eq_trans (eq_sym (prop_named_index P x))
      (eq_trans (f_equal (@prop_of_nat P) h) (prop_named_index P y))).
  - right. intro e. apply h. now subst.
Defined.

Section FromStrict.
Context {C D : PROP} {OD : ObjDecEq D} (F : C ⟶ D) (e : FixesNames F)
  (S : @StrictMonoidalFunctor C D (MP C) (MP D) F).
Definition PROPFunctor_of_Strict : PROPFunctor C D.
Proof using S OD e.
  refine {| pf_functor := F; pf_obj := e |}.
  intros a b c d f g.
  assert (H : forall m n,
    id_cast (named_tensor_path F e m n) ≈
    to (@ap_iso C D (MP C) (MP D) F S (@prop_of_nat C m) (@prop_of_nat C n))).
  { intros m n. symmetry. etransitivity; [apply strict_ap_iso_id |].
    rewrite (id_cast_irr (named_tensor_path F e m n)
      (@strict_ap_obj _ _ _ _ F S (@prop_of_nat C m) (@prop_of_nat C n))). reflexivity. }
  rewrite !H. exact (naturality (to (@ap_functor_iso _ _ _ _ F S))
    (@prop_of_nat C a, @prop_of_nat C c) (@prop_of_nat C b, @prop_of_nat C d) (f,g)).
Defined.
End FromStrict.

Section ToStrict.
Context {C D : PROP} `{SC : @StrictPROP C} {OD : ObjDecEq D} (G : PROPFunctor C D).
Local Abbreviation F := (@pf_functor C D G).
Definition pf_unit_path : @I D (MP D) = F (@I C (MP C)) :=
  eq_trans (@prop_unit_zero D) (eq_sym (eq_trans (f_equal F (@prop_unit_zero C))
    (@pf_obj C D G 0))).

Definition pf_ap_path (x y : C) : (F x ⨂[MP D] F y)%object = F (x ⨂[MP C] y)%object.
Proof using SC.
  rewrite <- (prop_named_index C x), <- (prop_named_index C y).
  exact (named_tensor_path F (@pf_obj C D G) _ _).
Defined.

Lemma pf_ap_natural {x y z w : C} (f : x ~> y) (g : z ~> w) :
  fmap[F] (f ⨂[MP C] g) ∘ id_cast (pf_ap_path x z) ≈
  id_cast (pf_ap_path y w) ∘ (fmap[F] f ⨂[MP D] fmap[F] g).
Proof using SC OD.
  revert f g. rewrite <- (prop_named_index C x), <- (prop_named_index C y),
    <- (prop_named_index C z), <- (prop_named_index C w). intros f g.
  rewrite (id_cast_irr (pf_ap_path _ _) (named_tensor_path F (@pf_obj C D G) _ _)).
  rewrite (id_cast_irr (pf_ap_path _ _) (named_tensor_path F (@pf_obj C D G) _ _)).
  apply pf_tensor.
Qed.

Local Definition dom : C ∏ C ⟶ D := @tensor D (MP D) ◯ F ∏⟶ F.
Local Definition cod : C ∏ C ⟶ D := F ◯ @tensor C (MP C).
Local Definition ap_to : dom ⟹ cod.
Proof using SC OD.
  refine (@Build_Transform' (C ∏ C) D dom cod
    (fun '(x,y) => id_cast (pf_ap_path x y)) _).
  intros [x z] [y w] [f g]. exact (pf_ap_natural f g).
Defined.
Local Definition ap_from : cod ⟹ dom.
Proof using SC OD.
  refine (@Build_Transform' (C ∏ C) D cod dom
    (fun '(x,y) => id_cast (eq_sym (pf_ap_path x y))) _).
  intros [x z] [y w] [f g]. exact (id_cast_flip D _ _ _ _ (pf_ap_natural f g)).
Defined.

Local Definition ap_comparison : dom ≅[[C ∏ C, D]] cod.
Proof using SC OD.
  unshelve refine (@Build_Isomorphism [C ∏ C, D] dom cod ap_to ap_from _ _).
  - intros [x y]. etransitivity; [apply id_cast_inv_r | symmetry; apply fmap_id].
  - intros [x y]. etransitivity; [apply id_cast_inv_l | symmetry; apply fmap_id].
Defined.

Local Lemma same_cast {x y : D} (a b : x = y) : id_cast a ≈ id_cast b.
Proof using OD. rewrite (obj_uip a b). reflexivity. Qed.

Definition pf_monoidal : @MonoidalFunctor C D (MP C) (MP D) F.
Proof using SC OD.
  unshelve refine {|
    pure_iso := id_cast_iso pf_unit_path;
    ap_functor_iso := ap_comparison;
    pure_iso_left := fun x => iso_compose (id_cast_iso (eq_sym (f_equal F (@strict_unit_left_obj C (@prop_strict C) x))))
      (@unit_left D (MP D) (F x));
    pure_iso_right := fun x => iso_compose (id_cast_iso (eq_sym (f_equal F (@strict_unit_right_obj C (@prop_strict C) x))))
      (@unit_right D (MP D) (F x));
    ap_iso_assoc := fun x y z => id_cast_iso
      (eq_trans (@strict_assoc_obj D (@prop_strict D) (F x) (F y) (F z))
        (eq_trans (tensor_obj_eq D eq_refl (pf_ap_path y z)) (pf_ap_path x _)))
  |}.
  - intro x. cbn. rewrite <- !strict_unitl_cast, fmap_id_cast, bimap_cast_id_r,
      !id_cast_trans. apply same_cast.
  - intro x. cbn. rewrite <- !strict_unitr_cast, fmap_id_cast, bimap_cast_id_l,
      !id_cast_trans. apply same_cast.
  - intros x y z. cbn. rewrite <- !strict_assoc_cast, fmap_id_cast, bimap_cast_id_r,
      bimap_cast_id_l, !id_cast_trans. apply same_cast.
Defined.

Definition pf_strict : @StrictMonoidalFunctor C D (MP C) (MP D) F := {|
  strict_functor_is_monoidal := pf_monoidal;
  strict_pure_obj := pf_unit_path;
  strict_ap_obj := pf_ap_path;
  strict_pure_iso_id := reflexivity _;
  strict_ap_iso_id := fun x y => reflexivity _
|}.
End ToStrict.

(** Only the objects of the category require bijective naming. This
    supplies decidable equality and lets us extend the named tensor law
    to all objects. Equality of arrows is [StrictCat]'s equality of the
    underlying functors, not equality of records or natural isomorphism. *)
Record NamedPROP := {
  named_prop :> PROP;
  named_strict : @StrictPROP named_prop
}.

Definition named_pf_strict {C D : NamedPROP} (F : PROPFunctor C D) :
    @StrictMonoidalFunctor C D (MP C) (MP D) F :=
  @pf_strict C D (named_strict C) (@strict_prop_dec D (named_strict D)) F.

Definition named_pf_of_strict {C D : NamedPROP} (F : C ⟶ D) (e : FixesNames F)
    (S : @StrictMonoidalFunctor C D (MP C) (MP D) F) : PROPFunctor C D :=
  @PROPFunctor_of_Strict C D (@strict_prop_dec D (named_strict D)) F e S.

Definition pf_id (C : NamedPROP) : PROPFunctor C C :=
  @named_pf_of_strict C C
    (Id[C]) (fun _ => eq_refl) (@Id_StrictMonoidalFunctor C (MP C)).

Definition pf_compose {C D E : NamedPROP} (G : PROPFunctor D E) (F : PROPFunctor C D) :
  PROPFunctor C E :=
  @named_pf_of_strict C E
    (G ◯ F) (fun n => eq_trans (f_equal G (@pf_obj _ _ F n)) (@pf_obj _ _ G n))
    (@Compose_StrictMonoidalFunctor C D E (MP C) (MP D) (MP E) G F
      (@named_pf_strict D E G) (@named_pf_strict C D F)).

Definition pf_setoid (C D : NamedPROP) : Setoid (PROPFunctor C D).
Proof.
  refine {| equiv := fun F G => @pf_functor C D F ≈[StrictCat] @pf_functor C D G |}.
  constructor.
  - intro F. reflexivity.
  - intros F G e. symmetry. exact e.
  - intros F G H e f. etransitivity; eassumption.
Defined.

Definition PROPCat : Category := {|
  obj := NamedPROP;
  hom := fun C D => PROPFunctor C D;
  homset := pf_setoid;
  id := pf_id;
  compose := @pf_compose;
  compose_respects := fun A B C G G' e F F' f =>
    @compose_respects StrictCat A B C G G' e F F' f;
  id_left := fun A B F => @id_left StrictCat A B F;
  id_right := fun A B F => @id_right StrictCat A B F;
  comp_assoc := fun A B C D H G F => @comp_assoc StrictCat A B C D H G F;
  comp_assoc_sym := fun A B C D H G F => @comp_assoc_sym StrictCat A B C D H G F
|}.

(** These are named instances, not global search hints: the endpoints
    alone cannot determine a relabeling or a generator valuation.
    [InterpF] already fixes names by conversion, so no separate object
    hypothesis is needed. *)
#[local] Instance PROPFunctor_of_RelabelFunctor {S T : Signature} (h : SubSig S T) :
  PROPFunctor (FreePROP S) (FreePROP T) :=
  @PROPFunctor_of_Strict (FreePROP S) (FreePROP T) Nat.eq_dec
    (RelabelFunctor h) (fun _ => eq_refl) (RelabelFunctor_Strict h).

#[local] Instance PROPFunctor_of_PresentedProj (E : SMT) :
  PROPFunctor (FreePROP (smt_sig E)) (PresentedPROP E) :=
  @PROPFunctor_of_Strict (FreePROP (smt_sig E)) (PresentedPROP E) Nat.eq_dec
    (PresentedProj E) (fun _ => eq_refl) (PresentedProj_Strict E).

#[local] Instance PROPFunctor_of_InterpF (S : Signature) (P : PROP)
    {HP : HomEqProp P} {OD : ObjDecEq P} (v : Valuation P S) :
    PROPFunctor (FreePROP S) P :=
  @PROPFunctor_of_Strict (FreePROP S) P OD (InterpF S P v)
    (fun _ => eq_refl) (InterpF_Strict S P v).
