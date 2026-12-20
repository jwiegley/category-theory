Require Import Stdlib.Arith.PeanoNat.
Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Functor.Bifunctor.
Require Import Category.Structure.Monoidal.
Require Import Category.Structure.Monoidal.Strict.
Require Import Category.Structure.Monoidal.Symmetric.
Require Import Category.Construction.PROP.
Require Import Category.Construction.PROP.Interp.
Require Import Category.Construction.PROP.Instance.
Require Import Category.Construction.PROP.Signature.
Require Import Category.Construction.PROP.Presentation.
Require Import Category.Instance.Sets.
Require Import Category.Lib.Setoid.
Require Import Category.Construction.Deloop.
Require Import Category.Structure.Groupoid.
Generalizable All Variables.
Local Open Scope nat_scope.

(** * Strictly indexed PROPs *)

(* Fong and Spivak, Seven Sketches in Compositionality, Definition 5.2
   (printed p. 149, PDF p. 161, arXiv:1803.05316v3): the objects of a
   prop are the natural numbers, the unit is zero and tensor on objects is
   addition.  [PROP] already supplies the latter two equations but does
   not require its naming map to be bijective.  [StrictPROP] adds exactly
   that missing object correspondence, without changing [PROP].

   The project's Unicode [∃!] is [Unique] from [Lib/Setoid.v], a Type-valued
   record with a chosen witness and uniqueness up to the nat setoid, whose
   equivalence is Leibniz equality.  Thus [prop_index] is constructively
   available without a choice axiom.  It is stronger data than merely
   asserting stdlib's Prop-valued [exists!]; no elimination from that
   proposition into [nat] is used.  The resulting object correspondence is
   a bijection, not a Leibniz equality of the two object TYPES.

   [prop_object_monoid_iso] is an actual [MonIso] between [Nat_Plus] and
   the monoid of PROP objects under the strict tensor.  It applies the
   existing strict object laws, not the generally non-definitional
   coherence of the strict and symmetric monoidal paths.  The five data
   of the book are packaged by [prop_book_data]: its symmetry and tensor
   reuse [prop_braid] and [prop_tensor_hom], including their boundary
   casts and the existing reconciliation of the two monoidal paths.

   [FreePROP] and [PresentedPROP] satisfy the refinement for every
   signature and theory.  [Lawvere_PROP] retains its source
   [LawvereTheory]'s naming and is not asserted to be strict without a
   further bijectivity witness; this does not rule out particular
   Lawvere theories whose naming IS bijective.  The distinct filename
   avoids overwriting [Construction/PROP/Strict.v], the free-category
   strict-monoidal construction used by [FreePROP]. *)

(** Unique fibres are taken in the discrete setoid on [nat]. *)
Class StrictPROP (P : PROP) : Type := {
  prop_of_nat_bijective : forall x : P, ∃! n : nat, @prop_of_nat P n = x
}.

Section Main.
Context (P : PROP).
Context `{SP : @StrictPROP P}.
Definition prop_index (x : P) : nat := unique_obj (@prop_of_nat_bijective P SP x).
Lemma prop_named_index (x : P) : @prop_of_nat P (prop_index x) = x.
Proof. exact (unique_property (@prop_of_nat_bijective P SP x)). Qed.
Lemma prop_index_named (n : nat) : prop_index (@prop_of_nat P n) = n.
Proof. exact (uniqueness (@prop_of_nat_bijective P SP (@prop_of_nat P n)) n eq_refl). Qed.
Definition strict_prop_injective (m n : nat) :
  @prop_of_nat P m = @prop_of_nat P n -> m = n.
Proof using P SP.
  intro E; apply (f_equal prop_index) in E; now rewrite !prop_index_named in E.
Qed.

(** Every object, not merely every named object, is a tensor power of 1. *)
Lemma strict_prop_every_object_iter (x : P) :
  x = @iter_tensor P (prop_index x).
Proof.
  rewrite <- (@prop_of_nat_iter P (prop_index x)).
  symmetry; apply prop_named_index.
Qed.
End Main.

Section ObjectMonoid.
Context (P : PROP).
Definition prop_object_setoid : SetoidObject :=
  {| carrier := @obj P; is_setoid := eq_Setoid (@obj P) |}.
Definition prop_object_monoid : MonObject.
Proof using P.
  refine {| mon_setoid := prop_object_setoid;
            mon_unit := @I P (@strict_is_monoidal P (@prop_strict P));
            mon_op := fun x y => (x ⨂[@strict_is_monoidal P (@prop_strict P)] y)%object |}.
  - intros x x' H y y' H'; cbn in H, H'; subst; reflexivity.
  - intros x y z; symmetry; apply (@strict_assoc_obj P (@prop_strict P)).
  - intro x; apply (@strict_unit_left_obj P (@prop_strict P)).
  - intro x; apply (@strict_unit_right_obj P (@prop_strict P)).
Defined.
Definition prop_nat_to_obj : MonHom Nat_Plus prop_object_monoid.
Proof using P.
  unshelve refine (@Build_MonHom Nat_Plus prop_object_monoid (@prop_of_nat P) _ _ _).
  - symmetry; exact (@prop_unit_zero P).
  - intros a b; symmetry; exact (@prop_tensor_plus P a b).
Defined.
Context `{SP : @StrictPROP P}.
Definition prop_obj_to_nat : MonHom prop_object_monoid Nat_Plus.
Proof using P SP.
  unshelve refine (@Build_MonHom prop_object_monoid Nat_Plus (@prop_index P SP) _ _ _).
  - intros x y E; cbn in E; subst; reflexivity.
  - change (@prop_index P SP (@I P (@strict_is_monoidal P (@prop_strict P))) = 0%nat).
    rewrite (@prop_unit_zero P). apply prop_index_named.
  - intros x y.
    change (@prop_index P SP (x ⨂[@strict_is_monoidal P (@prop_strict P)] y)%object =
            (@prop_index P SP x + @prop_index P SP y)%nat).
    apply (@strict_prop_injective P SP).
    rewrite prop_named_index.
    rewrite <- (@prop_tensor_plus P (@prop_index P SP x) (@prop_index P SP y)).
    now rewrite !prop_named_index.
Defined.
Definition prop_object_monoid_iso : MonIso Nat_Plus prop_object_monoid :=
  @Build_MonIso Nat_Plus prop_object_monoid prop_nat_to_obj prop_obj_to_nat
    (@prop_named_index P SP) (@prop_index_named P SP).
End ObjectMonoid.

(** The five pieces of book data, plus their hom-setoid structure.
    This is an accessor pack of an existing [PROP], not a stand-alone
    axiomatization or reconstruction theorem.  Composition takes the
    first arrow first, as in the book. *)
Record PROPBookData : Type := {
  phom : nat -> nat -> Type;
  phomset : forall m n, Setoid (phom m n);
  pid : forall n, phom n n;
  psym : forall m n, phom (m+n) (n+m);
  pcomp : forall {m n p}, phom m n -> phom n p -> phom m p;
  ptensor : forall {m m' n n'}, phom m m' -> phom n n' -> phom (m+n) (m'+n')
}.
Definition prop_book_data (P : PROP) : PROPBookData := {|
  phom := fun m n => @hom P (@prop_of_nat P m) (@prop_of_nat P n);
  phomset := fun m n => @homset P (@prop_of_nat P m) (@prop_of_nat P n);
  pid := fun n => @id P (@prop_of_nat P n);
  psym := prop_braid P;
  pcomp := fun m n p f g => @Category.Theory.Category.compose P _ _ _ g f;
  ptensor := fun m m' n n' f g => @prop_tensor_hom P m m' n n' f g
|}.

(** The existing literal-natural object types yield the preferred
    constructive unique witnesses by reflexivity. *)
#[export] Instance StrictPROP_of_FreePROP (S : Signature) : @StrictPROP (FreePROP S).
Proof.
  refine {| prop_of_nat_bijective := _ |}; intro x.
  refine {| unique_obj := x; unique_property := eq_refl; uniqueness := _ |}.
  intros n E; symmetry; exact E.
Defined.
#[export] Instance StrictPROP_of_PresentedPROP (E : SMT) : @StrictPROP (PresentedPROP E).
Proof.
  refine {| prop_of_nat_bijective := _ |}; intro x.
  refine {| unique_obj := x; unique_property := eq_refl; uniqueness := _ |}.
  intros n H; symmetry; exact H.
Defined.
