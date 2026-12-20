Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Lists.List.
Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Structure.Monoidal.
Require Import Category.Construction.PROP.
Require Import Category.Construction.PROP.Signature.
Require Import Category.Construction.PROP.Term.
Require Import Category.Construction.PROP.Instance.
Require Import Category.Construction.PROP.Presentation.
Require Import Category.Construction.PROP.StrictPROP.
Require Import Category.Construction.PROP.Interp.
Require Import Category.Construction.ColouredPROP.UnitBridge.

Import ListNotations.
Local Open Scope nat_scope.

(** Neither injectivity nor generation is a law of the relaxed [PROP].
    Reuse the free PROP's category and monoidal structures, but name
    every natural by its unit. *)
Definition ConstantPROP (S : Signature) : PROP := {|
  prop_cat := @prop_cat (FreePROP S);
  prop_strict := @prop_strict (FreePROP S);
  prop_symmetric := @prop_symmetric (FreePROP S);
  prop_monoidal_coherence := @prop_monoidal_coherence (FreePROP S);
  prop_of_nat := fun _ => 0;
  prop_unit_zero := eq_refl;
  prop_tensor_plus := fun _ _ => eq_refl
|}.
Example constant_names (S : Signature) :
  @prop_of_nat (ConstantPROP S) 0 = @prop_of_nat (ConstantPROP S) 1 := eq_refl.
Lemma constant_omits_one (S : Signature) :
  forall n, @prop_of_nat (ConstantPROP S) n <> 1.
Proof. intros n E; discriminate E. Qed.
Lemma constant_not_strict (S : Signature) : @StrictPROP (ConstantPROP S) -> False.
Proof.
  intro H.
  pose proof (@strict_prop_injective (ConstantPROP S) H 0 1 eq_refl) as E.
  discriminate E.
Qed.

(** Even a strict PROP need not embed permutations faithfully: impose
    every parallel equation on the free syntax. *)
Definition AllEquations (S : Signature) : SMT := {|
  smt_sig := S;
  smt_eqs := fun _ _ _ _ => True
|}.
Lemma presented_all_parallel (S : Signature) (m n : nat)
  (f g : @hom (PresentedPROP (AllEquations S)) m n) :
  f ≈[PresentedPROP (AllEquations S)] g.
Proof. apply TEW_ax; constructor. Qed.
Example strict_swap_collapses (S : Signature) :
  @T_swap S ≈[PresentedPROP (AllEquations S)] @T_id S 2.
Proof. apply presented_all_parallel. Qed.

(** Bijectivity is weaker than a literal equality of object types:
    [RepeatPROP] has lists of unit as objects and names n by [repeat tt n]. *)
#[local] Instance RepeatStrictPROP (S : Signature) : @StrictPROP (RepeatPROP S).
Proof.
  refine {| prop_of_nat_bijective := _ |}; intro xs.
  refine {| unique_obj := length xs; unique_property := _; uniqueness := _ |}.
  - apply unit_list_eta.
  - intros n E. apply (f_equal (@length unit)) in E.
    change (length (repeat tt n) = length xs) in E.
    rewrite repeat_length in E. symmetry; exact E.
Defined.
Example repeat_index_two (S : Signature) :
  @prop_index (RepeatPROP S) (RepeatStrictPROP S) [tt;tt] = 2 := eq_refl.
Example repeat_round_trip (S : Signature) :
  @prop_of_nat (RepeatPROP S) (@prop_index (RepeatPROP S) (RepeatStrictPROP S) [tt;tt]) = [tt;tt] := eq_refl.

(** Both requested instances and their monoid isomorphisms elaborate
    for arbitrary signatures and theories. *)
Definition free_iso (S : Signature) :=
  @prop_object_monoid_iso (FreePROP S) (StrictPROP_of_FreePROP S).
Definition presented_iso (E : SMT) :=
  @prop_object_monoid_iso (PresentedPROP E) (StrictPROP_of_PresentedPROP E).
Definition repeat_iso (S : Signature) :=
  @prop_object_monoid_iso (RepeatPROP S) (RepeatStrictPROP S).

(** The accessor pack denotes the existing homs, identity, book-ordered
    composition, casted braid and casted tensor. *)
Section BookPack.
Context (S : Signature).
Let P := FreePROP S.
Let D := prop_book_data P.

Example book_identity (n : nat) :
  @pid D n ≈[P] @id P (@prop_of_nat P n).
Proof. reflexivity. Qed.
Example book_composition (m n p : nat)
  (f : @hom P (@prop_of_nat P m) (@prop_of_nat P n))
  (g : @hom P (@prop_of_nat P n) (@prop_of_nat P p)) :
  @pcomp D m n p f g ≈[P] @Category.Theory.Category.compose P _ _ _ g f.
Proof. reflexivity. Qed.
Example book_symmetry (m n : nat) :
  @psym D m n ≈[P] @prop_braid P m n.
Proof. reflexivity. Qed.
Example book_tensor (m m' n n' : nat)
  (f : @hom P (@prop_of_nat P m) (@prop_of_nat P m'))
  (g : @hom P (@prop_of_nat P n) (@prop_of_nat P n')) :
  @ptensor D m m' n n' f g ≈[P] @prop_tensor_hom P m m' n n' f g.
Proof. reflexivity. Qed.
End BookPack.

(** The object-monoid isomorphism is not confined to Set-sized objects. *)
Polymorphic Section LargeObjects.
  Universe u.
  Constraint Set < u.
  Context (P : PROP@{u u u}) (H : @StrictPROP P).
  Definition large_object_monoid_iso := @prop_object_monoid_iso P H.
End LargeObjects.

Print Assumptions StrictPROP.
Print Assumptions prop_object_monoid_iso.
Print Assumptions StrictPROP_of_FreePROP.
Print Assumptions StrictPROP_of_PresentedPROP.
