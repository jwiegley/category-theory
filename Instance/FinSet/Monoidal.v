Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Vectors.Fin.
Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Functor.Bifunctor.
Require Import Category.Construction.Opposite.
Require Import Category.Construction.Opposite.Monoidal.
Require Import Category.Structure.Cartesian.
Require Import Category.Structure.Cocartesian.
Require Import Category.Structure.Terminal.
Require Import Category.Structure.Initial.
Require Import Category.Structure.Monoidal.
Require Import Category.Structure.Monoidal.Strict.
Require Import Category.Structure.Monoidal.Braided.
Require Import Category.Structure.Monoidal.Symmetric.
Require Import Category.Structure.Monoidal.Internal.Product.
Require Import Category.Instance.FinSet.
Local Open Scope nat_scope.

(** * Disjoint union as a strict symmetric tensor on FinSet *)

(* Fong and Spivak, Seven Sketches, Example 5.3 and (5.4) (printed p. 150,
   PDF p. 162, arXiv:1803.05316v3).  Tensor is disjoint union, not the
   cartesian product.  The existing coproduct and initial object on
   [FinSet] are the cartesian and terminal structures on [FinSet^op];
   [CC_Monoidal], [CC_BraidedMonoidal] and [CC_SymmetricMonoidal] supply
   the generic cartesian tower, and [Monoidal_op]/[Braided_op]/[Symmetric_op]
   dualize it back.  All paths project to the same [FinSet_Monoidal]
   definitionally.  Tensor is [cover] and braid is [paws], at the
   pointwise hom-setoid equality [≈].

   Strictness is not a claim that natural-number addition is definitionally
   associative or right-unital on variables.  The left-unit equality is
   [eq_refl]; the associativity and right-unit object equalities use the
   standard arithmetic proofs.  Their coherence maps are proved to be
   identities TRANSPORTED along those equalities.  The proof compares
   finite positions, using the injectivity of [Fin.to_nat] and the fact
   that transport preserves a position.  No equality of functions, choice,
   or axiom is used.  Closed tensor and braid examples compute in
   [Instance/FinSet/PROP.v]. *)

Definition FinSet_Monoidal : @Monoidal FinSet :=
  @Monoidal_op (FinSet^op) (@CC_Monoidal (FinSet^op) FinSet_Cocartesian FinSet_Initial).
Definition FinSet_BraidedMonoidal : @BraidedMonoidal FinSet :=
  @Braided_op (FinSet^op) (@CC_BraidedMonoidal (FinSet^op) FinSet_Cocartesian FinSet_Initial).
Definition FinSet_SymmetricMonoidal : @SymmetricMonoidal FinSet :=
  @Symmetric_op (FinSet^op) (@CC_SymmetricMonoidal (FinSet^op) FinSet_Cocartesian FinSet_Initial).
Example FinSet_shared_monoidal :
  @braided_is_monoidal FinSet
    (@symmetric_is_braided FinSet FinSet_SymmetricMonoidal)
  = FinSet_Monoidal := eq_refl.

(** Position in a standard finite set, numbered from zero. *)
Definition finset_position {n} (i : Fin.t n) : nat := proj1_sig (Fin.to_nat i).
(** Transport along any equality of bounds preserves the position. *)
Lemma finset_transport_position {m n} (e : m = n) (i : Fin.t m) :
  proj1_sig (Fin.to_nat (match e in _ = q return Fin.t m -> Fin.t q with eq_refl => fun x => x end i)) = proj1_sig (Fin.to_nat i).
Proof. destruct e; reflexivity. Qed.
(** Splitting a sum agrees with the usual numerical offset. *)
Lemma finset_split_position {m n} (i : Fin.t (m + n)) :
  (match @fin_split m n i with
   | Datatypes.inl a => finset_position a
   | Datatypes.inr b => m + finset_position b
   end) = finset_position i.
Proof.
  rewrite <- (@fin_join_split m n i) at 2.
  destruct (@fin_split m n i) as [a|b]; simpl; unfold finset_position; now rewrite ?Fin.L_sanity, ?Fin.R_sanity.
Qed.

(** The canonical coproduct associator and unitors meet the stricter
    [StrictMonoidal] contract even when the bound equalities are opaque. *)
Program Definition FinSet_StrictMonoidal : @StrictMonoidal FinSet := {|
  strict_is_monoidal := FinSet_Monoidal;
  strict_assoc_obj := fun x y z => eq_sym (Nat.add_assoc x y z);
  strict_unit_left_obj := fun _ => eq_refl;
  strict_unit_right_obj := fun x => Nat.add_0_r x
|}.
Next Obligation.
  apply Fin.to_nat_inj.
  rewrite finset_transport_position.
  pose proof (@finset_split_position (X + Y) Z x) as Hx.
  destruct (@fin_split (X + Y) Z x) as [a|b] eqn:E; cbn in Hx.
  - pose proof (@finset_split_position X Y a) as Ha.
    destruct (@fin_split X Y a) as [a0|b0] eqn:Ea; cbn in Ha.
    + rewrite Fin.L_sanity. unfold finset_position in *; congruence.
    + rewrite Fin.R_sanity, Fin.L_sanity. unfold finset_position in *; congruence.
  - rewrite !Fin.R_sanity. unfold finset_position in *; rewrite Nat.add_assoc; exact Hx.
Qed.
Next Obligation.
  apply Fin.to_nat_inj; rewrite finset_transport_position.
  pose proof (@finset_split_position X 0 x) as Hx.
  destruct (@fin_split X 0 x) as [a|b] eqn:E; cbn in Hx.
  - exact Hx.
  - exact (Fin.case0
      (fun b => proj1_sig (Fin.to_nat (Fin.case0 (fun _ => Fin.t X) b)) =
                proj1_sig (Fin.to_nat x)) b).
Qed.


(** The two vocabularies agree on all morphisms, not only examples. *)
Lemma FinSet_tensor_is_cover {a b c d : nat} (f : Fin.t a -> Fin.t b) (g : Fin.t c -> Fin.t d) :
  (@bimap FinSet FinSet FinSet (@tensor FinSet FinSet_Monoidal) a b c d f g) ≈[FinSet] (@cover FinSet FinSet_Cocartesian a b c d f g).
Proof. intros i; reflexivity. Qed.
Lemma FinSet_braid_is_paws (a b : nat) :
  (@braid FinSet FinSet_BraidedMonoidal a b) ≈[FinSet] (@paws FinSet FinSet_Cocartesian a b).
Proof. intros i; reflexivity. Qed.

(** All exported instance paths choose the shared monoidal record. *)
#[export] Existing Instance FinSet_Monoidal.
#[export] Existing Instance FinSet_BraidedMonoidal.
#[export] Existing Instance FinSet_SymmetricMonoidal.
#[export] Existing Instance FinSet_StrictMonoidal.
