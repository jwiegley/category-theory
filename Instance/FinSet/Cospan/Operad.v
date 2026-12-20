Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Lists.List.
Require Import Stdlib.Vectors.Fin.
Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Multicategory.
Require Import Category.Theory.Multicategory.Representable.
Require Import Category.Structure.Monoidal.
Require Import Category.Structure.Cocartesian.
Require Import Category.Structure.Initial.
Require Import Category.Structure.Pushout.
Require Import Category.Construction.Cospan.Category.
Require Import Category.Construction.Cospan.Hypergraph.
Require Import Category.Construction.Cospan.Symmetric.
Require Import Category.Instance.FinSet.
Require Import Category.Instance.FinSet.Pushout.

Import ListNotations.
Local Open Scope nat_scope.

(** * The many-coloured operad of finite cospans *)

(* Fong and Spivak, Seven Sketches in Compositionality, Example 6.94 and
   Exercise 6.96 (printed pp. 215–216, arXiv:1803.05316v3): a type is a
   natural number, and an operation (a₁,…,aₙ;b) is a cospan from the sum
   of the inputs to b.  Substitution glues cospans by pushout; it is the
   nesting of wiring diagrams.  The finite cospan data below discharge the
   graphical parts of the exercise directly: the library has no separate
   wiring-diagram syntax and none is needed to specify its ports and wires.

   [CospanOperad] is a many-coloured operad in the book's terminology,
   represented here by [Multicategory] (not the one-object [Operad] of
   Theory/Multicategory/Operad.v).  Its laws come from the representable
   construction, including that construction's witness-indexed symmetric
   action; symmetric-group descent is not an additional field of the class.

   The tensor fold is right-associated and ends in 0.  In particular the
   singleton source is [a + 0], so its unit is the right-unitor cospan,
   not literally the identity on [a].  [CospanOperad_identity] identifies
   it with the identity cospan after the canonical unitor. *)

(** The cospan category is formed at the finite-set skeleton.  This
    concrete term also checks that its universe constraints are consistent. *)
Definition FinSetCospan := @CospanCat FinSet FinSet_HasPushouts.

Definition FinSetCospan_Symmetric :=
  @Cospan_SymmetricMonoidal FinSet FinSet_Cocartesian FinSet_Initial
    FinSet_HasPushouts.

(** Decidability of equality of naturals supplies list UIP axiom-free. *)
Definition CospanOperad :=
  @Fold_Multicategory FinSetCospan FinSetCospan_Symmetric nat
    (fun n => n) (list_uip_of_dec Nat.eq_dec).

(** The four clauses in the book's vocabulary. *)
Lemma CospanOperad_types : @mobj CospanOperad = nat.
Proof. reflexivity. Qed.

Definition FinCospanOperation (xs : list nat) (b : nat) : Type :=
  @CospanArrow FinSet (fold_right Nat.add 0 xs) b.

Lemma CospanOperad_operations (xs : list nat) (b : nat) :
  @mhom CospanOperad xs b = FinCospanOperation xs b.
Proof. reflexivity. Qed.

(** A single-slot composite is the outer cospan composed, by pushout,
    with the inner cospan tensored into that slot and the fold coherence.
    This is precisely nesting, including the other input ports. *)
Lemma CospanOperad_substitution (pre post args : list nat) (b c : nat)
  (f : @mhom CospanOperad (pre ++ b :: post) c)
  (g : @mhom CospanOperad args b) :
  @mcomp CospanOperad pre post args b c f g ≈
  @cospan_compose FinSet FinSet_HasPushouts _ _ _ f
    (@msplice FinSetCospan _ nat (fun n => n) pre post args b g).
Proof. reflexivity. Qed.

Lemma CospanOperad_identity_unitor (a : nat) :
  @mid CospanOperad a ≈
  @cospan_unit_right FinSet FinSet_Cocartesian FinSet_Initial a.
Proof. reflexivity. Qed.

(** Removing that singleton-fold coherence yields the literal identity
    cospan up to the cospan hom-setoid, with no object-equality cast. *)
Lemma CospanOperad_identity (a : nat) :
  @cospan_equiv FinSet a a
    (@cospan_compose FinSet FinSet_HasPushouts a (a + 0)%nat a
       (@mid CospanOperad a) (from (@unit_right FinSetCospan _ a)))
    (@cospan_id FinSet a).
Proof.
  exact (@iso_to_from FinSetCospan _ _ (@unit_right FinSetCospan _ a)).
Qed.

(** Exercise 6.96.  All ports and apex elements are numbered from left to
    right starting at zero.  Repeated entries name the same wire. *)
Definition ex696_zero : Fin.t 3 := Fin.F1.
Definition ex696_one : Fin.t 3 := Fin.FS Fin.F1.
Definition ex696_two : Fin.t 3 := Fin.FS (Fin.FS Fin.F1).
Definition ex696_pos {n} (i : Fin.t n) : nat := proj1_sig (Fin.to_nat i).

(** [f : (2,2;2)]: inputs [0,1,1,2], outputs [0,2]. *)
Definition ex696_f_in (i : Fin.t 4) : Fin.t 3 :=
  match ex696_pos i with
  | 0 => ex696_zero | 1 => ex696_one | 2 => ex696_one | _ => ex696_two
  end.
Definition ex696_f_out (i : Fin.t 2) : Fin.t 3 :=
  match ex696_pos i with 0 => ex696_zero | _ => ex696_two end.
Definition ex696_f : @mhom CospanOperad [2;2] 2 :=
  @Build_CospanArrow FinSet 4 2 3 ex696_f_in ex696_f_out.

(** [g : (2,2,2;0)]: inputs [1,0,0,2,2,1], output empty. *)
Definition ex696_g_in (i : Fin.t 6) : Fin.t 3 :=
  match ex696_pos i with
  | 0 => ex696_one | 1 => ex696_zero | 2 => ex696_zero
  | 3 => ex696_two | 4 => ex696_two | _ => ex696_one
  end.
Definition ex696_g_out : Fin.t 0 -> Fin.t 3 :=
  fun z => Fin.case0 (fun _ => Fin.t 3) z.
Definition ex696_g : @mhom CospanOperad [2;2;2] 0 :=
  @Build_CospanArrow FinSet 6 0 3 ex696_g_in ex696_g_out.

(** [g ◦₁ f]: the source arity is calculated by the same zipper
    expression as [mcomp], so it can be computed independently of the
    pushout apex. *)
Definition ex696_result_inputs : list nat := [] ++ [2;2] ++ [2;2].
Definition ex696_substitution : @mhom CospanOperad ex696_result_inputs 0 :=
  @mcomp CospanOperad [] [2;2] [2;2] 2 0 ex696_g ex696_f.

Example ex696_result_arity : ex696_result_inputs = [2;2;2;2].
Proof. reflexivity. Qed.

Lemma ex696_nesting :
  ex696_substitution ≈
  @cospan_compose FinSet FinSet_HasPushouts _ _ _ ex696_g
    (@msplice FinSetCospan _ nat (fun n => n) [] [2;2] [2;2] 2 ex696_f).
Proof. apply CospanOperad_substitution. Qed.

(** The explicit pushout of the two points of [f]'s output against the
    first input box of [g].  Its remaining inputs are, in order, the two
    input boxes of [f] followed by the last two input boxes of [g]. *)
Definition ex696_g_first (i : Fin.t 2) : Fin.t 3 :=
  ex696_g_in (Fin.L 4 i).
Definition ex696_pushout :=
  @pushout FinSet FinSet_HasPushouts 2 3 3 ex696_f_out ex696_g_first.
Definition ex696_direct_in (i : Fin.t 8) :
    Fin.t (@pushout_apex FinSet _ _ _ _ _ ex696_pushout) :=
  match @fin_split 4 4 i with
  | Datatypes.inl j =>
      (@pushout_in1 FinSet _ _ _ _ _ ex696_pushout) (ex696_f_in j)
  | Datatypes.inr j =>
      (@pushout_in2 FinSet _ _ _ _ _ ex696_pushout)
        (ex696_g_in (Fin.R 2 j))
  end.
Definition ex696_direct : @CospanArrow FinSet 8 0 :=
  @Build_CospanArrow FinSet 8 0 (@pushout_apex FinSet _ _ _ _ _ ex696_pushout)
    ex696_direct_in (fun z => Fin.case0 _ z).

(** The nested fold coherence can be removed symbolically.  Directly
    normalizing the iterated cospan pushouts duplicates large computations;
    instead the next lemmas lift the underlying finite-set associators and
    unitor, then check that their composite preserves the eight port numbers.
    This is a proof about the actual [mcomp], not a replacement operation. *)
Definition ex696_fold_coherence :=
  @tfold_app_to FinSetCospan _ nat (fun n => n) [2;2] [2;2].
Definition ex696_fold_h0 : Fin.t 4 -> Fin.t (0+4)%nat :=
  from (@coprod_zero_l FinSet FinSet_Cocartesian FinSet_Initial 4).
Definition ex696_fold_h1 : Fin.t 6 -> Fin.t ((2+0)+4)%nat :=
  @compose FinSet _ _ _
    (from (@coprod_assoc FinSet FinSet_Cocartesian 2 0 4))
    (@cover FinSet FinSet_Cocartesian 2 2 4 (0+4)%nat
      (@id FinSet 2) ex696_fold_h0).
Definition ex696_fold_h2 : Fin.t 8 -> Fin.t ((2+(2+0))+4)%nat :=
  @compose FinSet _ _ _
    (from (@coprod_assoc FinSet FinSet_Cocartesian 2 (2+0)%nat 4))
    (@cover FinSet FinSet_Cocartesian 2 2 6 ((2+0)+4)%nat
      (@id FinSet 2) ex696_fold_h1).

Lemma ex696_fold_as_mor :
  @cospan_equiv FinSet 8 8 ex696_fold_coherence
    (@mor_as_cospan FinSet 8 8 ex696_fold_h2).
Proof.
  unfold ex696_fold_coherence, ex696_fold_h2, ex696_fold_h1, ex696_fold_h0;
    cbn [tfold_app_to].
  eapply cospan_equiv_trans.
  2: apply mor_as_cospan_compose.
  apply cospan_compose_respects_aux.
  - eapply cospan_equiv_trans.
    2: apply cospan_tensor_mor_as_cospan.
    apply cospan_tensor_respects.
    + apply cospan_equiv_sym, mor_as_cospan_id.
    + eapply cospan_equiv_trans.
      2: apply mor_as_cospan_compose.
      apply cospan_compose_respects_aux.
      * eapply cospan_equiv_trans.
        2: apply cospan_tensor_mor_as_cospan.
        apply cospan_tensor_respects.
        -- apply cospan_equiv_sym, mor_as_cospan_id.
        -- apply cospan_equiv_refl.
      * apply cospan_equiv_refl.
  - apply cospan_equiv_refl.
Qed.

Lemma ex696_fold_h2_id : forall i, ex696_fold_h2 i = i.
Proof.
  assert (H : forallb (fun i => fin_eqb (ex696_fold_h2 i) i)
                (all_fin 8) = true).
  { vm_compute; reflexivity. }
  intro i; apply fin_eqb_eq.
  exact (proj1 (@forallb_forall _ (fun j => fin_eqb (ex696_fold_h2 j) j)
                  (all_fin 8)) H i (@In_all_fin 8 i)).
Qed.

Lemma ex696_fold_identity :
  @cospan_equiv FinSet 8 8 ex696_fold_coherence (@cospan_id FinSet 8).
Proof.
  eapply cospan_equiv_trans; [exact ex696_fold_as_mor|].
  eapply cospan_equiv_trans; [|apply mor_as_cospan_id].
  apply mor_as_cospan_proper; exact ex696_fold_h2_id.
Qed.

Definition ex696_reduced :=
  @cospan_compose FinSet FinSet_HasPushouts 8 6 0 ex696_g
    (@cospan_tensor FinSet FinSet_Cocartesian 4 2 4 4 ex696_f
      (@cospan_id FinSet 4)).

Lemma ex696_substitution_reduced :
  @cospan_equiv FinSet 8 0 ex696_substitution ex696_reduced.
Proof.
  unfold ex696_substitution, ex696_reduced; cbn [mcomp Fold_Multicategory msplice].
  apply cospan_compose_respects_aux.
  - eapply cospan_equiv_trans.
    + apply cospan_compose_respects_aux.
      * exact ex696_fold_identity.
      * apply cospan_equiv_refl.
    + apply cospan_id_right.
  - apply cospan_equiv_refl.
Qed.

(** Both finite pushouts choose the same four representatives.  Comparing
    every input port proves that the actual multicategory substitution is
    the displayed direct pushout, up to cospan isomorphism. *)
Lemma ex696_reduced_direct :
  @cospan_equiv FinSet 8 0 ex696_reduced ex696_direct.
Proof.
  exists (@iso_id FinSet 4).
  split.
  - change (forall i : Fin.t 8,
      @cospan_in1 FinSet _ _ ex696_reduced i =
      @cospan_in1 FinSet _ _ ex696_direct i).
    assert (H : forallb
      (fun i => fin_eqb (@cospan_in1 FinSet _ _ ex696_reduced i)
                        (@cospan_in1 FinSet _ _ ex696_direct i))
      (all_fin 8) = true).
    { vm_compute; reflexivity. }
    intro i; apply fin_eqb_eq.
    exact (proj1 (@forallb_forall _ _ (all_fin 8)) H i (@In_all_fin 8 i)).
  - change (forall i : Fin.t 0,
      @cospan_in2 FinSet _ _ ex696_reduced i =
      @cospan_in2 FinSet _ _ ex696_direct i).
    intro i; exact (Fin.case0
      (fun i => @cospan_in2 FinSet _ _ ex696_reduced i =
                @cospan_in2 FinSet _ _ ex696_direct i) i).
Qed.

Theorem ex696_substitution_direct :
  @cospan_equiv FinSet 8 0 ex696_substitution ex696_direct.
Proof.
  eapply cospan_equiv_trans;
    [apply ex696_substitution_reduced | apply ex696_reduced_direct].
Qed.
