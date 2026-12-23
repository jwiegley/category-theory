Require Import Category.Lib.
Require Stdlib.Classes.Morphisms.
Require Stdlib.Classes.RelationClasses.
Require Import Category.Theory.Isomorphism.
Require Import Category.Functor.Bifunctor.
Require Import Category.Structure.Monoidal.
Require Import Category.Structure.Monoidal.Braided.
Require Import Category.Structure.Monoidal.Symmetric.
Require Import Category.Theory.Algebra.Comonoid.
Require Import Category.Theory.Algebra.CommutativeComonoid.
Require Import Category.Structure.Monoidal.Braided.Proofs.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Algebra.Rig.
Require Import Category.Instance.Sets.
Require Import Category.Instance.SignalFlow.
Require Import Category.Construction.PROP.
Require Import Category.Construction.PROP.Term.
Require Import Category.Construction.PROP.Instance.
Require Import Category.Functor.Structure.Monoidal.Braided.
Require Import Stdlib.Arith.PeanoNat.
Require Import Category.Construction.PROP.Presentation.
Require Import Category.Construction.PROP.Cast.
Require Import Category.Construction.PROP.TermEq.
Require Import Category.Construction.PROP.Naturality.
Require Import Category.Structure.Monoidal.Hypergraph.
Require Import Category.Structure.Monoidal.CopyDiscard.
Require Import Category.Structure.Monoidal.CopyDiscard.Deterministic.
Require Import Category.Theory.Algebra.Comonoid.Tensor.
Require Import Category.Construction.ColouredPROP.Supply.
Require Import Category.Instance.SignalFlow.Presentation.Equations.

(** * Products in the presented PROP

    Tensor the wire comonoid recursively, using the coherence lemmas
    from the coloured supply construction. All generators preserve it,
    so every term is deterministic. Fox then identifies tensor with
    categorical product, before any appeal to matrix faithfulness. *)
Local Open Scope nat_scope.
Section CopyWires.
Context (R : RigObject).
Local Abbreviation E := (SFSMT R).
Local Abbreviation C := (PresentedCat E).
Local Abbreviation M := (Presented_Monoidal E).
Local Abbreviation Sym := (Presented_Symmetric E).
#[local] Instance wire_symmetry : @SymmetricMonoidal C := Sym.
Local Abbreviation dup := (T_gen (SF_copy R)).
Local Abbreviation del := (T_gen (SF_discard R)).
Local Abbreviation w := (@T_id (SFSig R) 1).

Lemma braid01 : @T_braid (SFSig R) 0 1 ≈[C] w.
Proof.
  apply TEW_termeq. pose proof (@TE_braid_unit_left (SFSig R) 1) as H.
  rewrite (Eqdep_dec.UIP_dec Nat.eq_dec (Nat.add_0_r 1) eq_refl) in H. exact H.
Qed.

Lemma braid10 : @T_braid (SFSig R) 1 0 ≈[C] w.
Proof.
  apply TEW_termeq. pose proof (@TE_braid_unit_right (SFSig R) 1) as H.
  rewrite (Eqdep_dec.UIP_dec Nat.eq_dec (Nat.add_0_r 1) eq_refl) in H. exact H.
Qed.

Lemma wire_drop_right : TermEqW E (T_comp (T_tens w del) dup) w.
Proof.
  eapply TEW_trans.
  - apply TEW_comp; [apply TermEqW_refl|apply TEW_sym; apply TEW_ax; apply copy_swap].
  - eapply TEW_trans; [apply TEW_sym; apply TEW_termeq; apply TE_assoc|].
    eapply TEW_trans; [apply TEW_comp; [apply TEW_termeq; apply TE_braid_natural|apply TermEqW_refl]|].
    eapply TEW_trans; [apply TEW_termeq; apply TE_assoc|].
    eapply TEW_trans; [apply TEW_comp; [exact braid01|apply TEW_ax; apply copy_drop]|].
    apply TEW_termeq. apply TE_id_left.
Qed.

Definition wire_comonoid : @Comonoid C M 1.
Proof.
  refine (@Build_Comonoid C M 1 dup del _ _ _).
  - cbn. rewrite T_cast_id. apply TEW_sym. eapply TEW_trans.
    + apply TEW_comp; [apply TEW_termeq; apply TE_id_left|apply TermEqW_refl].
    + apply TEW_sym. apply TEW_ax. apply copy_assoc.
  - cbn. rewrite T_cast_id. apply TEW_ax. apply copy_drop.
  - cbn. rewrite T_cast_id. exact wire_drop_right.
Defined.

Definition wire_cc : @CommutativeComonoid C Sym 1 :=
  @Build_CommutativeComonoid C Sym 1 wire_comonoid
    (TEW_ax E _ _ (copy_swap R)).

Fixpoint bundle (n : nat) : @CommutativeComonoid C Sym n :=
  match n with
  | 0 => @CommutativeComonoid_Unit C Sym
  | S k => @CommutativeComonoid_Tensor C Sym 1 k wire_cc (bundle k)
  end.

Local Abbreviation d := (fun n => ccomon_delta (bundle n)).
Local Abbreviation e := (fun n => ccomon_epsilon (bundle n)).

Local Lemma left_id (x : nat) : to (@unit_left C M x) ≈[C] @id C x.
Proof. cbn. rewrite T_cast_id. apply TermEqW_refl. Qed.
Local Lemma assoc_id (x y : nat) :
  to (@tensor_assoc C M 1 x y) ≈[C] @id C (S (x+y)).
Proof. cbn. rewrite T_cast_id. apply TermEqW_refl. Qed.

Lemma bundle_tensor_delta (x y : nat) :
  d (x+y) ≈[C] canonical_tensor_delta (bundle x) (bundle y).
Proof.
  induction x as [|x IH].
  - pose proof (@tensor_delta_unit_l_raw C Sym y (d y)) as H.
    rewrite !left_id, bimap_id_id, id_left, id_right in H. symmetry. exact H.
  - pose proof (@tensor_delta_assoc_raw C Sym 1 x y dup (d x) (d y)) as H.
    rewrite !assoc_id, bimap_id_id, id_left, id_right in H.
    symmetry. etransitivity; [exact H|].
    unfold canonical_tensor_delta in IH. rewrite <- IH. reflexivity.
Qed.

Lemma bundle_tensor_epsilon (x y : nat) :
  e (x+y) ≈[C] canonical_tensor_epsilon (bundle x) (bundle y).
Proof.
  induction x as [|x IH].
  - unfold canonical_tensor_epsilon. rewrite left_id, id_left.
    symmetry. apply TEW_termeq. apply TE_tens_id0_left.
  - pose proof (@tensor_epsilon_assoc_raw C Sym 1 x y del (e x) (e y)) as H.
    rewrite assoc_id, id_right in H. symmetry. etransitivity; [exact H|].
    unfold canonical_tensor_epsilon in IH. rewrite <- IH. reflexivity.
Qed.

#[local] Instance SF_copy_discard : @CopyDiscard C Sym :=
  @Build_CopyDiscard C Sym bundle bundle_tensor_delta bundle_tensor_epsilon
    (Comonoid_Unit_delta) (Comonoid_Unit_epsilon).

#[local] Instance sf_equiv (m n : nat) : RelationClasses.Equivalence (@TermEqW E m n).
Proof.
  split; red; intros; [apply TermEqW_refl|now apply TEW_sym|eapply TEW_trans; eassumption].
Qed.
#[local] Instance sf_comp a b c :
  Morphisms.Proper (Morphisms.respectful (TermEqW E) (Morphisms.respectful (TermEqW E) (TermEqW E))) (@T_comp (SFSig R) a b c).
Proof. intros f g F u v G. now apply TEW_comp. Qed.
#[local] Instance sf_tens a b c k :
  Morphisms.Proper (Morphisms.respectful (TermEqW E) (Morphisms.respectful (TermEqW E) (TermEqW E))) (@T_tens (SFSig R) a b c k).
Proof. intros f g F u v G. now apply TEW_tens. Qed.

Local Lemma tens_id (m n : nat) :
  TermEqW E (T_tens (T_id m) (T_id n)) (T_id (m+n)).
Proof. apply TEW_termeq. apply TE_tens_id. Qed.
Local Lemma left_comp {m n} (f : Term (SFSig R) m n) :
  TermEqW E (T_comp (T_id n) f) f.
Proof. apply TEW_termeq. apply TE_id_left. Qed.

Lemma bundle_one_delta : d 1 ≈[C] dup.
Proof.
  cbn. repeat rewrite T_cast_id.
  assert (H : TermEqW E (T_braid 1 0) w) by exact braid10.
  rewrite H, !tens_id, !left_comp.
  apply TEW_termeq. pose proof (@TE_tens_id0_right (SFSig R) 1 2 dup) as F.
  rewrite (Eqdep_dec.UIP_dec Nat.eq_dec (Nat.add_0_r 1) eq_refl),
    (Eqdep_dec.UIP_dec Nat.eq_dec (Nat.add_0_r 2) eq_refl) in F. exact F.
Qed.

Lemma bundle_one_epsilon : e 1 ≈[C] del.
Proof.
  cbn. repeat rewrite T_cast_id. rewrite left_comp.
  apply TEW_termeq. pose proof (@TE_tens_id0_right (SFSig R) 1 0 del) as F.
  rewrite (Eqdep_dec.UIP_dec Nat.eq_dec (Nat.add_0_r 1) eq_refl),
    (Eqdep_dec.UIP_dec Nat.eq_dec (Nat.add_0_r 0) eq_refl) in F. exact F.
Qed.

Lemma bundle_two_delta : d 2 ≈[C]
    T_comp (T_tens w (T_tens (T_braid 1 1) w)) (T_tens dup dup).
Proof.
  etransitivity; [exact (bundle_tensor_delta 1 1)|].
  unfold canonical_tensor_delta.
  change (@mid_swap_inv C Sym 1 1 ∘[C] @bimap C C C (@tensor C M) 1 2 1 2 (d 1) (d 1)
    ≈[C] T_comp (T_tens w (T_tens (T_braid 1 1) w)) (T_tens dup dup)).
  rewrite bundle_one_delta. cbn. repeat rewrite T_cast_id.
  rewrite !tens_id, !left_comp. apply TEW_comp; [|apply TermEqW_refl].
  eapply TEW_trans; apply TEW_termeq; apply TE_id_right.
Qed.

Lemma bundle_two_epsilon : e 2 ≈[C] T_tens del del.
Proof.
  etransitivity; [exact (bundle_tensor_epsilon 1 1)|].
  change (to (@unit_left C M 0) ∘[C] @bimap C C C (@tensor C M) 1 0 1 0 (e 1) (e 1)
    ≈[C] T_tens del del).
  rewrite bundle_one_epsilon, left_id, id_left. reflexivity.
Qed.

Lemma bundle_zero_delta : d 0 ≈[C] T_id 0.
Proof. cbn. rewrite T_cast_id. apply TermEqW_refl. Qed.

Local Abbreviation det := (@deterministic C Sym SF_copy_discard).
Lemma wire_deterministic {m n} (g : SFSig R m n) : det (T_gen g).
Proof.
  destruct g.
  - split.
    + change (d 1 ∘[C] T_gen (SF_add R) ≈[C]
        T_tens (T_gen (SF_add R)) (T_gen (SF_add R)) ∘[C] d 2).
      rewrite bundle_one_delta, bundle_two_delta.
      eapply TEW_trans; [apply TEW_ax; apply copy_add|apply TEW_termeq; apply TE_assoc].
    + change (e 1 ∘[C] T_gen (SF_add R) ≈[C] e 2).
      rewrite bundle_one_epsilon, bundle_two_epsilon. apply TEW_ax. apply drop_add.
  - split.
    + change (d 1 ∘[C] T_gen (SF_zero R) ≈[C]
        T_tens (T_gen (SF_zero R)) (T_gen (SF_zero R)) ∘[C] d 0).
      rewrite bundle_one_delta, bundle_zero_delta. symmetry.
      eapply TEW_trans; [apply TEW_termeq; apply TE_id_right|].
      apply TEW_sym. apply TEW_ax. apply copy_zero.
    + change (e 1 ∘[C] T_gen (SF_zero R) ≈[C] e 0).
      rewrite bundle_one_epsilon. apply TEW_ax. apply drop_zero.
  - eapply deterministic_equiv; [exact bundle_one_delta|exact (@deterministic_copy C Sym SF_copy_discard 1)].
  - eapply deterministic_equiv; [exact bundle_one_epsilon|exact (@deterministic_discard C Sym SF_copy_discard 1)].
  - split.
    + change (d 1 ∘[C] T_gen (SF_amp R c) ≈[C]
        T_tens (T_gen (SF_amp R c)) (T_gen (SF_amp R c)) ∘[C] d 1).
      rewrite bundle_one_delta. apply TEW_ax. apply amp_copy.
    + change (e 1 ∘[C] T_gen (SF_amp R c) ≈[C] e 1).
      rewrite bundle_one_epsilon. apply TEW_ax. apply amp_drop.
Qed.

Theorem SF_deterministic {m n} (f : Term (SFSig R) m n) : det f.
Proof.
  induction f as [k|x y|x y z g G f F|a b c k f F g G|x y t].
  - exact (@deterministic_id C Sym SF_copy_discard k).
  - exact (@deterministic_braid C Sym SF_copy_discard x y).
  - exact (@deterministic_comp C Sym SF_copy_discard x y z g f G F).
  - exact (@deterministic_tensor C Sym SF_copy_discard a c b k f g F G).
  - apply wire_deterministic.
Qed.
End CopyWires.

Require Import Category.Structure.Monoidal.Semicartesian.
Require Import Category.Structure.Monoidal.Markov.
Require Import Category.Structure.Monoidal.Markov.Fox.
Require Import Category.Structure.Monoidal.Heunen_Vicary.Cartesian.
Require Import Category.Structure.Cartesian.

Section Products.
Context (R : RigObject).
Local Abbreviation C := (PresentedCat (SFSMT R)).
Local Abbreviation M := (Presented_Monoidal (SFSMT R)).
Local Abbreviation Sym := (Presented_Symmetric (SFSMT R)).
Local Existing Instance SF_copy_discard.

Lemma SF_terminal {x : nat} (f : x ~{C}~> 0) :
    f ≈[C] ccomon_epsilon (bundle R x).
Proof.
  pose proof (@discard_natural_on_deterministic C Sym (SF_copy_discard R)
     x 0 f (SF_deterministic R f)) as H.
  change (@id C 0 ∘[C] f ≈[C] ccomon_epsilon (bundle R x)) in H.
  rewrite id_left in H. exact H.
Qed.

Definition SF_affine : @SemicartesianMonoidal C M.
Proof.
  refine (@Build_SemicartesianMonoidal C M (fun x => ccomon_epsilon (bundle R x)) _).
  intros x f g. etransitivity; [apply SF_terminal|symmetry; apply SF_terminal].
Defined.

Definition SF_markov : @MarkovCategory C Sym :=
  @Build_MarkovCategory C Sym (SF_copy_discard R) SF_affine.

Definition SF_cartesian : @Cartesian C :=
  @CartesianMonoidal_Cartesian C
    (@all_deterministic_cartesian C Sym SF_markov (@SF_deterministic R)).
End Products.
