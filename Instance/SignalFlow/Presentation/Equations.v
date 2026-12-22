Require Import Category.Lib.
Require Import Category.Structure.Monoidal.
Require Import Category.Functor.Bifunctor.
Require Import Category.Theory.Algebra.CommutativeMonoid.
Require Import Category.Theory.Algebra.CommutativeComonoid.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Algebra.Rig.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Matr.
Require Import Category.Instance.Matr.PROP.
Require Import Category.Instance.SignalFlow.
Require Import Category.Construction.Quotient.
Require Import Category.Construction.PROP.
Require Import Category.Construction.PROP.Term.
Require Import Category.Construction.PROP.Instance.
Require Import Category.Construction.PROP.Interp.
Require Import Category.Construction.PROP.Universal.
Require Import Category.Construction.PROP.Functor.
Require Import Category.Functor.Structure.Monoidal.Strict.
Require Import Category.Construction.PROP.StrictPROP.
Require Import Category.Functor.Structure.Monoidal.Braided.
Require Import Stdlib.Arith.PeanoNat.
Require Import Category.Instance.SignalFlow.Semantics.
Require Import Category.Instance.Mat.Bimonoid.
Require Import Category.Theory.Algebra.Bimonoid.
Require Import Category.Construction.PROP.Presentation.
Require Import Category.Construction.PROP.Presentation.Universal.

(** * The matrix presentation (Seven Sketches, Theorem 5.60)

    The first three groups are the wire equations of [Bimonoid],
    written on raw terms as required by [EqSystem]. As in the printed
    display we include only the left (co)unit. The amplifier equations
    include parallel addition, not just sequential multiplication. *)
Local Open Scope nat_scope.
Section Equations.
Context (R : RigObject).
Local Abbreviation T := (Term (SFSig R)).
Local Abbreviation dup := (T_gen (SF_copy R)).
Local Abbreviation drop := (T_gen (SF_discard R)).
Local Abbreviation plus := (T_gen (SF_add R)).
Local Abbreviation zero := (T_gen (SF_zero R)).
Local Abbreviation amp := (fun a => T_gen (SF_amp R a)).
Local Abbreviation w := (@T_id (SFSig R) 1).
Local Abbreviation swap := (@T_braid (SFSig R) 1 1).
Local Notation "f ;; g" := (T_comp g f) (at level 60, right associativity).
Local Infix "+++" := T_tens (at level 50, left associativity).

Inductive E_R : forall m n, T m n → T m n → Prop :=
| copy_swap : E_R 1 2 (dup ;; swap) dup
| copy_assoc : E_R 1 3 (dup ;; dup +++ w) (dup ;; w +++ dup)
| copy_drop : E_R 1 1 (dup ;; drop +++ w) w
| add_swap : E_R 2 1 (swap ;; plus) plus
| add_assoc : E_R 3 1 (plus +++ w ;; plus) (w +++ plus ;; plus)
| add_zero : E_R 1 1 (zero +++ w ;; plus) w
| copy_add : E_R 2 2 (plus ;; dup)
    (dup +++ dup ;; w +++ (swap +++ w) ;; plus +++ plus)
| drop_add : E_R 2 0 (plus ;; drop) (drop +++ drop)
| copy_zero : E_R 0 2 (zero ;; dup) (zero +++ zero)
| drop_zero : E_R 0 0 (zero ;; drop) (T_id 0)
| amp_mul a b : E_R 1 1 (amp a ;; amp b) (amp (rig_mul R a b))
| amp_add a b : E_R 1 1 (dup ;; amp a +++ amp b ;; plus) (amp (rig_add R a b))
| amp_one : E_R 1 1 (amp (rig_one R)) w
| amp_zero : E_R 1 1 (amp (rig_zero R)) (drop ;; zero)
| amp_copy a : E_R 1 2 (amp a ;; dup) (dup ;; amp a +++ amp a)
| amp_plus a : E_R 2 1 (plus ;; amp a) (amp a +++ amp a ;; plus)
| amp_drop a : E_R 1 0 (amp a ;; drop) drop
| amp_unit a : E_R 0 1 (zero ;; amp a) zero.

Definition SFSMT : SMT := {| smt_sig := SFSig R; smt_eqs := E_R |}.
Definition SFPresented := PresentedPROP SFSMT.

#[local] Existing Instance Mat_HomEqProp.
#[local] Existing Instance Mat_ObjDecEq.

Local Lemma tensor_blocks {a b c d} (f : Matrix R a b) (g : Matrix R c d) :
  @prop_tensor_hom (Mat_PROP R) a b c d f g ≈[Mat_PROP R] direct_sum R f g.
Proof. apply prop_direct_sum. Qed.
Local Lemma crossing a b :
  prop_braid (Mat_PROP R) a b ≈[Mat_PROP R] Mat_braid R a b.
Proof. apply prop_Mat_braid. Qed.

Local Abbreviation C := (Mat R).
Local Ltac fin_cases i :=
  match type of i with
  | Fin.t 0 => inversion i
  | Fin.t (Datatypes.S _) => let k := fresh in
    apply (Fin.caseS' i); [|intro k; fin_cases k]
  end.

(** Rewrite the inner crossing under the outer block sum. *)
#[local] Instance ds_proper (a b c d : nat) :
  Proper (@equiv (a ~{Mat_PROP R}~> b) (@homset (Mat_PROP R) a b) ==>
          @equiv (c ~{Mat_PROP R}~> d) (@homset (Mat_PROP R) c d) ==>
          @equiv ((a+c) ~{Mat_PROP R}~> (b+d)) (@homset (Mat_PROP R) (a+c) (b+d)))
    (@direct_sum R a b c d).
Proof. intros f g E u v F. exact (@bimap_respects C C C (@tensor C (Mat_Monoidal R)) a b c d f g E u v F). Qed.

Lemma SF_sound_table : ESound SFSMT (Mat_PROP R) (signal_table R).
Proof.
  intros m n s t H. apply heq_elim. destruct H; apply heq_intro.
  all: cbn [interp]; repeat first [rewrite tensor_blocks | rewrite crossing].
  2-3,5-6,8-18: intros i j; cbn in i, j; fin_cases i; fin_cases j; cbn;
    repeat first [rewrite rig_mul_zero_l | rewrite rig_mul_zero_r |
      rewrite rig_mul_one_l | rewrite rig_mul_one_r |
      rewrite rig_add_zero_l | rewrite rig_add_zero_r]; reflexivity.
  - exact (@delta_cocommutative_of_ccomon _ _ _ (Mat_one_CommutativeComonoid R)).
  - exact (@mu_commutative_of_cmon _ _ _ (Mat_one_CommutativeMonoid R)).
  - pose proof (@bim_product _ _ _ (Mat_one_Bimonoid R)) as E.
    rewrite (Mat_middle R) in E. exact E.
Qed.

Definition SF_semantics : PROPFunctor SFPresented (Mat_PROP R) :=
  @PROPFunctor_of_Strict SFPresented (Mat_PROP R) _
    (PresentedInterp SFSMT (Mat_PROP R) (signal_table R) SF_sound_table)
    (fun _ => eq_refl)
    (PresentedInterp_Strict SFSMT (Mat_PROP R) (signal_table R) SF_sound_table).

Definition SF_symmetric :=
  PresentedInterp_SymmetricStrict SFSMT (Mat_PROP R) (signal_table R) SF_sound_table.

Theorem SF_soundness {m n} (s t : T m n) : TermEqW SFSMT s t →
  interp (Mat_PROP R) (SFSig R) (signal_table R) s ≈[Mat R]
  interp (Mat_PROP R) (SFSig R) (signal_table R) t.
Proof. exact (@fmap_respects SFPresented (Mat_PROP R) SF_semantics m n s t). Qed.
End Equations.
