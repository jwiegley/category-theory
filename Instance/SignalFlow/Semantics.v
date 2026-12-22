Require Import Category.Lib.
Require Import Category.Lib.Setoid.Propositional.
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

(** * Signal-flow semantics (Seven Sketches, table 5.52 and Theorem 5.53)

    The valuation is defined for any rig. For the named free PROP we
    retain #842's [RigCarrierLeibniz] assumption on amplifier labels.
    A matrix m → n acts on row vectors. In particular the two empty
    matrices have opposite shapes. Uniqueness is pointwise on terms
    among symmetry-preserving extensions, as in [interp_unique]; the
    two laws of [PROPFunctor] alone do not specify images of braids. *)
Section SignalSemantics.
Context (R : RigObject).

#[local] Instance Mat_HomEqProp : HomEqProp (Mat_PROP R) :=
  Build_HomEqProp (Mat_PROP R)
    (fun m n f g => forall i j, @pequiv _ _ (rig_prop R) (f i j) (g i j))
    (fun m n f g h i j => pequiv_from _ _ (h i j))
    (fun m n f g h i j => pequiv_to _ _ (h i j)).
#[local] Instance Mat_ObjDecEq : ObjDecEq (Mat_PROP R) := Nat.eq_dec.

Definition signal_table : Valuation (Mat_PROP R) (SFSig R) :=
  fun m n g => match g in SFSig _ a b return Matrix R a b with
  | SF_add _ => fun _ _ => rig_one R
  | SF_zero _ => fun i => Fin.case0 (fun _ => Fin.t 1 → carrier (rig_setoid R)) i
  | SF_copy _ => fun _ _ => rig_one R
  | SF_discard _ => fun _ j => Fin.case0 (fun _ => carrier (rig_setoid R)) j
  | SF_amp _ r => fun _ _ => r
  end.

Definition matrix_shape {m n : nat} (_ : Matrix R m n) := (m,n).
Example empty_shapes_distinct :
  matrix_shape (signal_table 0%nat 1%nat (SF_zero R)) <>
  matrix_shape (signal_table 1%nat 0%nat (SF_discard R)).
Proof. discriminate. Qed.

Context `{L : RigCarrierLeibniz R}.
Definition SFG_semantics : PROPFunctor (SFG R) (Mat_PROP R) :=
  PROPFunctor_of_InterpF (SFSig R) (Mat_PROP R) signal_table.

Definition SFG_semantics_symmetric :
  @SymmetricMonoidalFunctor (SFG R) (Mat_PROP R) (@prop_symmetric (SFG R))
    (@prop_symmetric (Mat_PROP R)) SFG_semantics :=
  InterpF_Symmetric (SFSig R) (Mat_PROP R) signal_table.

Definition signal_matrix {m n : nat} (t : Term (SFSig R) m n) : Matrix R m n :=
  @fmap (SFG R) (Mat_PROP R) SFG_semantics m n t.

Theorem signal_generator m n (g : SFSig R m n) :
  signal_matrix (T_gen g) ≈[Mat R] signal_table m n g.
Proof. reflexivity. Qed.

(** The symmetry condition for the canonical comparison constructed
    by [pf_strict] also holds for this very extension. *)
Lemma signal_symmetric_strict :
  SymmetricStrict (SFSig R) (Mat_PROP R) SFG_semantics (pf_strict SFG_semantics).
Proof.
  intros m n.
  pose proof (InterpF_SymmetricStrict (SFSig R) (Mat_PROP R) signal_table m n) as E.
  cbn in E |- *.
  rewrite (id_cast_irr (pf_ap_path SFG_semantics m n) (@prop_tensor_plus (Mat_PROP R) m n)),
    (id_cast_irr (pf_ap_path SFG_semantics n m) (@prop_tensor_plus (Mat_PROP R) n m)).
  exact E.
Qed.

Definition extends_signal_table (G : PROPFunctor (SFG R) (Mat_PROP R)) : Type :=
  SymmetricStrict (SFSig R) (Mat_PROP R) G (pf_strict G) *
  (forall m n (g : SFSig R m n),
    fmap[G] (T_gen g) ≈ hom_cast (eq_sym (@pf_obj _ _ G m))
      (eq_sym (@pf_obj _ _ G n)) (signal_table m n g)).

Theorem SFG_semantics_unique (G : PROPFunctor (SFG R) (Mat_PROP R))
    (ext : extends_signal_table G) m n (t : Term (SFSig R) m n) :
  fmap[G] t ≈ hom_cast (eq_sym (@pf_obj _ _ G m)) (eq_sym (@pf_obj _ _ G n))
    (signal_matrix t).
Proof.
  exact (interp_unique (SFSig R) (Mat_PROP R) signal_table G (pf_strict G)
    (fst ext) (@pf_obj _ _ G) (snd ext) m n t).
Qed.

(** Theorem 5.53: an extension, with uniqueness on every term after
    aligning the competitor's endpoints. *)
Definition theorem_5_53 :
  {S : PROPFunctor (SFG R) (Mat_PROP R) & extends_signal_table S *
    (forall G : PROPFunctor (SFG R) (Mat_PROP R), extends_signal_table G →
      forall m n (t : Term (SFSig R) m n),
      hom_cast (@pf_obj _ _ G m) (@pf_obj _ _ G n) (fmap[G] t) ≈
      hom_cast (@pf_obj _ _ S m) (@pf_obj _ _ S n) (fmap[S] t))}.
Proof.
  exists SFG_semantics. split.
  - split; [exact signal_symmetric_strict | exact signal_generator].
  - intros G ext m n t. rewrite (SFG_semantics_unique G ext m n t), hom_cast_roundtrip.
    reflexivity.
Defined.

Lemma signal_id (m : nat) : signal_matrix (T_id m) ≈[Mat R] @id (Mat R) m.
Proof. reflexivity. Qed.
Lemma signal_comp {a b c} (f : Term (SFSig R) a b) (g : Term (SFSig R) b c) :
  signal_matrix (T_comp g f) ≈[Mat R] signal_matrix g ∘[Mat R] signal_matrix f.
Proof. reflexivity. Qed.
Lemma signal_tensor {a b c d} (f : Term (SFSig R) a b) (g : Term (SFSig R) c d) :
  signal_matrix (T_tens f g) ≈[Mat R] direct_sum R (signal_matrix f) (signal_matrix g).
Proof. apply prop_direct_sum. Qed.
Lemma signal_braid (m n : nat) :
  signal_matrix (T_braid m n) ≈[Mat R] Mat_braid R m n.
Proof. apply prop_Mat_braid. Qed.
End SignalSemantics.
