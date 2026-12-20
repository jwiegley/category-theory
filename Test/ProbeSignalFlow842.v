Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Logic.Eqdep_dec.
Require Import Category.Lib.
Require Import Category.Lib.Setoid.Propositional.
Require Import Category.Instance.Sets.
Require Import Category.Theory.Algebra.Rig.
Require Import Category.Theory.Category.
Require Import Category.Construction.PROP.
Require Import Category.Construction.PROP.Signature.
Require Import Category.Construction.PROP.Term.
Require Import Category.Construction.PROP.TermEq.
Require Import Category.Construction.PROP.Free.
Require Import Category.Construction.PROP.Instance.
Require Import Category.Instance.SignalFlow.

Local Open Scope nat_scope.

(** #842: why [SFG] needs [RigCarrierLeibniz] even though [SFSig] does not.
    The second bit is a tag, invisible to the rig but visible to free syntax. *)
Local Definition same_bit (x y : bool * bool) : Prop := fst x = fst y.

Local Definition tagged_setoid : SetoidObject.
Proof.
  refine {| carrier := (bool * bool)%type;
            is_setoid := {| equiv := same_bit; setoid_equiv := _ |} |}.
  constructor; unfold same_bit; congruence.
Defined.

Local Definition tagged : RigObject.
Proof.
  refine {| rig_setoid := tagged_setoid;
            rig_zero := (false, false);
            rig_one := (true, false);
            rig_add := fun x y => (orb (fst x) (fst y), false);
            rig_mul := fun x y => (andb (fst x) (fst y), false);
            rig_prop := @PropEquiv_of_relation _ (is_setoid tagged_setoid)
              same_bit (fun _ _ h => h) (fun _ _ h => h) |}.
  1-2: intros x y h z w k; cbn in *; unfold same_bit in *; cbn; now rewrite h, k.
  all: repeat intros [[|] ?]; reflexivity.
Defined.

Local Definition x : carrier (rig_setoid tagged) := (false, false).
Local Definition y : carrier (rig_setoid tagged) := (false, true).
Example tagged_related : x ≈ y := eq_refl.

Example tagged_not_leibniz : RigCarrierLeibniz tagged -> False.
Proof.
  intro H. pose proof (@rig_equiv_eq tagged H x y tagged_related). discriminate.
Qed.

(** The standard boolean rig inhabits the class; the tagged rig above
    cannot. *)
Example bool_graph : PROP := SFG Bool_Rig.
Example bool_amplifier := sf_amp Bool_Rig (rig_zero Bool_Rig).

(** Every free equation preserves occurrence of a label satisfying [p].
    Transport of the input or output arity cannot change that observation. *)
Section Occurrence.
Context {S : Signature} (p : forall m n, S m n -> Prop).

Local Fixpoint occurs {m n} (t : Term S m n) : Prop :=
  match t with
  | T_id _ | T_braid _ _ => False
  | T_gen g => p _ _ g
  | T_comp f g | T_tens f g => or (occurs f) (occurs g)
  end.

Local Lemma occurs_dom {m m' n} (e : m = m') (t : Term S m n) :
  occurs (eq_rect m (fun k => Term S k n) t m' e) = occurs t.
Proof. destruct e; reflexivity. Qed.

Local Lemma occurs_cod {m n n'} (e : n = n') (t : Term S m n) :
  occurs (eq_rect n (fun k => Term S m k) t n' e) = occurs t.
Proof. destruct e; reflexivity. Qed.

Local Lemma occurs_TermEq {m n} {s t : Term S m n} (h : TermEq S s t) :
  occurs s <-> occurs t.
Proof.
  induction h; unfold eq_rect_r; cbn [occurs];
    repeat first [rewrite occurs_dom | rewrite occurs_cod | progress cbn [occurs]];
    tauto.
Qed.
End Occurrence.

(** Pack the arities so that the occurrence predicate can compare labels
    at any arity. Only the arities need decidable equality, not the labels. *)
Local Definition pack {S : Signature} m n (g : S m n) :=
  existT (fun i => { j : nat & S i j }) m (existT (S m) n g).

Lemma raw_generator_reflects {S : Signature} {m n} (g h : S m n) :
  T_gen g ≈ T_gen h -> g = h.
Proof.
  intro H.
  apply (inj_pair2_eq_dec _ Nat.eq_dec (S m) n).
  apply (inj_pair2_eq_dec _ Nat.eq_dec (fun i => { j : nat & S i j }) m).
  exact (proj1 (occurs_TermEq (fun i j z => pack m n g = pack i j z) H) eq_refl).
Qed.

(** Different generator families already have different arity pairs. Only
    amplifiers can have distinct labels at a common arity. *)
Local Definition raw_amp (R : RigObject) (a : carrier (rig_setoid R)) :
  1 ~{FreePROP (SFSig R)}~> 1 := T_gen (@SF_amp R a).

Lemma raw_amp_reflects (R : RigObject) (a b : carrier (rig_setoid R)) :
  raw_amp R a ≈ raw_amp R b -> a = b.
Proof.
  intro H. apply (raw_generator_reflects (SF_amp R a) (SF_amp R b)) in H.
  now injection H.
Qed.

Example tagged_raw_amp_distinct : raw_amp tagged x ≈ raw_amp tagged y -> False.
Proof. intro H. pose proof (raw_amp_reflects tagged x y H). discriminate. Qed.

Lemma raw_amp_proper_requires_leibniz (R : RigObject) :
  Proper (equiv ==> equiv) (raw_amp R) -> RigCarrierLeibniz R.
Proof.
  intro H. constructor. intros a b Hab. exact (raw_amp_reflects R a b (H a b Hab)).
Qed.

Example tagged_raw_amp_not_proper :
  Proper (equiv ==> equiv) (raw_amp tagged) -> False.
Proof. intro H. exact (tagged_not_leibniz (raw_amp_proper_requires_leibniz tagged H)). Qed.


Example natural_graph : PROP := SFG Nat_Rig.
Example natural_literal_free : SFG Nat_Rig = FreePROP (SFSig Nat_Rig) := eq_refl.
Example no_three_three : SFSig Nat_Rig 3 3 -> False := @sf_arity_empty Nat_Rig 3 3 eq_refl.
Example bool_amp_at_one : 1 ~{SFG Bool_Rig}~> 1 := sf_amp Bool_Rig true.
Example natural_pairwise := sf_generators_pairwise Nat_Rig 0.
