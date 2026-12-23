Require Import Category.Lib.
Require Import Category.Lib.Setoid.Propositional.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Algebra.Rig.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Matr.
Require Import Category.Instance.Matr.PROP.
Require Import Category.Instance.SignalFlow.
Require Import Category.Construction.PROP.
Require Import Category.Construction.PROP.Term.
Require Import Category.Construction.PROP.Interp.
Require Import Category.Construction.PROP.Signature.
Require Import Category.Construction.PROP.Tietze.
Require Import Category.Instance.Mat.Underlying.
Require Import Category.Instance.Rel.Rig.
Require Import Category.Instance.SignalFlow.Semantics.
Require Import Category.Instance.Rel.Rig.Converse.
Require Import Category.Instance.SignalFlow.Behavior.
Require Import Category.Instance.Rel.Rig.Graph.
Require Import Category.Instance.Field.
Require Import Category.Instance.FdVect.
Require Import Category.Instance.Rng.

(** * Mixed behaviors (Seven Sketches, Exercises 5.82–5.84)

    All the displayed set equalities hold over a rig: testing against
    zero and quantifying over an input require no inverses. Over a
    field these sets are the familiar vector-space kernel and image.
    Even closure under scaling and addition works over a rig, with
    scalars on the left because vectors multiply matrices on the right.

    Use the underlying valuation on terms directly: this is the matrix
    of #844 without needing Leibniz equality on amplifier labels. *)
Section Solutions.
Context (R : RigObject).
Local Abbreviation V := (vectors R).
Local Abbreviation S := (SFSig R).
Local Abbreviation T := (Term (plus_sig R)).
Local Abbreviation C := (RelR R).
Local Abbreviation B := (behavior_plus R).
Local Abbreviation K := (carrier (rig_setoid R)).

Lemma row_matrix_agrees `{RigCarrierLeibniz R} {m n} (g : Term S m n) :
  row_matrix R g ≈[Mat R] signal_matrix R g.
Proof. reflexivity. Qed.

Definition embed {m n} (g : Term S m n) : T m n := T_map sig_inl g.

Fixpoint reverse {m n} (g : Term S m n) : T n m :=
  match g with
  | T_id k => T_id k
  | T_braid a b => T_braid b a
  | T_comp f h => T_comp (reverse h) (reverse f)
  | T_tens f h => T_tens (reverse f) (reverse h)
  | T_gen s => mirror R s
  end.

Lemma B_tensor {a b c d} (f : T a b) (g : T c d) :
  B (T_tens f g) ≈[C] parallel R (B f) (B g).
Proof.
  change (id ∘[C] parallel R (B f) (B g) ∘[C] id ≈[C] parallel R (B f) (B g)).
  rewrite id_left, id_right. reflexivity.
Qed.

Lemma B_braid (a b : nat) :
  B (T_braid a b) ≈[C] fmap[matrix_graph R] (Mat_braid R a b).
Proof.
  change (id ∘[C] fmap[matrix_graph R] (Mat_braid R a b) ∘[C] id ≈[C]
    fmap[matrix_graph R] (Mat_braid R a b)).
  rewrite id_left, id_right. reflexivity.
Qed.

Lemma B_comp {a b c} (f : T b c) (g : T a b) :
  B (T_comp f g) ≈[C] B f ∘[C] B g.
Proof. reflexivity. Qed.

Lemma B_embed {m n} (g : Term S m n) :
  B (embed g) ≈[C] graph R (act R (row_matrix R g)).
Proof.
  etransitivity; [exact (interp_copair_inl (forward R) (backward R) g)|].
  exact (forward_graph R g).
Qed.

Lemma converse_eq {m n} {P Q : RelHom R m n} :
  P ≈[C] Q → RelR_converse R P ≈[C] RelR_converse R Q.
Proof. intros E x y. exact (E y x). Qed.

Lemma braid_reverse (a b : nat) :
  B (T_braid b a) ≈[C] RelR_converse R (B (T_braid a b)).
Proof.
  etransitivity; [apply B_braid|]. symmetry.
  etransitivity; [exact (converse_eq (B_braid a b))|].
  intros x y. split; intro E; apply (vin R).
  - transitivity (action R (Mat_braid R b a) (action R (Mat_braid R a b) y)).
    + apply (proper_morphism (act R (Mat_braid R b a))). symmetry. apply (vout R), E.
    + exact (iso_from_to (@fobj_iso _ _ (Mat_Underlying R) _ _ (swap_iso R a b)) y).
  - transitivity (action R (Mat_braid R a b) (action R (Mat_braid R b a) x)).
    + apply (proper_morphism (act R (Mat_braid R a b))). symmetry. apply (vout R), E.
    + exact (iso_to_from (@fobj_iso _ _ (Mat_Underlying R) _ _ (swap_iso R a b)) x).
Qed.

Lemma B_reverse {m n} (g : Term S m n) :
  B (reverse g) ≈[C] RelR_converse R (B (embed g)).
Proof.
  induction g; cbn [reverse].
  - intros x y. split; intro E; apply (vin R); symmetry; apply (vout R), E.
  - apply braid_reverse.
  - rewrite B_comp, IHg1, IHg2. symmetry. apply RelR_contravariance.
  - etransitivity; [apply B_tensor|].
    etransitivity; [|symmetry; exact (converse_eq (B_tensor (embed g1) (embed g2)))].
    intros x y. cbn [parallel holds].
    rewrite (IHg1 (left R x) (left R y)), (IHg2 (right R x) (right R y)). reflexivity.
  - reflexivity.
Qed.

Definition solutions {m l n} (M : Matrix R m n) (N : Matrix R l n) : RelHom R m l.
Proof.
  refine (@Build_RelHom R m l (fun x y => veq R (action R M x) (action R N y)) _).
  intros x x' y y' E H P. apply (vin R).
  transitivity (action R M x); [symmetry; exact (proper_morphism (act R M) _ _ E)|].
  transitivity (action R N y); [apply (vout R), P|exact (proper_morphism (act R N) _ _ H)].
Defined.

Definition joint_image {m n p} (M : Matrix R m n) (N : Matrix R m p) : RelHom R n p.
Proof.
  refine (@Build_RelHom R n p (fun y z => ex (fun x : V m =>
    and (veq R (action R M x) y) (veq R (action R N x) z))) _).
  intros y y' z z' E H [x [P Q]]. exists x. split; apply (vin R).
  - transitivity y; [apply (vout R), P|exact E].
  - transitivity z; [apply (vout R), Q|exact H].
Defined.

Theorem exercise_5_82 {m l n} (g : Term S m n) (h : Term S l n) :
  B (T_comp (reverse h) (embed g)) ≈[C]
    solutions (row_matrix R g) (row_matrix R h).
Proof.
  rewrite B_comp, B_embed, B_reverse.
  etransitivity; [apply compose_respects; [exact (converse_eq (B_embed h))|reflexivity]|].
  intros x y. split.
  - intros [z [E H]]. apply (vin R). transitivity z; [apply (vout R), E|symmetry; apply (vout R), H].
  - intro E. exists (action R (row_matrix R h) y). split; [exact E|apply (vin R); reflexivity].
Qed.

Theorem exercise_5_83 {m n p} (g : Term S m n) (h : Term S m p) :
  B (T_comp (embed h) (reverse g)) ≈[C]
    joint_image (row_matrix R g) (row_matrix R h).
Proof.
  rewrite B_comp, B_embed, B_reverse.
  etransitivity; [apply compose_respects; [reflexivity|exact (converse_eq (B_embed g))]|].
  intros x y. split; intro H; exact H.
Qed.

(** The caps really are tensor powers of the mirrored icons. At
    arity zero the tensor power is the empty identity. *)
Fixpoint zeros (n : nat) : Term S 0 n :=
  match n with
  | 0 => T_id 0
  | Datatypes.S k => T_tens (T_gen (SF_zero R)) (zeros k)
  end.

Fixpoint discards (n : nat) : Term S n 0 :=
  match n with
  | 0 => T_id 0
  | Datatypes.S k => T_tens (T_gen (SF_discard R)) (discards k)
  end.

Definition kernel_relation {m n} (M : Matrix R m n) : RelHom R m 0.
Proof.
  refine (@Build_RelHom R m 0 (fun x _ => veq R (action R M x) (fun _ => rig_zero R)) _).
  intros x x' y y' E H P. apply (vin R).
  transitivity (action R M x); [symmetry; exact (proper_morphism (act R M) _ _ E)|apply (vout R), P].
Defined.

Definition image_relation {m n} (M : Matrix R m n) : RelHom R 0 n.
Proof.
  refine (@Build_RelHom R 0 n (fun _ y => ex (fun x : V m => veq R (action R M x) y)) _).
  intros x x' y y' E H [v P]. exists v. apply (vin R).
  transitivity y; [apply (vout R), P|exact H].
Defined.

Theorem exercise_5_84_kernel {m n} (g : Term S m n) :
  B (T_comp (reverse (zeros n)) (embed g)) ≈[C] kernel_relation (row_matrix R g).
Proof.
  etransitivity; [apply exercise_5_82|].
  intros x y. split; intro H; exact H.
Qed.

Theorem exercise_5_84_image {m n} (g : Term S m n) :
  B (T_comp (embed g) (reverse (discards m))) ≈[C] image_relation (row_matrix R g).
Proof.
  etransitivity; [apply exercise_5_83|].
  intros x y. split.
  - intros [v [_ H]]. exists v. exact H.
  - intros [v H]. exists v. split; [intro i; inversion i|exact H].
Qed.

Definition zero_row (n : nat) : V n := fun _ => rig_zero R.
Definition plus_row {n} (x y : V n) : V n := fun i => rig_add R (x i) (y i).
Definition scale_row {n} (a : K) (x : V n) : V n := fun i => rig_mul R a (x i).

Record LinearRel {m n} (P : RelHom R m n) : Prop := {
  linear_zero : P (zero_row m) (zero_row n);
  linear_plus : forall x y u v, P x y → P u v → P (plus_row x u) (plus_row y v);
  linear_scale : forall a x y, P x y → P (scale_row a x) (scale_row a y)
}.

Lemma graph_linear {m n} (M : Matrix R m n) : LinearRel (graph R (act R M)).
Proof.
  destruct (action_linear R M) as [[Z A] H].
  constructor.
  - apply (vin R). intro i. apply Z.
  - intros x y u v E F. apply (vin R). intro i.
    etransitivity; [exact (A x u i)|].
    exact (rig_add_respects R _ _ (vout R E i) _ _ (vout R F i)).
  - intros a x y E. apply (vin R). intro i.
    etransitivity; [exact (H a x i)|].
    exact (rig_mul_respects R _ _ (reflexivity a) _ _ (vout R E i)).
Qed.

Lemma converse_linear {m n} (P : RelHom R m n) :
  LinearRel P → LinearRel (RelR_converse R P).
Proof.
  intros [Z A H]. constructor.
  - exact Z.
  - intros x y u v E F. exact (A y x v u E F).
  - intros a x y E. exact (H a y x E).
Qed.

Lemma comp_linear {m n p} (Q : RelHom R n p) (P : RelHom R m n) :
  LinearRel Q → LinearRel P → LinearRel (Q ∘[C] P).
Proof.
  intros [Z A H] [W D G]. constructor.
  - exists (zero_row n). split; assumption.
  - intros x y u v [s [E F]] [t [I J]]. exists (plus_row s t).
    split; [apply D|apply A]; assumption.
  - intros a x y [s [E F]]. exists (scale_row a s).
    split; [apply G|apply H]; assumption.
Qed.

Lemma parallel_linear {a b c d} (P : RelHom R a b) (Q : RelHom R c d) :
  LinearRel P → LinearRel Q → LinearRel (parallel R P Q).
Proof.
  intros [Z A H] [W D G]. constructor.
  - split; assumption.
  - intros x y u v [E F] [I J]. split; [eapply A|eapply D]; eassumption.
  - intros r x y [E F]. split; [eapply H|eapply G]; eassumption.
Qed.

Lemma linear_equiv {m n} {P Q : RelHom R m n} :
  P ≈[C] Q → LinearRel Q → LinearRel P.
Proof.
  intros E [Z A H]. constructor.
  - apply E, Z.
  - intros x y u v F G. apply E, A; apply E; assumption.
  - intros a x y F. apply E, H, E, F.
Qed.

Theorem behavior_is_linear {m n} (t : T m n) : LinearRel (B t).
Proof.
  induction t.
  - refine (linear_equiv (symmetry (@fmap_id _ _ (matrix_graph R) n)) _).
    exact (graph_linear (@id (Mat R) n)).
  - refine (linear_equiv (B_braid m n) _). exact (graph_linear (Mat_braid R m n)).
  - exact (comp_linear _ _ IHt1 IHt2).
  - refine (linear_equiv (B_tensor t1 t2) _). exact (parallel_linear _ _ IHt1 IHt2).
  - destruct s as [g|g].
    + exact (graph_linear (signal_table R m n g)).
    + exact (converse_linear _ (graph_linear (signal_table R n m g))).
Qed.
End Solutions.

Theorem field_kernel_image (F : FieldObject) {m n} (g : Term (SFSig F) m n) :
  (behavior_plus F (T_comp (reverse F (zeros F n)) (embed F g)) ≈[RelR F]
    kernel_relation F (row_matrix F g)) *
  (behavior_plus F (T_comp (embed F g) (reverse F (discards F m))) ≈[RelR F]
    image_relation F (row_matrix F g)).
Proof. split; [apply exercise_5_84_kernel|apply exercise_5_84_image]. Qed.

Check (@exercise_5_82 Nat_Rig).
Check (@exercise_5_83 Nat_Rig).
Check (@field_kernel_image Q_Field).
Check (@behavior_is_linear Nat_Rig).
