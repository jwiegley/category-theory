Require Import Category.Lib.
Require Import Category.Lib.Setoid.Propositional.
Require Import Category.Instance.Sets.
Require Import Category.Theory.Algebra.Rig.
Require Import Stdlib.Lists.List.
Require Import Stdlib.ZArith.ZArith.
Import ListNotations.

(** * Finite formal operators (Seven Sketches, Example 5.44 and §5.4.3)

    A sparse row lists exponent/coefficient pairs, allowing repeated
    exponents and explicit zeros. Convolution distributes over those
    finite lists. Unlike the term models in Instance/Rng, the base
    need not have negation. Equality tests all weighted sums; below
    we prove that testing each coefficient alone suffices. *)
Section Sparse.
Context (R : RigObject) (E : Set).
Local Abbreviation K := (carrier (rig_setoid R)).
Local Abbreviation add := (rig_add R).
Local Abbreviation mul := (rig_mul R).
Local Abbreviation zero := (rig_zero R).
Local Abbreviation one := (rig_one R).
Definition sparse := list (E * K)%type.

Fixpoint weigh (p : sparse) (w : E → K) : K :=
  match p with
  | [] => zero
  | (i,a) :: q => add (mul a (w i)) (weigh q w)
  end.

Definition same (p q : sparse) := forall w, weigh p w ≈ weigh q w.

Lemma weigh_ext (p : sparse) (w v : E → K) :
  (forall i, w i ≈ v i) → weigh p w ≈ weigh p v.
Proof.
  intro H. induction p as [|[i a] p IH]; cbn [weigh]; [reflexivity|].
  rewrite (H i), IH. reflexivity.
Qed.

Lemma weigh_app (p q : sparse) w :
  weigh (p ++ q) w ≈ add (weigh p w) (weigh q w).
Proof.
  induction p as [|[i a] p IH]; cbn [app weigh].
  - symmetry. apply rig_add_zero_l.
  - rewrite IH, rig_add_assoc. reflexivity.
Qed.

Lemma add_zero (x : K) : add x zero ≈ x.
Proof. rewrite rig_add_comm, rig_add_zero_l. reflexivity. Qed.

Lemma weigh_add (p : sparse) (u v : E → K) :
  weigh p (fun i => add (u i) (v i)) ≈ add (weigh p u) (weigh p v).
Proof.
  induction p as [|[i a] p IH]; cbn [weigh].
  - symmetry. apply add_zero.
  - rewrite IH, rig_distr_l, !rig_add_assoc.
    rewrite <- (rig_add_assoc R (mul a (v i)) _ _),
      (rig_add_comm R (mul a (v i)) (weigh p u)), rig_add_assoc. reflexivity.
Qed.

Lemma weigh_zero (p : sparse) : weigh p (fun _ => zero) ≈ zero.
Proof.
  induction p as [|[i a] p IH]; cbn [weigh]; [reflexivity|].
  rewrite rig_mul_zero_r, rig_add_zero_l. exact IH.
Qed.

Lemma weigh_scale (p : sparse) (w : E → K) (a : K) :
  weigh p (fun i => mul (w i) a) ≈ mul (weigh p w) a.
Proof.
  induction p as [|[i b] p IH]; cbn [weigh].
  - symmetry. apply rig_mul_zero_l.
  - rewrite IH, rig_distr_r, rig_mul_assoc. reflexivity.
Qed.

Context (dec : forall i j : E, {i = j} + {i <> j}).
Definition point (i j : E) := if dec j i then one else zero.
Definition coefficient (p : sparse) (i : E) := weigh p (point i).

Lemma mask (p : sparse) (i : E) (w : E → K) :
  weigh p w ≈ add (mul (coefficient p i) (w i))
    (weigh p (fun j => if dec j i then zero else w j)).
Proof.
  unfold coefficient. rewrite <- weigh_scale, <- weigh_add. apply weigh_ext.
  intro j. unfold point. destruct (dec j i) as [->|H].
  - rewrite rig_mul_one_l, add_zero. reflexivity.
  - rewrite rig_mul_zero_l, rig_add_zero_l. reflexivity.
Qed.

Lemma outside (p : sparse) (w : E → K) :
  (forall i a, List.In (i,a) p → w i ≈ zero) → weigh p w ≈ zero.
Proof.
  induction p as [|[i a] p IH]; intro H; cbn [weigh]; [reflexivity|].
  rewrite (H i a (or_introl eq_refl)), rig_mul_zero_r, rig_add_zero_l.
  apply IH. intros j b G. apply (H j b). right. exact G.
Qed.

Lemma finite_support (p : sparse) (i : E) :
  ~ List.In i (List.map fst p) → coefficient p i ≈ zero.
Proof.
  intro N. apply outside. intros j a H. unfold point.
  destruct (dec j i) as [->|H']; [|reflexivity].
  exfalso. apply N. exact (in_map (@fst E K) p (i,a) H).
Qed.

(** Mask exponents one at a time over the concatenated supports.
    Repetitions simply mask an already-zero weight. *)
Lemma coefficient_ext (p q : sparse) :
  (forall i, coefficient p i ≈ coefficient q i) → same p q.
Proof.
  intros H w. remember (p ++ q) as support.
  assert (F : forall i a, List.In (i,a) (p ++ q) →
    List.In (i,a) support \/ pequiv (w i) zero).
  { intros i a G. left. now subst. }
  clear Heqsupport. revert w F. induction support as [|[i a] l IH]; intros w F.
  - assert (Z : forall j b, List.In (j,b) (p ++ q) → w j ≈ zero).
    { intros j b G. apply pequiv_to. destruct (F j b G) as [[]|K']; exact K'. }
    transitivity (rig_zero R); [|symmetry]; apply outside; intros j b G;
      apply (Z j b), in_or_app; auto.
  - rewrite (mask p i w), (mask q i w), (H i). apply rig_add_respects; [reflexivity|].
    apply IH. intros j b G. destruct (dec j i) as [E'|N].
    + right. apply pequiv_from. reflexivity.
    + destruct (F j b G) as [[H'|H']|H']; [inversion H'; subst; contradiction|left|right]; assumption.
Qed.

Context (op : E → E → E) (e : E).
Definition shift (i : E) (a : K) (q : sparse) : sparse :=
  List.map (fun t => (op i (fst t),mul a (snd t))) q.
Fixpoint conv (p q : sparse) : sparse :=
  match p with
  | [] => []
  | (i,a) :: t => shift i a q ++ conv t q
  end.

Lemma weigh_shift i a q w :
  weigh (shift i a q) w ≈ mul a (weigh q (fun j => w (op i j))).
Proof.
  induction q as [|[j b] q IH]; cbn [shift List.map fst snd weigh].
  - symmetry. apply rig_mul_zero_r.
  - rewrite rig_distr_l, rig_mul_assoc. apply rig_add_respects; [reflexivity|exact IH].
Qed.

Lemma weigh_conv p q w :
  weigh (conv p q) w ≈ weigh p (fun i => weigh q (fun j => w (op i j))).
Proof.
  induction p as [|[i a] p IH]; cbn [conv weigh]; [reflexivity|].
  rewrite weigh_app, weigh_shift, IH. reflexivity.
Qed.

Lemma convolution_coefficient p q k :
  coefficient (conv p q) k ≈
  weigh p (fun i => weigh q (fun j => point k (op i j))).
Proof. apply weigh_conv. Qed.

Lemma same_equivalence : Equivalence same.
Proof.
  split.
  - intros p w. reflexivity.
  - intros p q H w. symmetry. apply H.
  - intros p q r H F w. transitivity (weigh q w); [apply H|apply F].
Qed.

Definition sparse_setoid : SetoidObject :=
  {| carrier := sparse; is_setoid := {| equiv := same; setoid_equiv := same_equivalence |} |}.

Context (assoc : forall i j k, op (op i j) k = op i (op j k))
  (unit_l : forall i, op e i = i) (unit_r : forall i, op i e = i).

Definition convolution_rig : RigObject.
Proof using R E op e assoc unit_l unit_r.
  unshelve refine {| rig_setoid := sparse_setoid; rig_zero := []; rig_add := @app _;
    rig_one := [(e,one)]; rig_mul := conv |}.
  - intros p q H u v F w. rewrite !weigh_app, (H w), (F w). reflexivity.
  - intros p q H u v F w. rewrite !weigh_conv. etransitivity; [apply H|].
    apply weigh_ext. intro i. apply F.
  - intros p q r w. rewrite !weigh_app, rig_add_assoc. reflexivity.
  - intros p q w. rewrite !weigh_app, rig_add_comm. reflexivity.
  - intros p w. reflexivity.
  - intros p q r w. rewrite !weigh_conv. apply weigh_ext. intro i.
    rewrite weigh_conv. apply weigh_ext. intro j. apply weigh_ext. intro k.
    now rewrite assoc.
  - intros p w. rewrite weigh_conv. cbn [weigh]. rewrite rig_mul_one_l, add_zero.
    apply weigh_ext. intro i. now rewrite unit_l.
  - intros p w. rewrite weigh_conv. apply weigh_ext. intro i. cbn [weigh].
    rewrite unit_r, rig_mul_one_l, add_zero. reflexivity.
  - intros p q r w. rewrite weigh_app, !weigh_conv, <- weigh_add.
    apply weigh_ext. intro i. apply weigh_app.
  - intros p q r w. rewrite weigh_app, !weigh_conv. apply weigh_app.
  - intros p w. reflexivity.
  - intros p w. rewrite weigh_conv. apply weigh_zero.
  - refine {| pequiv := fun p q => forall w, pequiv (weigh p w) (weigh q w) |}.
    + intros p q H w. apply pequiv_to, H.
    + intros p q H w. apply pequiv_from, H.
Defined.
End Sparse.

(** The additive monoid of naturals gives ordinary polynomials;
    the additive group of integers gives the Laurent group rig. *)
Definition Polynomial_Rig (R : RigObject) : RigObject :=
  convolution_rig R nat Nat.add 0%nat (fun i j k => eq_sym (Nat.add_assoc i j k))
    Nat.add_0_l Nat.add_0_r.

Definition Laurent_Rig (R : RigObject) : RigObject :=
  convolution_rig R Z Z.add 0%Z (fun i j k => eq_sym (Z.add_assoc i j k))
    Z.add_0_l Z.add_0_r.

Definition integration (R : RigObject) : carrier (rig_setoid (Laurent_Rig R)) :=
  [(1%Z,rig_one R)].
Definition differentiation (R : RigObject) : carrier (rig_setoid (Laurent_Rig R)) :=
  [((-1)%Z,rig_one R)].

Lemma operator_inverses (R : RigObject) :
  (rig_mul (Laurent_Rig R) (integration R) (differentiation R) ≈ rig_one (Laurent_Rig R)) *
  (rig_mul (Laurent_Rig R) (differentiation R) (integration R) ≈ rig_one (Laurent_Rig R)).
Proof.
  split; intro w; cbn; rewrite rig_mul_one_l; reflexivity.
Qed.

Check (Polynomial_Rig Int_Rig).
Check (Laurent_Rig Nat_Rig).
