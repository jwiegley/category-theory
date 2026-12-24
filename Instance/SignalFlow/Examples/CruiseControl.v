Require Import Category.Lib.
Require Import Category.Lib.Setoid.Propositional.
Require Import Category.Theory.Category.
Require Import Category.Theory.Algebra.Rig.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Matr.
Require Import Category.Instance.Mat.Underlying.
Require Import Category.Instance.Rel.Rig.
Require Import Category.Instance.Rel.Rig.Converse.
Require Import Category.Instance.SignalFlow.
Require Import Category.Construction.PROP.Term.
Require Import Category.Instance.SignalFlow.Behavior.
Require Import Category.Instance.SignalFlow.Solutions.
Require Import Category.Instance.Rel.CompactClosed.
Require Import Category.Theory.Algebra.Rig.Polynomial.
Require Import Stdlib.Lists.List.
Require Import Stdlib.ZArith.ZArith.
Import ListNotations.
Local Open Scope nat_scope.

(** * Back to control theory (Seven Sketches, printed p. 178)

    Cut the feedback wire at the speed v. A cup supplies two equal
    copies of a candidate speed. Feed one to the controller and use
    reversed copy to identify its result with the other, exposing v.
    This is a relation: existence and uniqueness are not assumed.
    All signals and operators are formal, not functions of time. *)
Section Controller.
Context (R : RigObject).
Local Abbreviation K := (carrier (rig_setoid R)).
Local Abbreviation C := (RelR R).
Local Abbreviation B := (behavior_plus R).
Local Abbreviation T := (Term (plus_sig R)).
Local Abbreviation V := (vectors R).
Local Abbreviation J := (join R).
Local Abbreviation wire := (@T_id (plus_sig R) 1).
Local Abbreviation plus := (embed R (T_gen (SF_add R))).
Local Abbreviation dup := (embed R (T_gen (SF_copy R))).
Local Abbreviation add := (rig_add R).
Local Abbreviation mul := (rig_mul R).
Definition amp (k : K) : T 1 1 := embed R (T_gen (SF_amp R k)).
Definition single (x : K) : V 1 := fun _ => x.

Lemma seq_step {a b c} {f : T b c} {g : T a b} {x y z} :
  step R (B g) x y → step R (B f) y z → step R (B (T_comp f g)) x z.
Proof. intros G F. exact (step_comp R G F). Qed.

Lemma par_step {a b c d} {f : T a b} {g : T c d} {x y u v} :
  step R (B f) x y → step R (B g) u v → step R (B (T_tens f g)) (J x u) (J y v).
Proof.
  intros F G w. rewrite (B_tensor R f g _ _). exact (step_par R F G w).
Qed.
Lemma amp_step (a x : K) : step R (B (amp a)) (single x) (single (mul x a)).
Proof.
  apply (step_graph R (row_matrix R (T_gen (SF_amp R a)))).
  intro i. cbn. rewrite rig_add_zero_r. reflexivity.
Qed.
Lemma plus_step (x y : K) : step R (B plus) (J (single x) (single y)) (single (add x y)).
Proof.
  apply (step_graph R (row_matrix R (T_gen (SF_add R)))).
  intro i. cbn. rewrite !rig_mul_one_r, rig_add_zero_r. reflexivity.
Qed.
Lemma dup_step (x : V 1) : step R (B dup) x (J x x).
Proof. intro y. rewrite (copy_behavior R x y). reflexivity. Qed.
Lemma wire_step (x : V 1) : step R (B wire) x x.
Proof. exact (step_id R x). Qed.

Context (im a b p s : K).
Definition drive : T 3 1 :=
  T_comp plus
    (T_comp (T_tens plus (T_comp (T_comp (T_comp (amp s) (amp p)) plus)
       (T_tens (amp a) (amp b))))
      (T_tens (T_comp (amp s) (amp im)) (T_tens dup wire))).

(** The upper branch adds the direct u to the integrated force;
    the lower one integrates the amplified control signal. *)
Definition update (F u v : K) : K :=
  add (add (mul (mul F im) s) u) (mul (mul (add (mul u a) (mul v b)) p) s).

Lemma drive_step (F u v : K) :
  step R (B drive) (J (single F) (J (single u) (single v))) (single (update F u v)).
Proof.
  unfold drive, update. eapply seq_step; [|apply plus_step]. eapply seq_step.
  - exact (par_step (seq_step (amp_step im F) (amp_step s _))
      (par_step (dup_step (single u)) (wire_step (single v)))).
  - intro z.
    assert (H : (J (single (mul (mul F im) s)) (J (J (single u) (single u)) (single v)) : V 4)
      ≈ (J (J (single (mul (mul F im) s)) (single u)) (J (single u) (single v)) : V 4)).
    { do 4 (intro i; apply (Fin.caseS' i); [reflexivity|clear i]). intro i. inversion i. }
    rewrite (replace_pair R _ H (reflexivity z)).
    exact (par_step (plus_step (mul (mul F im) s) u) (seq_step (par_step (amp_step a u) (amp_step b v))
      (seq_step (plus_step _ _) (seq_step (amp_step p _) (amp_step s _)))) z).
Qed.

(** The two copies from the cup travel through the lower branch
    and the bypass respectively. The last junction forces equality. *)
Definition feedback : T 2 1 :=
  T_comp (mirror R (SF_copy R))
    (T_comp (T_tens drive wire) (T_tens (T_id 2) (cup_term R))).

Local Abbreviation lo := (@Fin.F1 1).
Local Abbreviation hi := (Fin.FS (@Fin.F1 0)).
Local Abbreviation first := (@Fin.F1 0).
Definition rhs (x : V 2) (y : V 1) := update (x lo) (x hi) (y first).

Lemma singleton_eq (y : V 1) : y ≈ single (y first).
Proof.
  intro i. refine (Fin.caseS' i (fun j => y j ≈ y first) (reflexivity _) _).
  intro k. inversion k.
Qed.

Lemma drive_at (x : V 2) (y : V 1) :
  step R (B (T_tens drive wire)) (J x (J y y)) (J (single (rhs x y)) y).
Proof.
  intro z.
  assert (H : (J x (J y y) : V 4) ≈
    (J (J (single (x lo)) (J (single (x hi)) (single (y first)))) y : V 4)).
  { do 4 (intro i; apply (Fin.caseS' i); [reflexivity|clear i]). intro i. inversion i. }
  rewrite (replace_pair R _ H (reflexivity z)).
  exact (par_step (drive_step _ _ _) (wire_step y) z).
Qed.

Lemma candidates (x : V 2) (z : V 4) :
  iff (B (T_tens (T_id 2) (cup_term R)) x z)
    (exists y : V 1, veq R (J x (J y y)) z).
Proof.
  rewrite (B_tensor R (T_id 2) (cup_term R) x z).
  change (iff (and (veq R (@left R 2 0 x) (@left R 2 2 z))
    (B (cup_term R) (@right R 2 0 x) (@right R 2 2 z))) (exists y : V 1, veq R (J x (J y y)) z)).
  rewrite (cup_behavior R _ _). split.
  - intros [H K]. exists (@left R 1 1 (@right R 2 2 z)).
    apply (vin R), (@pair_eq R 2 2).
    + rewrite left_join. transitivity (@left R 2 0 x); [|apply (vout R), H].
      do 2 (intro i; apply (Fin.caseS' i); [reflexivity|clear i]). intro i. inversion i.
    + rewrite right_join. apply (@pair_eq R 1 1).
      * rewrite left_join. reflexivity.
      * rewrite right_join. apply (vout R), K.
  - intros [y H]. pose proof (vout R H) as F.
    split.
    + apply (vin R). transitivity x.
      * do 2 (intro i; apply (Fin.caseS' i); [reflexivity|clear i]). intro i. inversion i.
      * transitivity (@left R 2 2 (J x (J y y))); [symmetry; apply left_join|intro i; apply F].
    + refine (proj1 (replace_pair R (cup R 1) (reflexivity (@right R 2 0 x))
        (y:=J y y) (y':=@right R 2 2 z) _) _).
      * transitivity (@right R 2 2 (J x (J y y))); [symmetry; apply right_join|intro i; apply F].
      * apply cup_join, (vin R). reflexivity.
Qed.

Lemma rhs_respects (x x' : V 2) (y y' : V 1) :
  x ≈ x' → y ≈ y' → rhs x y ≈ rhs x' y'.
Proof.
  intros H K'. unfold rhs, update. rewrite (H lo), (H hi), (K' first). reflexivity.
Qed.

Definition equation : RelHom R 2 1.
Proof using R a b im p s.
  refine (@Build_RelHom R 2 1 (fun x y => pequiv (y first) (rhs x y)) _).
  intros x x' y y' H F G. apply pequiv_from.
  transitivity (y first); [symmetry; apply F|].
  transitivity (rhs x y); [apply pequiv_to, G|apply rhs_respects; assumption].
Defined.

Theorem feedback_equation : B feedback ≈[C] equation.
Proof.
  intros x y. split.
  - intros [z [[w [H G]] K']].
    apply candidates in H. destruct H as [v H].
    apply (proj2 (replace_pair R (B (T_tens drive wire)) (vout R H) (reflexivity z))) in G.
    apply (drive_at x v z) in G.
    apply (proj1 (copy_behavior R y z)) in K'.
    assert (Q : veq R (J y y) (J (single (rhs x v)) v)).
    { apply (vin R). transitivity z; [apply (vout R), K'|symmetry; apply (vout R), G]. }
    destruct (proj1 (join_eq R y (single (rhs x v)) y v) Q) as [L M].
    apply pequiv_from. transitivity (rhs x v).
    + exact (vout R L first).
    + apply rhs_respects; [reflexivity|symmetry; apply (vout R), M].
  - intro H. exists (J y y). split.
    + exists (J x (J y y)). split.
      * apply candidates. exists y. apply (vin R). reflexivity.
      * apply (drive_at x y). apply join_eq. split; apply (vin R); [|reflexivity].
        transitivity (single (y first)); [intro i; symmetry; apply pequiv_to, H|symmetry; apply singleton_eq].
    + apply (proj2 (copy_behavior R y (J y y))). apply (vin R). reflexivity.
Qed.
End Controller.

(** In the book's Laurent convention s integrates. The gain im
    stands for 1/m, supplied directly so no division is required.
    The formal equation is v ≈ (F · im) · s + u + ((u · a + v · b) · p) · s.
    Signals are rows, hence gains act on the right. *)
Section Cruise.
Context (R : RigObject).
Local Abbreviation L := (Laurent_Rig R).
Definition constant_gain (c : carrier (rig_setoid R)) : carrier (rig_setoid L) := [(0%Z,c)].
Context (im a b p : carrier (rig_setoid R)).

Definition cruise_control := feedback L (constant_gain im) (constant_gain a)
  (constant_gain b) (constant_gain p) (integration R).

Definition integral_equation := equation L (constant_gain im) (constant_gain a)
  (constant_gain b) (constant_gain p) (integration R).

Lemma integral_equation_at (F u v : carrier (rig_setoid L)) :
  iff (integral_equation (join L (single L F) (single L u)) (single L v))
    (pequiv v (rig_add L
      (rig_add L (rig_mul L (rig_mul L F (constant_gain im)) (integration R)) u)
      (rig_mul L (rig_mul L
        (rig_add L (rig_mul L u (constant_gain a)) (rig_mul L v (constant_gain b)))
        (constant_gain p)) (integration R)))).
Proof. reflexivity. Qed.

Theorem cruise_control_behavior :
  behavior_plus L cruise_control ≈[RelR L] integral_equation.
Proof. apply feedback_equation. Qed.
End Cruise.

Check (cruise_control_behavior Int_Rig).
