Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Structure.Monoidal.
Require Import Category.Structure.Monoidal.Braided.
Require Import Category.Structure.Monoidal.Symmetric.
Require Import Category.Theory.Algebra.Monoid.
Require Import Category.Theory.Algebra.Comonoid.
Require Import Category.Theory.Algebra.Frobenius.
Require Import Category.Theory.Algebra.CommutativeFrobenius.
Require Import Category.Theory.Algebra.SpecialCommutativeFrobenius.
Require Import Category.Structure.Monoidal.Hypergraph.
Require Import Category.Theory.Algebra.Rig.
Require Import Category.Instance.CMon.Biproduct.
Require Import Category.Instance.FdVect.
Require Import Category.Instance.Field.
Require Import Category.Instance.FinSet.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Mat.Underlying.
Require Import Category.Instance.Rel.Rig.
Require Import Category.Instance.Rel.Rig.Converse.
Require Import Category.Construction.PROP.Term.
Require Import Category.Instance.SignalFlow.
Require Import Category.Instance.SignalFlow.Behavior.
Require Import Category.Instance.SignalFlow.Solutions.
Require Import Category.Instance.Rel.Linear.
Require Import Category.Instance.Rel.CompactClosed.

(** * Two supplies on linear relations (Seven Sketches, Example 6.65)

    Black copies a row and discards it. White adds two rows and
    produces zero. In either case the other two maps are relational
    converses. The two choices are explicit, not competing global
    instances. Both use [lin_symmetric] itself.

    Black works over a rig. White needs additive inverses to solve
    for the internal row in the Frobenius law; a ring suffices, in
    particular any field. Distinguishing the supplies also needs
    [1 ≉ 0], automatic for [FieldObject]. The two colours of
    [Instance/ZX.v] are a syntactic analogue; no interpretation of
    its phases or equations is assumed here. *)

Section Restriction.
Context (R : RigObject).
Local Abbreviation C := (RelR R).
Local Abbreviation T := (RelR_Monoidal R).
Local Abbreviation S := (RelR_Symmetric R).
Local Abbreviation L := (LinRel R).

(** The inclusion forgets only linearity proofs. Composition, tensor,
    structural maps and hom equivalence reduce to those of [RelR]. *)
Section Supply.
Context (H : @Hypergraph C S).
Local Abbreviation F := (@scfa C S H).
Context (M : forall n, LinearRel R (scfa_mu (F n)))
        (U : forall n, LinearRel R (scfa_eta (F n)))
        (D : forall n, LinearRel R (scfa_delta (F n)))
        (E : forall n, LinearRel R (scfa_epsilon (F n))).

Definition linear_scfa (a : L) : @SpecialCommutativeFrobenius L (lin_symmetric R) a.
Proof using D E H M R U.
  pose (n := `1 a).
  exact (@Build_SpecialCommutativeFrobenius L (lin_symmetric R) a
    (@Build_CommutativeFrobenius L (lin_symmetric R) a
      (@Build_Frobenius L (lin_monoidal R) a
        (@Build_Monoid L (lin_monoidal R) a
          (scfa_mu (F n); M n) (scfa_eta (F n); U n)
          (@mu_assoc C T n (F n)) (@mu_unit_left C T n (F n)) (@mu_unit_right C T n (F n)))
        (@Build_Comonoid L (lin_monoidal R) a
          (scfa_delta (F n); D n) (scfa_epsilon (F n); E n)
          (@delta_coassoc C T n (F n)) (@delta_counit_left C T n (F n)) (@delta_counit_right C T n (F n)))
        (@frob_law_left C T n (F n)) (@frob_law_right C T n (F n)))
      (@mu_commutative C S n (F n)) (@delta_cocommutative C S n (F n)))
    (@mu_delta_id C S n (F n))).
Defined.

Definition linear_hypergraph : @Hypergraph L (lin_symmetric R) :=
  @Build_Hypergraph L (lin_symmetric R) linear_scfa
    (fun a b => @scfa_tensor_mu C S H `1 a `1 b)
    (fun a b => @scfa_tensor_eta C S H `1 a `1 b)
    (fun a b => @scfa_tensor_delta C S H `1 a `1 b)
    (fun a b => @scfa_tensor_epsilon C S H `1 a `1 b)
    (@scfa_unit_mu C S H) (@scfa_unit_eta C S H)
    (@scfa_unit_delta C S H) (@scfa_unit_epsilon C S H).
End Supply.

Lemma copy_linear (n : nat) : LinearRel R (copy R n).
Proof.
  constructor.
  - apply (vin R). intro i. unfold join. destruct (fin_split i); reflexivity.
  - intros x y u v H K. apply (vin R). intro i.
    etransitivity; [|exact (rig_add_respects R _ _ (vout R H i) _ _ (vout R K i))].
    unfold join. destruct (fin_split i); reflexivity.
  - intros a x y H. apply (vin R). intro i.
    etransitivity; [|exact (rig_mul_respects R _ _ (reflexivity a) _ _ (vout R H i))].
    unfold join. destruct (fin_split i); reflexivity.
Qed.

Lemma discard_linear n : LinearRel R (discard R n).
Proof. constructor; intros; constructor. Qed.

Definition LinRel_Hypergraph_black : @Hypergraph L (lin_symmetric R) :=
  linear_hypergraph (RelR_Hypergraph R)
    (fun n => converse_linear R _ (copy_linear n))
    (fun n => converse_linear R _ (discard_linear n)) copy_linear discard_linear.
End Restriction.

Section Addition.
Context (R : RigObject).
Local Abbreviation C := (RelR R).
Local Abbreviation T := (RelR_Monoidal R).
Local Abbreviation A := (RelR_Braided R).
Local Abbreviation V := (vectors R).
Local Abbreviation J := (join R).
Local Abbreviation P := (parallel R).
Local Abbreviation D := (RelR_converse R).
Local Abbreviation Z := (zero_row R).
Local Abbreviation plus := (plus_row R).

Definition row_add (n : nat) : RelHom R (n+n) n.
Proof.
  refine (@Build_RelHom R (n+n) n
    (fun x y => veq R (plus (@left R n n x) (@right R n n x)) y) _).
  intros x x' y y' H K F. apply (vin R). transitivity y; [|exact K].
  etransitivity; [|exact (vout R F)]. intro i. apply (rig_add_respects R); symmetry; apply H.
Defined.

Definition row_zero (n : nat) : RelHom R 0 n.
Proof.
  refine (@Build_RelHom R 0 n (fun _ y => veq R (Z n) y) _).
  intros x x' y y' H K F. apply (vin R). transitivity y; [apply (vout R), F|exact K].
Defined.

Lemma row_add_linear n : LinearRel R (row_add n).
Proof.
  constructor.
  - apply (vin R). intro i. apply rig_add_zero_l.
  - intros x y u v H K. apply (vin R). intro i.
    etransitivity; [|exact (rig_add_respects R _ _ (vout R H i) _ _ (vout R K i))].
    apply (cmon_plus_interchange (rig_cmon R)).
  - intros a x y H. apply (vin R). intro i.
    etransitivity; [|exact (rig_mul_respects R _ _ (reflexivity a) _ _ (vout R H i))].
    symmetry. apply rig_distr_l.
Qed.

Lemma row_zero_linear n : LinearRel R (row_zero n).
Proof.
  constructor.
  - apply (vin R). reflexivity.
  - intros x y u v H K. apply (vin R). intro i.
    etransitivity; [|exact (rig_add_respects R _ _ (vout R H i) _ _ (vout R K i))].
    symmetry. apply rig_add_zero_l.
  - intros a x y H. apply (vin R). intro i.
    etransitivity; [|exact (rig_mul_respects R _ _ (reflexivity a) _ _ (vout R H i))].
    symmetry. apply rig_mul_zero_r.
Qed.

Lemma step_add {n} (x y : V n) : step R (row_add n) (J x y) (plus x y).
Proof.
  assert (E : plus (left R (J x y)) (right R (J x y)) ≈ plus x y).
  { intro i. exact (rig_add_respects R _ _ (left_join R x y i) _ _ (right_join R x y i)). }
  intro z. split; intro H; apply (vin R).
  - rewrite <- E. apply (vout R), H.
  - rewrite E. apply (vout R), H.
Qed.

Lemma step_zero n (e : V 0) : step R (row_zero n) e (Z n).
Proof. intro z. reflexivity. Qed.

(** Check two deterministic composites on a decomposition of the input. *)
Lemma compare_steps {m n} {f g : RelHom R m n} {x p y z} :
  step R f p y → step R g p z → p ≈ x → y ≈ z →
  forall w, iff (f x w) (g x w).
Proof.
  intros F G H K w. rewrite <- (replace_pair R f H (reflexivity w)),
    <- (replace_pair R g H (reflexivity w)), (F w), (G w).
  split; intro E; apply (vin R); [rewrite <- K|rewrite K]; apply (vout R), E.
Qed.

Lemma join_respects {a b} {x u : V a} {y v : V b} :
  x ≈ u → y ≈ v → (J x y : V (a+b)) ≈ J u v.
Proof. intros H K. exact (proper_morphism (to (join_iso R a b)) (x,y) (u,v) (H,K)). Qed.

Definition add_monoid (n : nat) : @Monoid C T n.
Proof.
  refine (@Build_Monoid C T n (row_add n) (row_zero n) _ _ _).
  - intro w. pose (p := @left R (n+n) n w).
    pose (x := @left R n n p). pose (y := @right R n n p). pose (z := @right R (n+n) n w).
    refine (compare_steps (step_comp R (step_par R (step_add x y) (step_id R z)) (step_add _ _))
      (step_comp R (step_assoc R x y z)
        (step_comp R (step_par R (step_id R x) (step_add y z)) (step_add _ _))) _ _).
    + etransitivity; [|apply (rebuild R)]. apply join_respects; [apply (rebuild R)|reflexivity].
    + intro i. apply rig_add_assoc.
  - intro x. refine (compare_steps
      (step_comp R (step_par R (step_zero n (empty R)) (step_id R x)) (step_add _ _))
      (step_l R x) _ _).
    + intro i. reflexivity.
    + intro i. apply rig_add_zero_l.
  - intro w. pose (x := @left R n 0 w).
    refine (compare_steps
      (step_comp R (step_par R (step_id R x) (step_zero n (empty R))) (step_add _ _))
      (step_r R x) _ _).
    + etransitivity; [|apply (rebuild R)]. apply join_respects; [reflexivity|apply empty_eq].
    + intro i. apply rig_add_zero_r.
Defined.

(** In [RelR], every isomorphism has its converse for inverse. *)
Lemma converse_iso {a b} (i : a ≅[C] b) : D (to i) ≈[C] from i.
Proof.
  intros y x. split; intro H.
  - destruct (proj2 (iso_to_from i y y : iff _ (veq R y y)) (vin R (reflexivity y)))
      as [z [K F]].
    assert (E : veq R x z).
    { apply (iso_from_to i x z). exists y. split; assumption. }
    exact (@stable R _ _ (from i) _ _ _ _ (reflexivity y) (symmetry (vout R E)) K).
  - destruct (proj2 (iso_from_to i x x : iff _ (veq R x x)) (vin R (reflexivity x)))
      as [z [K F]].
    assert (E : veq R y z).
    { apply (iso_to_from i y z). exists x. split; assumption. }
    exact (@stable R _ _ (to i) _ _ _ _ (reflexivity x) (symmetry (vout R E)) K).
Qed.

Lemma converse_left {a b c} (f : RelHom R a b) :
  D (P f (@id C c)) ≈[C] P (D f) (@id C c).
Proof. rewrite rev_par. apply (par_eq R); [reflexivity|apply rev_identity]. Qed.

Lemma converse_right {a b c} (f : RelHom R a b) :
  D (P (@id C c) f) ≈[C] P (@id C c) (D f).
Proof. rewrite rev_par. apply (par_eq R); [apply rev_identity|reflexivity]. Qed.

Definition add_comonoid (n : nat) : @Comonoid C T n.
Proof.
  refine (@Build_Comonoid C T n (D (row_add n)) (D (row_zero n)) _ _ _).
  - pose proof (converse_eq R (@mu_assoc C T n (add_monoid n))) as H.
    change (D (row_add n ∘[C] P (row_add n) (@id C n)) ≈[C]
      D (row_add n ∘[C] P (@id C n) (row_add n) ∘[C] to (@tensor_assoc C T n n n))) in H.
    rewrite !RelR_contravariance, converse_left, converse_right, converse_iso, comp_assoc in H. exact H.
  - pose proof (converse_eq R (@mu_unit_left C T n (add_monoid n))) as H.
    change (D (row_add n ∘[C] P (row_zero n) (@id C n)) ≈[C] D (to (@unit_left C T n))) in H.
    rewrite RelR_contravariance, converse_left, converse_iso in H. exact H.
  - pose proof (converse_eq R (@mu_unit_right C T n (add_monoid n))) as H.
    change (D (row_add n ∘[C] P (@id C n) (row_zero n)) ≈[C] D (to (@unit_right C T n))) in H.
    rewrite RelR_contravariance, converse_right, converse_iso in H. exact H.
Defined.

Lemma swap_add n : row_add n ∘[C] @braid C A n n ≈[C] row_add n.
Proof.
  intro w. pose (x := @left R n n w). pose (y := @right R n n w).
  refine (compare_steps (step_comp R (step_swap R x y) (step_add y x)) (step_add x y)
    (rebuild R w) _). intro i. apply rig_add_comm.
Qed.

Lemma add_special n : row_add n ∘[C] D (row_add n) ≈[C] @id C n.
Proof.
  intros x y. split.
  - intros [w [H K]]. apply (vin R). etransitivity; [symmetry; exact (vout R H)|exact (vout R K)].
  - intro H. exists (J (Z n) x). split; apply step_add, (vin R).
    + intro i. apply rig_add_zero_l.
    + transitivity x; [intro i; apply rig_add_zero_l|apply (vout R), H].
Qed.
End Addition.

Section White.
Context (R : RingObject).
Local Abbreviation C := (RelR R).
Local Abbreviation T := (RelR_Monoidal R).
Local Abbreviation S := (RelR_Symmetric R).
Local Abbreviation A := (RelR_Braided R).
Local Abbreviation V := (vectors R).
Local Abbreviation J := (join R).
Local Abbreviation P := (parallel R).
Local Abbreviation D := (RelR_converse R).
Local Abbreviation plus := (plus_row R).
Local Abbreviation add := (row_add R).
Local Abbreviation zero := (row_zero R).

(** Both sides preserve the sum of the external rows. For the converse
    implication, split [y] into [t] and [v], where [t = -x + u]. *)
Lemma add_frobenius_left n :
  P (add n) (@id C n) ∘[C] from (@tensor_assoc C T n n n)
    ∘[C] P (@id C n) (D (add n)) ≈[C] D (add n) ∘[C] add n.
Proof.
  rewrite <- converse_right. apply (@on_blocks R n n n n). intros x y u v.
  rewrite (meet_steps R (step_add R x y) (step_add R u v)). split.
  - intros [w [H K]].
    pose (p := @left R n (n+n) w). pose (q := @right R n (n+n) w).
    pose (t := @left R n n q). pose (s := @right R n n q).
    assert (E : (J p (J t s) : V (n+(n+n))) ≈ w).
    { etransitivity; [|apply (rebuild R)]. apply join_respects; [reflexivity|apply rebuild]. }
    apply (replace_pair R (P (@id C n) (add n)) (symmetry E) (reflexivity (J x y : V (n+n)))) in H.
    apply (replace_pair R (P (add n) (@id C n) ∘[C] from (@tensor_assoc C T n n n))
      (symmetry E) (reflexivity (J u v : V (n+n)))) in K.
    apply (step_par R (step_id R p) (step_add R t s)) in H.
    apply (step_comp R (step_unassoc R p t s) (step_par R (step_add R p t) (step_id R s))) in K.
    apply join_eq in H as [H1 H2]. apply join_eq in K as [K1 K2].
    apply (vin R). intro i. etransitivity.
    + symmetry. exact (rig_add_respects R _ _ (vout R H1 i) _ _ (vout R H2 i)).
    + etransitivity; [symmetry; apply rig_add_assoc|].
      exact (rig_add_respects R _ _ (vout R K1 i) _ _ (vout R K2 i)).
  - intro H. pose (t := plus (fun i => ring_neg R (x i)) u).
    exists (J x (J t v)). split.
    + apply (step_par R (step_id R x) (step_add R t v)), join_eq. split; apply (vin R).
      * reflexivity.
      * intro i. pose proof (vout R H i) as E. unfold t, plus_row in E |- *.
        rewrite rig_add_assoc, <- E, <- rig_add_assoc, ring_neg_l, rig_add_zero_l. reflexivity.
    + apply (step_comp R (step_unassoc R x t v) (step_par R (step_add R x t) (step_id R v))),
        join_eq. split; apply (vin R).
      * intro i. unfold t, plus_row. rewrite <- rig_add_assoc, (rig_add_comm R (x i)),
          ring_neg_l, rig_add_zero_l. reflexivity.
      * reflexivity.
Qed.

Definition add_frobenius n : @Frobenius C T n.
Proof.
  refine (@Build_Frobenius C T n (add_monoid R n) (add_comonoid R n) (add_frobenius_left n) _).
  pose proof (converse_eq R (add_frobenius_left n)) as H.
  rewrite !RelR_contravariance, converse_left, (@converse_right R n (n+n) n (D (add n))),
    rev_assoc, comp_assoc in H. exact H.
Defined.

Definition add_scfa n : @SpecialCommutativeFrobenius C S n.
Proof.
  refine (@Build_SpecialCommutativeFrobenius C S n
    (@Build_CommutativeFrobenius C S n (add_frobenius n) (swap_add R n) _) (add_special R n)).
  pose proof (converse_eq R (swap_add R n)) as H.
  rewrite RelR_contravariance in H.
  assert (E : D (@braid C A n n) ≈[C] @braid C A n n) by exact (rev_iso R (swap_iso R n n)).
  rewrite E in H. exact H.
Defined.

Lemma tensor_add a b :
  add (a+b) ≈[C] P (add a) (add b) ∘[C] @mid_swap C S a b.
Proof.
  intro w. pose (p := @left R (a+b) (a+b) w). pose (q := @right R (a+b) (a+b) w).
  pose (x := @left R a b p). pose (y := @right R a b p).
  pose (u := @left R a b q). pose (v := @right R a b q).
  refine (compare_steps R (step_add R (J x y) (J u v))
    (step_comp R (step_middle R x u y v) (step_par R (step_add R x u) (step_add R y v))) _ _).
  - etransitivity; [|apply (rebuild R)]. apply join_respects; apply rebuild.
  - intro i. unfold plus_row, join. destruct (fin_split i); reflexivity.
Qed.

Lemma tensor_zero a b :
  zero (a+b) ≈[C] P (zero a) (zero b) ∘[C] from (@unit_left C T 0%nat).
Proof.
  intro w. refine (compare_steps R (step_zero R (a+b) (empty R))
    (step_comp R (step_inv R _ _ _ (step_l R (empty R)))
      (step_par R (step_zero R a (empty R)) (step_zero R b (empty R)))) (empty_eq R _ w) _).
  intro i. unfold join. destruct (fin_split i); reflexivity.
Qed.

Definition RelR_Hypergraph_white : @Hypergraph C S.
Proof.
  refine (@Build_Hypergraph C S add_scfa tensor_add tensor_zero _ _ _ _ _ _).
  - intros a b. pose proof (converse_eq R (tensor_add a b)) as H.
    assert (E : D (@mid_swap C S a b) ≈[C] @mid_swap_inv C S a b).
    { exact (converse_iso R (@Build_Isomorphism C _ _ (@mid_swap C S a b)
        (@mid_swap_inv C S a b) (@mid_swap_iso C S a b) (@mid_swap_iso_sym C S a b))). }
    rewrite RelR_contravariance, E, rev_par in H. exact H.
  - intros a b. pose proof (converse_eq R (tensor_zero a b)) as H.
    assert (E : D (from (@unit_left C T 0%nat)) ≈[C] to (@unit_left C T 0%nat)) by apply rev_iso.
    rewrite RelR_contravariance, E, rev_par in H. exact H.
  - intros x y. split; intro; apply (vin R), empty_eq.
  - intros x y. split; intro; apply (vin R), empty_eq.
  - intros x y. split; intro; apply (vin R), empty_eq.
  - intros x y. split; intro; apply (vin R), empty_eq.
Defined.

Definition LinRel_Hypergraph_white : @Hypergraph (LinRel R) (lin_symmetric R) :=
  linear_hypergraph R RelR_Hypergraph_white (row_add_linear R) (row_zero_linear R)
    (fun n => converse_linear R _ (row_add_linear R n))
    (fun n => converse_linear R _ (row_zero_linear R n)).
End White.

(** These are the actual one-wire generators under #857's lifted
    behavior, with no Leibniz equality assumption on scalars. *)
Section Generators.
Context (R : RingObject).
Local Abbreviation L := (LinRel R).
Local Abbreviation S := (lin_symmetric R).
Local Abbreviation black := (@scfa L S (LinRel_Hypergraph_black R) (wires R 1)).
Local Abbreviation white := (@scfa L S (LinRel_Hypergraph_white R) (wires R 1)).

Lemma black_copy :
  fmap[behavior_lift R] (embed R (T_gen (SF_copy R))) ≈[L] scfa_delta black.
Proof. exact (copy_behavior R). Qed.

Lemma black_discard :
  fmap[behavior_lift R] (embed R (T_gen (SF_discard R))) ≈[L] scfa_epsilon black.
Proof. exact (discard_behavior R). Qed.

Lemma white_add :
  fmap[behavior_lift R] (embed R (T_gen (SF_add R))) ≈[L] scfa_mu white.
Proof.
  intro w. pose (x := @left R 1 1 w). pose (y := @right R 1 1 w).
  refine (compare_steps R (step_graph R (row_matrix R (T_gen (SF_add R))) _ _ _)
    (step_add R x y) (@rebuild R 1 1 w) (reflexivity _)).
  intro i. cbn. rewrite !rig_mul_one_r, rig_add_zero_r.
  refine (Fin.caseS' i (fun j => rig_add R (x Fin.F1) (y Fin.F1) ≈ plus_row R x y j)
    (reflexivity _) _). intro k. inversion k.
Qed.

Lemma white_zero :
  fmap[behavior_lift R] (embed R (T_gen (SF_zero R))) ≈[L] scfa_eta white.
Proof. intros x y. reflexivity. Qed.
End Generators.

Section Distinction.
Context (R : RingObject).
Local Abbreviation L := (LinRel R).
Local Abbreviation S := (lin_symmetric R).
Local Abbreviation wire := (wires R 1).
Local Abbreviation black := (LinRel_Hypergraph_black R).
Local Abbreviation white := (LinRel_Hypergraph_white R).

Definition one_wire_mu (H : @Hypergraph L S) : wires R 2 ~{L}~> wire :=
  scfa_mu (@scfa L S H wire).

(** At one wire, white accepts [(1,0) ↦ 1] but black would force
    both entries to equal the output. This separates the arrows
    extensionally, not just the proofs carried by the records. *)
Lemma LinRel_one_wire_witness (nontrivial : rig_one R ≈ rig_zero R → False) :
  let one := (fun _ => rig_one R) : vectors R 1 in
  let input := join R one (zero_row R 1) in
  and ((`1 (one_wire_mu white)) input one) (not ((`1 (one_wire_mu black)) input one)).
Proof.
  intros one input. split.
  - apply step_add, (vin R). intro i. apply rig_add_zero_r.
  - intro B. apply nontrivial. exact (vout R B (Fin.FS Fin.F1)).
Qed.

Theorem LinRel_multiplications_differ (nontrivial : rig_one R ≈ rig_zero R → False) :
  one_wire_mu black ≈[L] one_wire_mu white → False.
Proof.
  intro H. destruct (LinRel_one_wire_witness nontrivial) as [W B]. apply B, H, W.
Qed.

Theorem LinRel_hypergraph_structures_differ (nontrivial : rig_one R ≈ rig_zero R → False) :
  black <> white.
Proof.
  intro E. apply (LinRel_multiplications_differ nontrivial). rewrite E. reflexivity.
Qed.
End Distinction.

Corollary field_hypergraph_structures_differ (F : FieldObject) :
  LinRel_Hypergraph_black F <> LinRel_Hypergraph_white F.
Proof. exact (LinRel_hypergraph_structures_differ F (field_one_neq_zero F)). Qed.

(** Even fixing the symmetric monoidal structure, the type of
    hypergraph structures need not be a subsingleton. *)
Theorem hypergraph_structure_is_data :
  exists H K : @Hypergraph (LinRel F2_Field) (lin_symmetric F2_Field), H <> K.
Proof.
  exists (LinRel_Hypergraph_black F2_Field), (LinRel_Hypergraph_white F2_Field).
  apply field_hypergraph_structures_differ.
Qed.
