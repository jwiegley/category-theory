Require Import Category.Lib.
Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Logic.Eqdep_dec.
Require Import Category.Structure.Monoidal.Strict.
Require Import Category.Lib.Setoid.Propositional.
Require Import Category.Instance.Rng.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Functor.Bifunctor.
Require Import Category.Structure.Monoidal.
Require Import Category.Structure.Monoidal.Braided.
Require Import Category.Structure.Monoidal.Symmetric.
Require Import Category.Theory.Algebra.Monoid.
Require Import Category.Theory.Algebra.Comonoid.
Require Import Category.Theory.Algebra.Frobenius.
Require Import Category.Theory.Algebra.CommutativeFrobenius.
Require Import Category.Theory.Algebra.SpecialCommutativeFrobenius.
Require Import Category.Structure.Monoidal.Hypergraph.

Require Import Category.Structure.Monoidal.CompactClosed.
Require Import Category.Theory.Algebra.Rig.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Matr.
Require Import Category.Instance.Matr.PROP.
Require Import Category.Instance.Mat.Underlying.
Require Import Category.Instance.Rel.Rig.
Require Import Category.Instance.Rel.Rig.Converse.
Require Import Category.Instance.SignalFlow.
Require Import Category.Construction.PROP.Term.
Require Import Category.Instance.SignalFlow.Behavior.
Require Import Category.Instance.SignalFlow.Solutions.

(** * Self-dual relations (Seven Sketches, Theorem 5.87)

    The book exhibits the cup and cap directly. We first supply the
    stronger hypergraph structure, with copy and its converse (not
    arithmetic addition), then identify the derived witnesses with
    (5.86). Only the obstruction to representing the cup by a matrix
    requires two inequivalent scalars. *)

Section Relations.
Context (R : RigObject).
Local Abbreviation C := (RelR R).
Local Abbreviation V := (vectors R).
Local Abbreviation J := (join R).
Local Abbreviation T := (RelR_Monoidal R).
Local Abbreviation S := (RelR_Symmetric R).
Local Abbreviation D := (RelR_converse R).
Local Abbreviation P := (parallel R).
Local Abbreviation A := (RelR_Braided R).
Local Abbreviation E := (veq R).

Definition copy (n : nat) : RelHom R n (n+n).
Proof.
  refine (@Build_RelHom R n (n+n) (fun x y => E (J x x) y) _).
  intros x x' y y' H K F. apply (vin R).
  transitivity (J x x : V (n+n)).
  - exact (proper_morphism (to (join_iso R n n)) (x',x') (x,x) (symmetry H,symmetry H)).
  - transitivity y; [apply (vout R), F|exact K].
Defined.

Definition discard (n : nat) : RelHom R n 0 :=
  @Build_RelHom R n 0 (fun _ _ => True) (fun _ _ _ _ _ _ _ => Corelib.Init.Logic.I).

(** A deterministic step describes the whole fibre, not just one
    possible output. This lets us compute composites at joined rows. *)
Definition step {m n} (f : RelHom R m n) (x : V m) (y : V n) :=
  forall z, iff (f x z) (E y z).

Lemma hit {m n} {f : RelHom R m n} {x y} (H : step f x y) : f x y.
Proof. apply H, (vin R). reflexivity. Qed.

Lemma step_comp {a b c} {f : RelHom R b c} {g : RelHom R a b} {x y z} :
  step g x y → step f y z → step (f ∘[C] g) x z.
Proof.
  intros G F w. split.
  - intros [v [H K]]. apply F. apply G in H.
    exact (@stable R _ _ f _ _ _ _ (symmetry (vout R H)) (reflexivity w) K).
  - intro H. exists y. split; [exact (hit G)|apply F, H].
Qed.

Lemma step_par {a b c d} {f : RelHom R a b} {g : RelHom R c d} {x y u v} :
  step f x y → step g u v → step (P f g) (J x u) (J y v).
Proof.
  intros F G w. rewrite <- (replace_pair R (P f g) (reflexivity (J x u : V (a+c))) (rebuild R w)).
  rewrite par_join, (F _), (G _). split.
  - intros [H K]. apply (vin R), (pair_eq R).
    + rewrite left_join. apply (vout R), H.
    + rewrite right_join. apply (vout R), K.
  - intro H. pose proof (vout R H) as Q. split; apply (vin R).
    + rewrite <- (left_join R y v). intro i. apply Q.
    + rewrite <- (right_join R y v). intro i. apply Q.
Qed.

Lemma step_id {a} (x : V a) : step (@id C a) x x.
Proof. intro z. reflexivity. Qed.
Lemma step_copy {a} (x : V a) : step (copy a) x (J x x).
Proof. intro z. reflexivity. Qed.
Lemma step_discard {a} (x : V a) (u : V 0) : step (discard a) x u.
Proof. intro z. split; [intros _ i; inversion i|intro; constructor]. Qed.

Lemma step_graph {a b} (f : Matrix R a b) (x : V a) (y : V b) :
  (action R f x : V b) ≈ y → step (fmap[matrix_graph R] f) x y.
Proof.
  intros H z. split; intro K; apply (vin R).
  - rewrite <- H. apply (vout R), K.
  - rewrite H. apply (vout R), K.
Qed.

Lemma step_inv {a b} (i : a ≅[C] b) (x : V a) (y : V b) :
  step (to i) x y → step (from i) y x.
Proof.
  intros F z. rewrite <- (iso_from_to i x z : iff (rel_comp R (from i) (to i) x z) (E x z)).
  split.
  - intro H. exists y. split; [exact (hit F)|exact H].
  - intros [v [H K]]. apply F in H.
    exact (@stable R _ _ (from i) _ _ _ _ (symmetry (vout R H)) (reflexivity z) K).
Qed.

Lemma step_assoc {a b c} (x : V a) (y : V b) (z : V c) :
  step (to (@tensor_assoc C T a b c)) (J (J x y) z) (J x (J y z)).
Proof. exact (step_graph _ _ _ (assoc_join R x y z)). Qed.

Lemma step_unassoc {a b c} (x : V a) (y : V b) (z : V c) :
  step (from (@tensor_assoc C T a b c)) (J x (J y z)) (J (J x y) z).
Proof. apply step_inv, step_assoc. Qed.

Lemma step_swap {a b} (x : V a) (y : V b) :
  step (@braid C A a b) (J x y) (J y x).
Proof.
  apply (step_graph (Mat_braid R a b)). etransitivity; [apply swap_action|].
  exact (proper_morphism (to (join_iso R b a))
    (@right R a b (J x y),@left R a b (J x y)) (y,x) (right_join R x y,left_join R x y)).
Qed.

Definition empty : V 0 := fun _ => rig_zero R.
Lemma step_l {a} (x : V a) :
  step (to (@unit_left C T a)) (J empty x) x.
Proof.
  apply (step_graph (to (@unit_left (Mat R) (Mat_Monoidal R) a))).
  transitivity (@right R 0 a (J empty x)); [intro j; apply fin_sum_delta_r|apply right_join].
Qed.
Lemma step_r {a} (x : V a) :
  step (to (@unit_right C T a)) (J x empty) x.
Proof.
  apply (step_graph (to (@unit_right (Mat R) (Mat_Monoidal R) a))).
  etransitivity; [apply drop_empty|apply left_join].
Qed.

Lemma steps_equal {a b} {f g : RelHom R a b} {x y} :
  step f x y → step g x y → forall z, iff (f x z) (g x z).
Proof. intros F G z. rewrite (F z), (G z). reflexivity. Qed.

Definition copy_comonoid (n : nat) : @Comonoid C T n.
Proof.
  refine (@Build_Comonoid C T n (copy n) (discard n) _ _ _).
  - intro x. refine (steps_equal (step_comp (step_copy x)
      (step_par (step_copy x) (step_id x))) _).
    exact (step_comp (step_copy x) (step_comp (step_par (step_id x) (step_copy x))
      (step_unassoc x x x))).
  - intro x. refine (steps_equal (step_comp (step_copy x)
      (step_par (step_discard x empty) (step_id x))) _).
    exact (step_inv _ _ _ (step_l x)).
  - intro x. refine (steps_equal (step_comp (step_copy x)
      (step_par (step_id x) (step_discard x empty))) _).
    exact (step_inv _ _ _ (step_r x)).
Defined.

Lemma rev_iso {a b} (i : a ≅[Mat R] b) :
  D (from (graph_iso R i)) ≈[C] to (graph_iso R i).
Proof.
  intros x y. split; intro H; apply (vin R).
  - transitivity (action R (to i) (action R (from i) y)).
    + apply (proper_morphism (act R (to i))). symmetry. apply (vout R), H.
    + exact (iso_to_from (@fobj_iso _ _ (Mat_Underlying R) _ _ i) y).
  - transitivity (action R (from i) (action R (to i) x)).
    + apply (proper_morphism (act R (from i))). symmetry. apply (vout R), H.
    + exact (iso_from_to (@fobj_iso _ _ (Mat_Underlying R) _ _ i) x).
Qed.

Lemma rev_assoc a b c :
  D (from (@tensor_assoc C T a b c)) ≈[C] to (@tensor_assoc C T a b c).
Proof. apply rev_iso. Qed.
Lemma rev_identity a : D (@id C a) ≈[C] @id C a.
Proof. intros x y. split; intro H; apply (vin R); symmetry; apply (vout R), H. Qed.

Lemma rev_par {a b c d} (f : RelHom R a b) (g : RelHom R c d) :
  D (P f g) ≈[C] P (D f) (D g).
Proof. intros x y. reflexivity. Qed.

Lemma par_eq {a b c d} {f h : RelHom R a b} {g k : RelHom R c d} :
  f ≈[C] h → g ≈[C] k → P f g ≈[C] P h k.
Proof. intros F G. exact (@fmap_respects _ _ (rel_tensor R) (a,c) (b,d) (f,g) (h,k) (F,G)). Qed.

#[local] Instance parallel_proper a b c d :
  Proper (equiv (A:=a ~{C}~> b) ==> equiv (A:=c ~{C}~> d) ==> equiv (A:=(a+c)%nat ~{C}~> (b+d)%nat))
    (@parallel R a b c d).
Proof. intros f h F g k G. exact (par_eq F G). Qed.

(** Converse turns the three comonoid equations into the monoid
    equations because it reverses the structural isomorphisms. *)
Definition merge_monoid (n : nat) : @Monoid C T n.
Proof.
  refine (@Build_Monoid C T n (D (copy n)) (D (discard n)) _ _ _).
  - pose proof (converse_eq R (@delta_coassoc C T n (copy_comonoid n))) as H.
    change (D (P (copy n) (@id C n) ∘[C] copy n) ≈[C]
      D (from (@tensor_assoc C T n n n) ∘[C] P (@id C n) (copy n) ∘[C] copy n)) in H.
    rewrite !RelR_contravariance, rev_assoc, comp_assoc,
      (rev_par (copy n) (@id C n)), (rev_par (@id C n) (copy n)), !rev_identity in H. exact H.
  - pose proof (converse_eq R (@delta_counit_left C T n (copy_comonoid n))) as H.
    change (D (P (discard n) (@id C n) ∘[C] copy n) ≈[C]
      D (from (graph_iso R (@unit_left (Mat R) (Mat_Monoidal R) n)))) in H.
    rewrite RelR_contravariance, rev_par, rev_identity, rev_iso in H. exact H.
  - pose proof (converse_eq R (@delta_counit_right C T n (copy_comonoid n))) as H.
    change (D (P (@id C n) (discard n) ∘[C] copy n) ≈[C]
      D (from (graph_iso R (@unit_right (Mat R) (Mat_Monoidal R) n)))) in H.
    rewrite RelR_contravariance, rev_par, rev_identity, rev_iso in H. exact H.
Defined.

Lemma join_eq {a b} (x u : V a) (y v : V b) :
  iff (E (J x y) (J u v)) (and (E x u) (E y v)).
Proof.
  split.
  - intro H. pose proof (vout R H) as F. split; apply (vin R).
    + rewrite <- (left_join R x y), <- (left_join R u v). intro i. apply F.
    + rewrite <- (right_join R x y), <- (right_join R u v). intro i. apply F.
  - intros [H K]. apply (vin R).
    exact (proper_morphism (to (join_iso R a b)) (x,y) (u,v) (vout R H,vout R K)).
Qed.

(** A forward step followed by a reverse step asks whether their
    outputs agree. In each Frobenius composite this reduces to the
    same condition: the four external rows agree. *)
Lemma meet_steps {a b c} {f : RelHom R a c} {g : RelHom R b c} {x y u v} :
  step f x u → step g y v → iff (rel_comp R (D g) f x y) (E u v).
Proof.
  intros F G. split.
  - intros [z [H K]]. apply (vin R). transitivity z.
    + apply (vout R), F, H.
    + symmetry. apply (vout R), G, K.
  - intro H. exists v. split; [apply F, H|exact (hit G)].
Qed.

Lemma four_rows {n} (x y u v : V n) :
  iff (rel_comp R (copy n) (D (copy n)) (J x y) (J u v))
    (and (E x u) (and (E y u) (E y v))).
Proof.
  split.
  - intros [z [H K]].
    destruct (proj1 (join_eq z x z y) H) as [L M].
    destruct (proj1 (join_eq z u z v) K) as [N O].
    split; [|split]; apply (vin R); transitivity z;
      first [symmetry; apply (vout R); assumption|apply (vout R); assumption].
  - intros [H [K F]]. exists y. split; apply join_eq.
    + split; apply (vin R); [transitivity u; [apply (vout R), K|symmetry; apply (vout R), H]|reflexivity].
    + split; assumption.
Qed.

Lemma on_blocks {a b c d} (f g : RelHom R (a+b) (c+d)) :
  (forall (x : V a) (y : V b) (u : V c) (v : V d),
    iff (f (J x y) (J u v)) (g (J x y) (J u v))) → f ≈[C] g.
Proof.
  intros H x y. rewrite <- (replace_pair R f (rebuild R x) (rebuild R y)),
    <- (replace_pair R g (rebuild R x) (rebuild R y)). apply H.
Qed.

Lemma merge_left n :
  P (D (copy n)) (@id C n) ≈[C] D (P (copy n) (@id C n)).
Proof. symmetry. rewrite rev_par, rev_identity. reflexivity. Qed.
Lemma merge_right n :
  P (@id C n) (D (copy n)) ≈[C] D (P (@id C n) (copy n)).
Proof. symmetry. rewrite rev_par, rev_identity. reflexivity. Qed.

Definition copy_frobenius (n : nat) : @Frobenius C T n.
Proof.
  refine (@Build_Frobenius C T n (merge_monoid n) (copy_comonoid n) _ _).
  - change (P (D (copy n)) (@id C n) ∘[C] from (@tensor_assoc C T n n n)
       ∘[C] P (@id C n) (copy n) ≈[C] copy n ∘[C] D (copy n)).
    rewrite merge_left, <- comp_assoc. apply (@on_blocks n n n n).
    intros x y u v. rewrite (four_rows x y u v).
    rewrite (meet_steps (step_comp (step_par (step_id x) (step_copy y)) (step_unassoc x y y))
      (step_par (step_copy u) (step_id v))).
    rewrite (join_eq (J x y) (J u u) y v), (join_eq x u y u). tauto.
  - change (P (@id C n) (D (copy n)) ∘[C] to (@tensor_assoc C T n n n)
       ∘[C] P (copy n) (@id C n) ≈[C] copy n ∘[C] D (copy n)).
    rewrite merge_right, <- comp_assoc. apply (@on_blocks n n n n).
    intros x y u v. rewrite (four_rows x y u v).
    rewrite (meet_steps (step_comp (step_par (step_copy x) (step_id y)) (step_assoc x x y))
      (step_par (step_id u) (step_copy v))).
    rewrite (join_eq x u (J x y) (J v v)), (join_eq x v y v). split.
    + intros [H [K F]]. split; [exact H|]. split; [|exact F].
      apply (vin R). transitivity v; [apply (vout R), F|].
      transitivity x; [symmetry; apply (vout R), K|apply (vout R), H].
    + intros [H [K F]]. split; [exact H|]. split; [|exact F].
      apply (vin R). transitivity u; [apply (vout R), H|].
      transitivity y; [symmetry; apply (vout R), K|apply (vout R), F].
Defined.

Lemma swap_copy n : @braid C A n n ∘[C] copy n ≈[C] copy n.
Proof.
  intro x. exact (steps_equal (step_comp (step_copy x) (step_swap x x)) (step_copy x)).
Qed.

Definition copy_scfa (n : nat) : @SpecialCommutativeFrobenius C S n.
Proof.
  unshelve refine (@Build_SpecialCommutativeFrobenius C S n
    (@Build_CommutativeFrobenius C S n (copy_frobenius n) _ (swap_copy n)) _).
  - pose proof (converse_eq R (swap_copy n)) as H.
    rewrite RelR_contravariance in H.
    assert (F : D (@braid C A n n) ≈[C] @braid C A n n) by exact (rev_iso (swap_iso R n n)).
    rewrite F in H. exact H.
  - intros x y. etransitivity; [exact (meet_steps (step_copy x) (step_copy y))|].
    rewrite (join_eq x y x y). cbn. tauto.
Defined.

(** The middle interchange exchanges the two central blocks.
    Compute on arbitrary joined rows, then use [rebuild] to remove
    that choice of presentation. *)
Lemma step_middle {a b} (x u : V a) (y v : V b) :
  step (@mid_swap C S a b) (J (J x y) (J u v)) (J (J x u) (J y v)).
Proof.
  exact (step_comp (step_assoc x y (J u v))
    (step_comp (step_par (step_id x) (step_unassoc y u v))
    (step_comp (step_par (step_id x) (step_par (step_swap y u) (step_id v)))
    (step_comp (step_par (step_id x) (step_assoc u y v))
      (step_unassoc x u (J y v)))))).
Qed.

Lemma step_unmiddle {a b} (x u : V a) (y v : V b) :
  step (@mid_swap_inv C S a b) (J (J x u) (J y v)) (J (J x y) (J u v)).
Proof.
  exact (step_inv (@Build_Isomorphism C _ _ (@mid_swap C S a b)
    (@mid_swap_inv C S a b) (@mid_swap_iso C S a b) (@mid_swap_iso_sym C S a b))
    _ _ (step_middle x u y v)).
Qed.

Lemma empty_eq (x y : V 0) : x ≈ y.
Proof. intro i. inversion i. Qed.

Lemma tensor_merge a b :
  D (copy (a+b)) ≈[C] P (D (copy a)) (D (copy b)) ∘[C] @mid_swap C S a b.
Proof.
  apply (@on_blocks (a+b) (a+b) a b). intros p q x y.

  assert (Q : forall (r t : V a) (s w : V b),
    iff (D (copy (a+b)) (J (J r s) (J t w)) (J x y))
      (rel_comp R (P (D (copy a)) (D (copy b))) (@mid_swap C S a b)
        (J (J r s) (J t w)) (J x y))).
  { intros r t s w. symmetry.
    etransitivity; [exact (meet_steps (step_middle r t s w)
      (step_par (step_copy x) (step_copy y)))|].
    change (iff (E (J (J r t) (J s w)) (J (J x x) (J y y)))
      (E (J (J x y) (J x y)) (J (J r s) (J t w)))).
    rewrite (join_eq (J r t) (J x x) (J s w) (J y y)),
      (join_eq (J x y) (J r s) (J x y) (J t w)),
      (join_eq r x t x), (join_eq s y w y), (join_eq x r y s), (join_eq x t y w).
    split; intros [[H K] [F G]]; repeat split; apply (vin R); symmetry; apply (vout R); assumption. }
  pose proof (proper_morphism (to (join_iso R (a+b) (a+b)))
    (J (@left R a b p) (@right R a b p),J (@left R a b q) (@right R a b q))
    (p,q) (rebuild R p,rebuild R q)) as H.
  rewrite <- (replace_pair R (D (copy (a+b))) H (reflexivity (J x y : V (a+b)))),
    <- (replace_pair R (P (D (copy a)) (D (copy b)) ∘[C] @mid_swap C S a b)
      H (reflexivity (J x y : V (a+b)))). apply Q.
Qed.

Definition RelR_Hypergraph : @Hypergraph C S.
Proof.
  refine (@Build_Hypergraph C S copy_scfa tensor_merge _ _ _ _ _ _ _).
  - intros a b x y. split.
    + intro H. exists empty. split; [apply (vin R), empty_eq|split; constructor].
    + intro H. constructor.
  - intros a b x.
    change (forall z, iff (copy (a+b) x z)
      (rel_comp R (@mid_swap_inv C S a b) (P (copy a) (copy b)) x z)).
    intro z. rewrite <- (replace_pair R (copy (a+b)) (rebuild R x) (reflexivity z)),
      <- (replace_pair R (rel_comp R (@mid_swap_inv C S a b) (P (copy a) (copy b)))
         (rebuild R x) (reflexivity z)).
    exact (steps_equal (step_copy (J (@left R a b x) (@right R a b x)))
      (step_comp (step_par (step_copy _) (step_copy _)) (step_unmiddle _ _ _ _)) z).
  - intros a b x y. split.
    + intro H. exists empty. split; [split; constructor|apply (vin R), empty_eq].
    + intro H. constructor.
  - intros x y. split; intro; apply (vin R), empty_eq.
  - intros x y. split; intro; [apply (vin R), empty_eq|constructor].
  - intros x y. split; intro; apply (vin R), empty_eq.
  - intros x y. split; intro; [apply (vin R), empty_eq|constructor].
Defined.

Definition RelR_CompactClosed : @CompactClosed C S :=
  @Hypergraph_CompactClosed C S RelR_Hypergraph.

Definition cup (n : nat) : RelHom R 0 (n+n).
Proof.
  refine (@Build_RelHom R 0 (n+n) (fun _ y => E (@left R n n y) (@right R n n y)) _).
  intros x x' y y' H K F. apply (vin R).
  transitivity (@left R n n y); [symmetry; intro i; apply K|].
  transitivity (@right R n n y); [apply (vout R), F|intro i; apply K].
Defined.
Definition cap (n : nat) : RelHom R (n+n) 0 := D (cup n).

Lemma cup_join {n} (u : V 0) (x y : V n) : iff (cup n u (J x y)) (E x y).
Proof.
  split; intro H; apply (vin R).
  - transitivity (@left R n n (J x y)); [symmetry; apply left_join|].
    transitivity (@right R n n (J x y)); [apply (vout R), H|apply right_join].
  - rewrite left_join, right_join. apply (vout R), H.
Qed.

Lemma cup_derived n : @cc_unit C S RelR_CompactClosed n ≈[C] cup n.
Proof.
  intros u y. split.
  - intros [x [_ H]]. rewrite <- (replace_pair R (cup n) (reflexivity u) (vout R H)).
    apply cup_join, (vin R). reflexivity.
  - intro H. exists (@left R n n y). split; [constructor|].
    apply (vin R), (pair_eq R).
    + rewrite left_join. reflexivity.
    + rewrite right_join. apply (vout R), H.
Qed.

Lemma cap_derived n : @cc_counit C S RelR_CompactClosed n ≈[C] cap n.
Proof.
  intros x u. etransitivity; [|exact (cup_derived n u x)].
  split; intros [v [H K]]; exists v; split; assumption.
Qed.

Theorem RelR_snake_left n :
  to (@unit_left C T n) ∘[C] P (cap n) (@id C n)
    ∘[C] from (@tensor_assoc C T n n n) ∘[C] P (@id C n) (cup n)
    ∘[C] from (@unit_right C T n) ≈[C] @id C n.
Proof.
  rewrite <- cup_derived, <- cap_derived.
  exact (@snake_left C S RelR_CompactClosed n).
Qed.

Theorem RelR_snake_right n :
  to (@unit_right C T n) ∘[C] P (@id C n) (cap n)
    ∘[C] to (@tensor_assoc C T n n n) ∘[C] P (cup n) (@id C n)
    ∘[C] from (@unit_left C T n) ≈[C] @id C n.
Proof.
  rewrite <- cup_derived, <- cap_derived.
  exact (@snake_right C S RelR_CompactClosed n).
Qed.

(** The two black dots in (5.86) are discard backwards then copy,
    and copy backwards then discard. *)
Definition cup_term : Term (plus_sig R) 0 2 :=
  T_comp (embed R (T_gen (SF_copy R))) (mirror R (SF_discard R)).
Definition cap_term : Term (plus_sig R) 2 0 :=
  T_comp (embed R (T_gen (SF_discard R))) (mirror R (SF_copy R)).

Lemma copy_behavior :
  behavior_plus R (embed R (T_gen (SF_copy R))) ≈[C] copy 1.
Proof.
  intro x. refine (steps_equal _ (step_copy x)).
  apply (step_graph (row_matrix R (T_gen (SF_copy R)))).
  intro i. cbn. rewrite rig_mul_one_r, rig_add_zero_r.
  refine (Fin.caseS' i (fun j => x Fin.F1 ≈ J x x j) (reflexivity _) _).
  intro k. refine (Fin.caseS' k (fun j => x Fin.F1 ≈ J x x (Fin.FS j)) (reflexivity _) _).
  intro l. inversion l.
Qed.

Lemma discard_behavior :
  behavior_plus R (embed R (T_gen (SF_discard R))) ≈[C] discard 1.
Proof.
  intros x y. split; [intro; constructor|intro; apply (vin R), empty_eq].
Qed.

Lemma cup_behavior : behavior_plus R cup_term ≈[C] cup 1.
Proof.
  etransitivity; [|exact (cup_derived 1%nat)].
  unfold cup_term. rewrite B_comp.
  apply compose_respects; [exact copy_behavior|exact (converse_eq R discard_behavior)].
Qed.

Lemma cap_behavior : behavior_plus R cap_term ≈[C] cap 1.
Proof.
  etransitivity; [|exact (cap_derived 1%nat)].
  unfold cap_term. rewrite B_comp.
  apply compose_respects; [exact discard_behavior|exact (converse_eq R copy_behavior)].
Qed.

(** The actual diagrams below (5.86). At these fixed arities
    the strictness paths are loops on naturals. *)
Lemma loop_id {n : nat} (e : n = n) :
  (match e in _ = k return n ~{C}~> k with eq_refl => id end) ≈[C] @id C n.
Proof. rewrite (Eqdep_dec.UIP_dec Nat.eq_dec e eq_refl). reflexivity. Qed.

Lemma inverse_id {n : nat} (i : n ≅[C] n) :
  to i ≈[C] id → from i ≈[C] id.
Proof. intro H. pose proof (iso_from_to i) as Q. now rewrite H, id_right in Q. Qed.

Local Abbreviation wire := (@T_id (plus_sig R) 1).
Theorem graphical_snakes :
  (behavior_plus R (T_comp (T_tens cap_term wire) (T_tens wire cup_term))
    ≈[C] behavior_plus R wire) *
  (behavior_plus R (T_comp (T_tens wire cap_term) (T_tens cup_term wire))
    ≈[C] behavior_plus R wire).
Proof.
  assert (L : to (@unit_left C T 1%nat) ≈[C] @id C 1%nat)
    by exact (@strict_unit_left_to C (RelR_Strict R) 1%nat).
  assert (H : to (@unit_right C T 1%nat) ≈[C] @id C 1%nat).
  { etransitivity; [exact (@strict_unit_right_to C (RelR_Strict R) 1%nat)|apply loop_id]. }
  assert (F : to (@tensor_assoc C T 1%nat 1%nat 1%nat) ≈[C] @id C 3%nat).
  { etransitivity; [exact (@strict_assoc_to C (RelR_Strict R) 1%nat 1%nat 1%nat)|apply loop_id]. }
  split; rewrite B_comp.
  - rewrite (B_tensor R cap_term wire), (B_tensor R wire cup_term), cup_behavior, cap_behavior.
    pose proof (RelR_snake_left 1%nat) as Q.
    rewrite L, (inverse_id _ H), (inverse_id _ F), id_left, !id_right in Q. exact Q.
  - rewrite (B_tensor R wire cap_term), (B_tensor R cup_term wire), cup_behavior, cap_behavior.
    pose proof (RelR_snake_right 1%nat) as Q.
    rewrite H, (inverse_id _ L), F, id_left, !id_right in Q. exact Q.
Qed.

Lemma cup_not_functional (a b : carrier (rig_setoid R)) (H : a ≈ b → False)
  (f : V 0 ~{Sets}~> V 2) : cup 1 ≈[C] graph R f → False.
Proof.
  intro G.
  assert (Q : forall x : V 1, f empty ≈ (J x x : V 2)).
  { intro x. apply (vout R). apply (proj1 (G empty (J x x))).
    apply cup_join, (vin R). reflexivity. }
  apply H. transitivity (f empty Fin.F1).
  - symmetry. exact (Q (fun _ => a) Fin.F1).
  - exact (Q (fun _ => b) Fin.F1).
Qed.

Theorem RelR_cup_is_not_a_graph (a b : carrier (rig_setoid R)) (H : a ≈ b → False)
  (M : Matrix R 0 2) : cup 1 ≈[C] fmap[matrix_graph R] M → False.
Proof. exact (cup_not_functional a b H (act R M)). Qed.
End Relations.

Example nat_cup_not_matrix (M : Matrix Nat_Rig 0 2) :
  cup Nat_Rig 1 ≈[RelR Nat_Rig] fmap[matrix_graph Nat_Rig] M → False.
Proof. apply (RelR_cup_is_not_a_graph Nat_Rig 0%nat 1%nat). discriminate. Qed.

Check (RelR_CompactClosed Nat_Rig).
Check (RelR_cup_is_not_a_graph Nat_Rig).
