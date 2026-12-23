Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Functor.Bifunctor.
Require Import Category.Structure.Monoidal.
Require Import Category.Structure.Monoidal.Strict.
Require Import Category.Structure.Monoidal.Braided.
Require Import Category.Structure.Monoidal.Symmetric.
Require Import Category.Construction.PROP.
Require Import Category.Construction.PROP.StrictPROP.
Require Import Category.Instance.FinSet.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Matr.
Require Import Category.Theory.Algebra.Rig.
Require Import Stdlib.Arith.PeanoNat.
Require Import Category.Lib.Setoid.Propositional.
Require Import Category.Construction.Product.
Require Import Category.Construction.PROP.Functor.
Require Import Category.Instance.Matr.PROP.
Require Import Category.Instance.Mat.Underlying.

(** * Relations on powers of a rig (Seven Sketches, Definition 5.79)

    Subsets of a setoid are predicates invariant under its equivalence.
    This matters even on a single wire: the graph of a matrix must not
    distinguish equivalent representatives. *)
Section Relations.
Context (R : RigObject).
Local Abbreviation V := (vectors R).
Local Abbreviation J := (join R).

Definition veq {n} (x y : V n) := forall i, pequiv (x i) (y i).
Lemma vin {n} {x y : V n} : x ≈ y → veq x y.
Proof. intros E i. apply pequiv_from. exact (E i). Qed.
Lemma vout {n} {x y : V n} : veq x y → x ≈ y.
Proof. intros E i. apply pequiv_to. exact (E i). Qed.

Record RelHom (m n : nat) := {
  holds :> V m → V n → Prop;
  stable : forall x x' y y', x ≈ x' → y ≈ y' → holds x y → holds x' y'
}.
Arguments holds {_ _} _ _ _.
Arguments stable {_ _} _ {_ _ _ _} _ _ _.

Definition diagonal (m : nat) : RelHom m m.
Proof.
  refine {| holds := @veq m |}.
  intros x x' y y' E H P. apply vin. rewrite <- E, <- H. apply vout, P.
Defined.

Definition rel_comp {m n p} (f : RelHom n p) (g : RelHom m n) : RelHom m p.
Proof.
  refine {| holds := fun x z => ex (fun y => and (g x y) (f y z)) |}.
  intros x x' z z' E H [y [P Q]]. exists y. split.
  - exact (stable g E (reflexivity _) P).
  - exact (stable f (reflexivity _) H Q).
Defined.

Definition RelR : Category.
Proof using R.
  unshelve refine {| obj := nat; hom := RelHom;
    homset := fun m n => {| equiv := fun f g => ∀ x y, iff (holds f x y) (holds g x y) |};
    id := diagonal; compose := @rel_comp |}.
  - split.
    + intros f x y. reflexivity.
    + intros f g E x y. symmetry. apply E.
    + intros f g h E H x y. transitivity (g x y); [apply E|apply H].
  - intros a b c f f' E g g' H x z. cbn. split; intros [y [P Q]]; exists y;
      split; [apply (H x y)|apply (E y z)|apply (H x y)|apply (E y z)]; assumption.
  - intros a b f x y. split.
    + intros [z [P E]]. exact (stable f (reflexivity _) (vout E) P).
    + intro P. exists y. split; [exact P|apply vin; reflexivity].
  - intros a b f x y. split.
    + intros [z [E P]]. exact (stable f (symmetry (vout E)) (reflexivity _) P).
    + intro P. exists x. split; [apply vin; reflexivity|exact P].
  - intros a b c d f g h x y. cbn. firstorder.
  - intros a b c d f g h x y. cbn. firstorder.
Defined.

Definition left {m n} (x : V (m+n)) : V m := fun i => x (Fin.L n i).
Definition right {m n} (x : V (m+n)) : V n := fun i => x (Fin.R m i).

Lemma left_join {m n} (x : V m) (y : V n) : @left m n (J x y) ≈ x.
Proof. intro i. unfold left, join. rewrite fin_split_L. reflexivity. Qed.
Lemma right_join {m n} (x : V m) (y : V n) : @right m n (J x y) ≈ y.
Proof. intro i. unfold right, join. rewrite fin_split_R. reflexivity. Qed.
Lemma rebuild {m n} (x : V (m+n)) : (J (@left m n x) (@right m n x) : V (m+n)) ≈ x.
Proof. exact (iso_to_from (join_iso R m n) x). Qed.
Lemma pair_eq {m n} {x y : V (m+n)} :
  @left m n x ≈ left y → @right m n x ≈ right y → x ≈ y.
Proof.
  intros E H. rewrite <- (rebuild x), <- (rebuild y).
  exact (proper_morphism (to (join_iso R m n)) (left x,right x) (left y,right y) (E,H)).
Qed.

(** Exercise 5.80: membership in B + C is membership of the two
    restrictions in B and C, respectively. *)
Definition parallel {a b c d} (B : RelHom a b) (C : RelHom c d) : RelHom (a+c) (b+d).
Proof.
  refine {| holds := fun x y => and (B (left x) (left y)) (C (right x) (right y)) |}.
  intros x x' y y' E H [P Q]. split.
  - eapply (stable B); [| |exact P]; intro i; [apply E|apply H].
  - eapply (stable C); [| |exact Q]; intro i; [apply E|apply H].
Defined.

Lemma par_join {a b c d} (B : RelHom a b) (C : RelHom c d)
    (x : V a) (y : V c) (u : V b) (v : V d) :
    iff (parallel B C (J x y) (J u v)) (and (B x u) (C y v)).
Proof.
  split; intros [P Q]; split.
  - exact (stable B (left_join x y) (left_join u v) P).
  - exact (stable C (right_join x y) (right_join u v) Q).
  - exact (stable B (symmetry (left_join x y)) (symmetry (left_join u v)) P).
  - exact (stable C (symmetry (right_join x y)) (symmetry (right_join u v)) Q).
Qed.

Definition rel_tensor : RelR ∏ RelR ⟶ RelR.
Proof using R.
  refine (@Build_Functor (RelR ∏ RelR) RelR (fun p => (fst p + snd p)%nat)
    (fun p q f => parallel (fst f) (snd f)) _ _ _).
  - intros [a c] [b d] [f g] [h k] [E H] x y. cbn.
    rewrite (E (left x) (left y)), (H (right x) (right y)). reflexivity.
  - intros [a b] x y. split.
    + intros [E H]. apply vin. apply pair_eq; apply vout; assumption.
    + intro E. split; intro i; [exact (E (Fin.L b i))|exact (E (Fin.R a i))].
  - intros [a d] [b e] [c f] [g h] [i k] x y. split.
    + intros [[u [P Q]] [v [T W]]]. exists (J u v). split; split.
      * exact (stable i (reflexivity _) (symmetry (left_join u v)) P).
      * exact (stable k (reflexivity _) (symmetry (right_join u v)) T).
      * exact (stable g (symmetry (left_join u v)) (reflexivity _) Q).
      * exact (stable h (symmetry (right_join u v)) (reflexivity _) W).
    + intros [z [[P Q] [T W]]]. split; [exists (@left b e z)|exists (@right b e z)]; auto.
Defined.

Local Abbreviation M := (Mat R).
Local Abbreviation U := (Mat_Underlying R).
Local Abbreviation T := (Mat_Monoidal R).

Definition graph {m n} (f : V m ~{Sets}~> V n) : RelHom m n.
Proof.
  refine {| holds := fun x y => veq (f x) y |}.
  intros x x' y y' E H P. apply vin.
  transitivity (f x); [symmetry; apply proper_morphism, E|].
  transitivity y; [apply vout, P|exact H].
Defined.

Definition matrix_graph : M ⟶ RelR.
Proof using R.
  refine (@Build_Functor M RelR (fun n => n) (fun m n f => graph (act R f)) _ _ _).
  - intros m n f g E x y. split; intro H; apply vin.
    + transitivity (action R f x); [symmetry; exact (@fmap_respects _ _ U _ _ _ _ E x)|apply vout, H].
    + transitivity (action R g x); [exact (@fmap_respects _ _ U _ _ _ _ E x)|apply vout, H].
  - intros n x y. split; intro H; apply vin.
    + transitivity (action R (@id M n) x); [symmetry; exact (@fmap_id _ _ U n x)|apply vout, H].
    + transitivity x; [exact (@fmap_id _ _ U n x)|apply vout, H].
  - intros m n p f g x y. split.
    + intro H. exists (action R g x). split; apply vin; [reflexivity|].
      transitivity (action R (f ∘[M] g) x);
        [symmetry; exact (@fmap_comp _ _ U _ _ _ f g x)|apply vout, H].
    + intros [z [E H]]. apply vin. etransitivity; [exact (@fmap_comp _ _ U _ _ _ f g x)|].
      transitivity (action R f z); [apply (proper_morphism (act R f)), vout, E|apply vout, H].
Defined.

Local Abbreviation G := matrix_graph.

Lemma graph_tensor {a b c d} (f : a ~{M}~> b) (g : c ~{M}~> d) :
  fmap[G] (f ⨂[T] g) ≈[RelR] parallel (fmap[G] f) (fmap[G] g).
Proof.
  intros x y.
  assert (E : (action R (direct_sum R f g) x : V (b+d)) ≈
    (J (action R f (left x)) (action R g (right x)) : V (b+d))).
  { etransitivity.
    - apply (proper_morphism (act R (direct_sum R f g))). symmetry. apply rebuild.
    - intro j. apply act_blocks. }
  split.
  - intro H. assert (P := transitivity (symmetry E) (vout H)).
    split; apply vin.
    + etransitivity; [symmetry; exact (left_join (action R f (left x)) (action R g (right x)))|].
      intro i. exact (P (Fin.L d i)).
    + etransitivity; [symmetry; exact (right_join (action R f (left x)) (action R g (right x)))|].
      intro i. exact (P (Fin.R b i)).
  - intros [H K']. apply vin. etransitivity; [exact E|]. apply pair_eq.
    + etransitivity; [apply left_join|apply vout, H].
    + etransitivity; [apply right_join|apply vout, K'].
Qed.

(** [fobj_iso] identifies the two hom universes. Relations need a
    universe containing Prop even for a small rig, so retain the
    source and target levels separately. *)
Definition graph_iso {a b} (i : a ≅[M] b) : a ≅[RelR] b.
Proof.
  refine (@Build_Isomorphism RelR a b (fmap[G] (to i)) (fmap[G] (from i)) _ _).
  - etransitivity; [symmetry; exact (@fmap_comp M RelR G _ _ _ (to i) (from i))|].
    etransitivity; [exact (@fmap_respects M RelR G _ _ _ _ (iso_to_from i))|exact (@fmap_id M RelR G b)].
  - etransitivity; [symmetry; exact (@fmap_comp M RelR G _ _ _ (from i) (to i))|].
    etransitivity; [exact (@fmap_respects M RelR G _ _ _ _ (iso_from_to i))|exact (@fmap_id M RelR G a)].
Defined.

(** Pull back the target predicate along the two structural maps. *)
Lemma square {a b c d} (i : a ≅[M] b) (j : c ≅[M] d)
    (P : RelHom a c) (Q : RelHom b d)
    (H : forall x y, iff (P x y) (Q (action R (to i) x) (action R (to j) y))) :
    Q ∘[RelR] to (graph_iso i) ≈ to (graph_iso j) ∘[RelR] P.
Proof.
  assert (L : P ≈[RelR] from (graph_iso j) ∘[RelR] Q ∘[RelR] to (graph_iso i)).
  { intros x y. split.
    - intro E. exists (action R (to i) x). split; [apply vin; reflexivity|].
      exists (action R (to j) y). split; [apply H, E|].
      apply vin. exact (iso_from_to (@fobj_iso M Sets U _ _ j) y).
    - intros [u [E [v [F D]]]]. apply H.
      refine (stable Q (symmetry (vout E)) _ F).
      transitivity (action R (to j) (action R (from j) v)).
      + symmetry. exact (iso_to_from (@fobj_iso M Sets U _ _ j) v).
      + exact (proper_morphism (act R (to j)) _ _ (vout D)). }
  rewrite L, !comp_assoc, iso_to_from, id_left. reflexivity.
Qed.

Lemma inverse_square {a b c d} (i : a ≅[RelR] b) (j : c ≅[RelR] d)
    (P : a ~{RelR}~> c) (Q : b ~{RelR}~> d) :
    Q ∘ to i ≈ to j ∘ P → P ∘ from i ≈ from j ∘ Q.
Proof.
  intro E. rewrite <- (id_left P), <- (iso_from_to j), <- (comp_assoc (from j) (to j) P), <- E.
  rewrite <- !comp_assoc, iso_to_from, id_right. reflexivity.
Qed.

Lemma replace_pair {a b} (P : RelHom a b) {x x' y y'} :
    x ≈ x' → y ≈ y' → iff (P x y) (P x' y').
Proof. intros E H. split; [apply (stable P E H)|apply (stable P (symmetry E) (symmetry H))]. Qed.

(** Compute the action of the matrix associator on three joined rows. *)
Lemma assoc_join {a b c} (x : V a) (y : V b) (z : V c) :
    (action R (to (@tensor_assoc M T a b c)) (J (J x y) z) : V (a+(b+c))) ≈
    (J x (J y z) : V (a+(b+c))).
Proof.
  intro j. cbn.
  etransitivity; [|exact (fin_sum_delta_r R j (J x (J y z)))].
  rewrite (sum_blocks R (a+b) c), (sum_blocks R a b), (sum_blocks R a (b+c)),
    (sum_blocks R b c), rig_add_assoc.
  apply rig_add_respects; [|apply rig_add_respects];
    apply fin_sum_respects; intro i; unfold join, row_stack, row_select;
    rewrite ?fin_split_L, ?fin_split_R, ?fin_split_L;
    apply rig_mul_respects; try reflexivity; apply fin_sum_delta_l.
Qed.

Lemma assoc_nat {a b c d e f} (P : RelHom a b) (Q : RelHom c d) (W : RelHom e f) :
  parallel P (parallel Q W) ∘[RelR] to (graph_iso (@tensor_assoc M T a c e)) ≈
  to (graph_iso (@tensor_assoc M T b d f)) ∘[RelR] parallel (parallel P Q) W.
Proof.
  apply square. intros x y.
  pose (l := fun n m k (v : V (n+m+k)) =>
    (J (J (@left n m (@left (n+m) k v)) (@right n m (@left (n+m) k v))) (@right (n+m) k v) : V (n+m+k))).
  assert (E : forall n m k v, l n m k v ≈ v).
  { intros n m k v. transitivity (J (@left (n+m) k v) (@right (n+m) k v) : V (n+m+k)).
    - exact (proper_morphism (to (join_iso R (n+m) k))
       (J (@left n m (@left (n+m) k v)) (@right n m (@left (n+m) k v)), @right (n+m) k v)
       (@left (n+m) k v,@right (n+m) k v) (@rebuild n m (@left (n+m) k v),reflexivity (@right (n+m) k v))).
    - apply rebuild. }
  rewrite (replace_pair (parallel (parallel P Q) W) (symmetry (E a c e x)) (symmetry (E b d f y))).
  rewrite (replace_pair (parallel P (parallel Q W))
    (proper_morphism (act R (to (@tensor_assoc M T a c e))) _ _ (symmetry (E a c e x)))
    (proper_morphism (act R (to (@tensor_assoc M T b d f))) _ _ (symmetry (E b d f y)))).

  unfold l. rewrite (replace_pair (parallel P (parallel Q W)) (@assoc_join a c e _ _ _) (@assoc_join b d f _ _ _)).
  rewrite !par_join. tauto.
Qed.

Lemma left_nat {a b} (P : RelHom a b) :
  P ∘[RelR] to (graph_iso (@unit_left M T a)) ≈
  to (graph_iso (@unit_left M T b)) ∘[RelR] parallel (diagonal 0) P.
Proof.
  apply square. intros x y.
  rewrite (replace_pair P (x':=right x) (y':=right y)).
  - split; [intros [_ E]; exact E|intro E; split; [intro i; inversion i|exact E]].
  - intro j. apply fin_sum_delta_r.
  - intro j. apply fin_sum_delta_r.
Qed.

Lemma drop_empty {a} (x : V (a+0)) :
    (action R (to (@unit_right M T a)) x : V a) ≈ @left a 0 x.
Proof.
  intro j. cbn. rewrite (sum_blocks R a 0). cbn. rewrite rig_add_zero_r.
  etransitivity; [|exact (fin_sum_delta_r R j (@left a 0 x))].
  apply fin_sum_respects. intro i. unfold row_stack. rewrite fin_split_L. reflexivity.
Qed.

Lemma right_nat {a b} (P : RelHom a b) :
  P ∘[RelR] to (graph_iso (@unit_right M T a)) ≈
  to (graph_iso (@unit_right M T b)) ∘[RelR] parallel P (diagonal 0).
Proof.
  apply square. intros x y. rewrite (replace_pair P (drop_empty x) (drop_empty y)).
  split; [intros [E _]; exact E|intro E; split; [exact E|intro i; inversion i]].
Qed.

Local Abbreviation B := (@symmetric_is_braided M (Mat_Symmetric R)).
Lemma swap_action {a b} (x : V (a+b)) :
  (action R (@braid M B a b) x : V (b+a)) ≈ (J (@right a b x) (@left a b x) : V (b+a)).
Proof.
  intro j. cbn. etransitivity; [|exact (fin_sum_delta_r R j (J (@right a b x) (@left a b x)))].
  rewrite (sum_blocks R a b), (sum_blocks R b a), rig_add_comm.
  apply rig_add_respects; apply fin_sum_respects; intro i;
    unfold join, row_stack, row_select; rewrite fin_split_L, fin_split_R; reflexivity.
Qed.

Local Abbreviation product := (@bimap RelR RelR RelR rel_tensor).

Lemma graph_bimap {a b c d} (f : a ~{M}~> b) (g : c ~{M}~> d) :
  @bimap RelR RelR RelR rel_tensor a b c d (fmap[G] f) (fmap[G] g) ≈[RelR] fmap[G] (f ⨂[T] g).
Proof. symmetry. apply graph_tensor. Qed.

Lemma graph_comp {a b c} (f : b ~{M}~> c) (g : a ~{M}~> b) :
  @compose RelR a b c (fmap[G] f) (fmap[G] g) ≈[RelR] fmap[G] (f ∘[M] g).
Proof. symmetry. exact (@fmap_comp M RelR G a b c f g). Qed.

Lemma graph_to {a b} (i : a ≅[M] b) : to (graph_iso i) ≈ fmap[G] (to i).
Proof. reflexivity. Qed.
Lemma graph_from {a b} (i : a ≅[M] b) : from (graph_iso i) ≈ fmap[G] (from i).
Proof. reflexivity. Qed.

Definition RelR_Monoidal : @Monoidal RelR.
Proof using R.
  refine (@Build_Monoidal RelR 0%nat rel_tensor (fun a => graph_iso (@unit_left M T a))
    (fun a => graph_iso (@unit_right M T a)) (fun a b c => graph_iso (@tensor_assoc M T a b c)) _ _ _ _ _ _ _ _).
  - intros. apply left_nat.
  - intros. apply inverse_square. apply left_nat.
  - intros. apply right_nat.
  - intros. apply inverse_square. apply right_nat.
  - intros. apply assoc_nat.
  - intros. apply inverse_square. apply assoc_nat.
  - intros x y. rewrite <- (@fmap_id M RelR G y), <- (@fmap_id M RelR G x).
    rewrite !graph_to, !graph_bimap, graph_comp.
    refine (@fmap_respects M RelR G _ _ _ _ _). exact (@triangle_identity M T x y).
  - intros x y z w. rewrite <- (@fmap_id M RelR G x), <- (@fmap_id M RelR G w).
    rewrite !graph_to, !graph_bimap, !graph_comp.
    refine (@fmap_respects M RelR G _ _ _ _ _). exact (@pentagon_identity M T x y z w).
Defined.

Definition swap_iso (a b : nat) : (a+b)%nat ≅[M] (b+a)%nat.
Proof using R.
  refine (@Build_Isomorphism M _ _ (@braid M B a b) (@braid M B b a) _ _);
    apply (@braid_invol M (Mat_Symmetric R)).
Defined.

(** The braid is the graph of block swap, as computed by [swap_action]. *)
Definition RelR_Braided : @BraidedMonoidal RelR.
Proof using R.
  refine (@Build_BraidedMonoidal RelR RelR_Monoidal
    (fun x y => fmap[G] (@braid M B x y)) _ _ _).
  - intros a b g c d h.
    rewrite <- (comp_assoc (fmap[G] (@braid M B b d)) _ _).
    change (product h (@id RelR b) ∘ product (@id RelR c) g ∘ fmap[G] (@braid M B a c) ≈
      fmap[G] (@braid M B b d) ∘ (product (@id RelR b) h ∘ product g (@id RelR c))).
    rewrite bimap_id_right_left, bimap_id_left_right.
    apply (square (swap_iso a c) (swap_iso b d) (parallel g h) (parallel h g)).
    intros x y. change (iff (parallel g h x y) (parallel h g (action R (@braid M B a c) x) (action R (@braid M B b d) y))).
    rewrite (replace_pair (parallel h g) (swap_action x) (swap_action y)), par_join.
    cbn. tauto.
  - intros x y z. cbn [RelR_Monoidal tensor_assoc tensor].
    rewrite <- (@fmap_id M RelR G y), <- (@fmap_id M RelR G z).
    rewrite !graph_to, !graph_bimap, !graph_comp.
    refine (@fmap_respects M RelR G _ _ _ _ _). exact (@hexagon_identity M B x y z).
  - intros x y z. cbn [RelR_Monoidal tensor_assoc tensor].
    rewrite <- (@fmap_id M RelR G x), <- (@fmap_id M RelR G y).
    rewrite !graph_from, !graph_bimap, !graph_comp.
    refine (@fmap_respects M RelR G _ _ _ _ _). exact (@hexagon_identity_sym M B x y z).
Defined.

Definition RelR_Symmetric : @SymmetricMonoidal RelR.
Proof using R.
  refine (@Build_SymmetricMonoidal RelR RelR_Braided _).
  intros x y. cbn [RelR_Braided braid]. rewrite graph_comp, <- (@fmap_id M RelR G (x+y)%nat).
  refine (@fmap_respects M RelR G _ _ _ _ _). exact (@braid_invol M (Mat_Symmetric R) x y).
Defined.

Lemma graph_cast {m n : nat} (e : m = n) :
  fmap[G] (match e in _ = t return m ~{M}~> t with eq_refl => id end)
    ≈[RelR] match e in _ = t return m ~{RelR}~> t with eq_refl => id end.
Proof. destruct e. exact (@fmap_id M RelR G m). Qed.

Definition RelR_Strict : @StrictMonoidal RelR.
Proof using R.
  refine (@Build_StrictMonoidal RelR RelR_Monoidal
    (fun a b c => eq_sym (Nat.add_assoc a b c)) (fun _ => eq_refl) Nat.add_0_r _ _ _).
  - intros a b c. etransitivity; [|apply graph_cast].
    exact (@fmap_respects M RelR G _ _ _ _ (@strict_assoc_to M (Mat_Strict R) a b c)).
  - intro a. etransitivity; [|exact (@graph_cast a a eq_refl)].
    exact (@fmap_respects M RelR G _ _ _ _ (@strict_unit_left_to M (Mat_Strict R) a)).
  - intro a. etransitivity; [|apply graph_cast].
    exact (@fmap_respects M RelR G _ _ _ _ (@strict_unit_right_to M (Mat_Strict R) a)).
Defined.

Definition RelR_PROP : PROP := {|
  prop_cat := RelR;
  prop_strict := RelR_Strict;
  prop_symmetric := RelR_Symmetric;
  prop_monoidal_coherence := eq_refl;
  prop_of_nat := fun n => n;
  prop_unit_zero := eq_refl;
  prop_tensor_plus := fun _ _ => eq_refl
|}.

#[export] Instance RelR_StrictPROP : @StrictPROP RelR_PROP.
Proof.
  refine {| prop_of_nat_bijective := _ |}. intro x.
  refine {| unique_obj := x; unique_property := eq_refl; uniqueness := _ |}.
  intros n E. symmetry. exact E.
Defined.

Definition Mat_RelR : PROPFunctor (Mat_PROP R) RelR_PROP.
Proof.
  refine (@Build_PROPFunctor (Mat_PROP R) RelR_PROP G (fun _ => eq_refl) _).
  intros a b c d f g.
  change (fmap[G] (f ⨂[T] g) ∘[RelR] id ≈ id ∘[RelR] parallel (fmap[G] f) (fmap[G] g)).
  rewrite id_right, id_left. apply graph_tensor.
Defined.
End Relations.
