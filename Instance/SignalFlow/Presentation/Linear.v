Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Algebra.Rig.
Require Import Category.Instance.Sets.
Require Import Category.Functor.Bifunctor.
Require Import Category.Structure.Monoidal.
Require Import Category.Structure.Monoidal.Braided.
Require Import Category.Structure.Monoidal.Symmetric.
Require Import Category.Structure.Monoidal.CopyDiscard.
Require Import Category.Structure.Monoidal.CopyDiscard.Deterministic.
Require Import Category.Structure.Cartesian.
Require Import Category.Construction.PROP.Term.
Require Import Category.Construction.PROP.Cast.
Require Import Category.Construction.PROP.Presentation.
Require Import Category.Instance.SignalFlow.
Require Import Category.Instance.SignalFlow.Presentation.Equations.
Require Import Category.Instance.SignalFlow.Presentation.Copy.
Local Open Scope nat_scope.

(** * Separating diagrams by their columns

    With the tensor product now cartesian, a single output is a sum
    of scalar multiples of the inputs. [column] records this expansion
    recursively, not just its denotation. [cols_action] strengthens
    the induction to allow any tuple of such columns as inputs, so
    sequential composition is handled by substitution. No matrix
    equality is used to establish [all_columns]. *)
Section Pairing.
Context {C : Category} `{S : @SymmetricMonoidal C} `{D : @CopyDiscard C S}.
Local Abbreviation tensor_map := (@bimap C C C (@tensor C _) _ _ _ _).
Local Notation "f &&& g" := (tensor_map f g ∘ @copy C S D _) (at level 55).
Lemma tuple_assoc {x a b c : C} (f : x ~> a) (g : x ~> b) (h : x ~> c) :
  to tensor_assoc ∘ ((f &&& g) &&& h) ≈ (f &&& (g &&& h)).
Proof.
  assert (E : tensor_map (f &&& g) h ≈ tensor_map (tensor_map f g) h ∘ tensor_map (@copy C S D x) id[x]).
  { rewrite <- bimap_comp, id_right. reflexivity. }
  assert (F : tensor_map f (g &&& h) ≈ tensor_map f (tensor_map g h) ∘ tensor_map id[x] (@copy C S D x)).
  { rewrite <- bimap_comp, id_right. reflexivity. }
  rewrite E, F, !comp_assoc, <- to_tensor_assoc_natural, <- !comp_assoc, copy_coassoc_to.
  reflexivity.
Qed.
Lemma tuple_swap {x a b : C} (f : x ~> a) (g : x ~> b) :
  braid ∘ (f &&& g) ≈ (g &&& f).
Proof. rewrite comp_assoc, <- (bimap_braid f g), <- comp_assoc, copy_cocomm. reflexivity. Qed.
End Pairing.

Section Linear.
Context (R : RigObject).
Local Abbreviation E := (SFSMT R).
Local Abbreviation C := (PresentedCat E).
Local Abbreviation M := (Presented_Monoidal E).
Local Abbreviation K := (SF_cartesian R).
Local Abbreviation W := (1%nat : C).
Local Abbreviation I0 := (0%nat : C).
Local Existing Instance SF_cartesian.
Local Existing Instance SF_copy_discard.

Lemma pair_assoc {x b c : C} (f : x ~> W) (g : x ~> b) (h : x ~> c) :
  (f △ g) △ h ≈[C] f △ (g △ h).
Proof.
  pose proof (@tuple_assoc C (Presented_Symmetric E) (SF_copy_discard R) x W b c f g h) as H.
  assert (A : to (@tensor_assoc C M W b c) ≈[C] @id C (1+(b+c))).
  { cbn. rewrite T_cast_id. apply TermEqW_refl. }
  rewrite A, id_left in H. exact H.
Qed.

Lemma pair_swap {x a b : C} (f : x ~> a) (g : x ~> b) :
  T_braid a b ∘[C] (f △ g) ≈[C] g △ f.
Proof. exact (@tuple_swap C (Presented_Symmetric E) (SF_copy_discard R) x a b f g). Qed.

Lemma pair_map {x a b c d : C} (u : a ~> c) (v : b ~> d) (f : x ~> a) (g : x ~> b) :
  T_tens u v ∘[C] (f △ g) ≈[C] (u ∘ f) △ (v ∘ g).
Proof.
  change (@bimap C C C (@tensor C M) a c b d u v ∘[C]
    (@bimap C C C (@tensor C M) x a x b f g ∘[C] @copy C _ (SF_copy_discard R) x)
    ≈[C] @bimap C C C (@tensor C M) x c x d (u ∘ f) (v ∘ g) ∘[C]
      @copy C _ (SF_copy_discard R) x).
  rewrite comp_assoc, <- bimap_comp. reflexivity.
Qed.

Lemma pair_eta {x a b : C} (h : x ~{C}~> (a+b)) :
  h ≈[C] (@exl C K a b ∘ h) △ (@exr C K a b ∘ h).
Proof. rewrite fork_comp, fork_exl_exr, id_left. reflexivity. Qed.

Lemma pair_empty {x b : C} (u : x ~> I0) (f : x ~> b) :
  u △ f ≈[C] f.
Proof.
  assert (H : @exr C K I0 b ≈[C] @id C b).
  { cbn. repeat rewrite T_cast_id. eapply TEW_trans.
    - apply TEW_termeq. apply TermEq.TE_id_left.
    - apply TEW_termeq. exact (TermEq.TE_tens_id 0 b). }
  pose proof (@exr_fork C K x I0 b u f) as F.
  rewrite H, id_left in F. exact F.
Qed.

Definition add : 2 ~{C}~> 1 := T_gen (SF_add R).
Definition empty : 0 ~{C}~> 1 := T_gen (SF_zero R).
Definition gain (a : carrier (rig_setoid R)) : W ~> W := T_gen (SF_amp R a).
Definition null (x : C) : x ~> W := empty ∘ @discard C _ (SF_copy_discard R) x.
Definition sum {x : C} (f g : x ~> W) := add ∘[C] (f △ g).

Lemma sum_assoc {x : C} (f g h : x ~> W) :
  sum (sum f g) h ≈ sum f (sum g h).
Proof.
  assert (H : add ∘[C] T_tens add (@id C W) ≈[C] add ∘[C] T_tens (@id C W) add)
    by (apply TEW_ax; apply add_assoc).
  unfold sum.
  transitivity ((add ∘[C] T_tens add (@id C W)) ∘[C] ((f △ g) △ h)).
  - rewrite <- comp_assoc, (@pair_map x 2 1 1 1 add (@id C W) (@fork C K x W W f g) h), id_left. reflexivity.
  - rewrite H, <- comp_assoc, pair_assoc, (@pair_map x 1 2 1 1 (@id C W) add f (@fork C K x W W g h)), id_left. reflexivity.
Qed.

#[local] Instance sum_respects x :
  Proper (@equiv (x ~{C}~> W) (@homset C x W) ==>
          @equiv (x ~{C}~> W) (@homset C x W) ==>
          @equiv (x ~{C}~> W) (@homset C x W)) (@sum x).
Proof. intros f g H p q G. unfold sum. rewrite H, G. reflexivity. Qed.

Lemma sum_comm {x : C} (f g : x ~> W) : sum f g ≈ sum g f.
Proof.
  assert (H : add ∘[C] T_braid 1 1 ≈[C] add) by (apply TEW_ax; apply add_swap).
  unfold sum. rewrite <- (pair_swap f g), comp_assoc, H. reflexivity.
Qed.

Lemma sum_null {x : C} (f : x ~> W) : sum (null x) f ≈ f.
Proof.
  assert (H : add ∘[C] T_tens empty (@id C W) ≈[C] @id C W) by (apply TEW_ax; apply add_zero).
  transitivity ((add ∘[C] T_tens empty (@id C W)) ∘[C]
    (@discard C _ (SF_copy_discard R) x △ f)).
  - rewrite <- comp_assoc, (pair_map empty (@id C W) (@discard C _ (SF_copy_discard R) x) f),
      id_left. reflexivity.
  - rewrite H, id_left, pair_empty. reflexivity.
Qed.

Lemma sum_null_r {x : C} (f : x ~> W) : sum f (null x) ≈ f.
Proof. rewrite sum_comm. apply sum_null. Qed.

Lemma sum_comp {x y : C} (f g : y ~> W) (u : x ~> y) :
  sum f g ∘ u ≈ sum (f ∘ u) (g ∘ u).
Proof. unfold sum. rewrite fork_comp, comp_assoc. reflexivity. Qed.

Lemma null_comp {x y : C} (u : x ~> y) : null y ∘ u ≈ null x.
Proof.
  unfold null. rewrite <- comp_assoc. apply compose_respects; [reflexivity|].
  apply SF_terminal.
Qed.

Lemma gain_sum {x : C} a (f g : x ~> W) :
  gain a ∘ sum f g ≈ sum (gain a ∘ f) (gain a ∘ g).
Proof.
  assert (H : gain a ∘ add ≈ add ∘[C] T_tens (gain a) (gain a))
    by (apply TEW_ax; apply amp_plus).
  unfold sum. rewrite comp_assoc, H, <- comp_assoc, (pair_map (gain a) (gain a) f g).
  reflexivity.
Qed.

Lemma gain_null a x : gain a ∘ null x ≈ null x.
Proof.
  assert (H : gain a ∘ empty ≈ empty) by (apply TEW_ax; apply amp_unit).
  unfold null. rewrite comp_assoc, H. reflexivity.
Qed.

Lemma gain_plus a b : sum (gain a) (gain b) ≈ gain (rig_add R a b).
Proof.
  assert (H : @fork C K W W W (gain a) (gain b) ≈[C]
     T_tens (gain a) (gain b) ∘[C] T_gen (SF_copy R)).
  { apply (@compose_respects C W 2 2); [reflexivity | exact (bundle_one_delta R)]. }
  unfold sum. rewrite H, comp_assoc. apply TEW_ax. apply amp_add.
Qed.

Lemma gain_zero : gain (rig_zero R) ≈ null W.
Proof.
  etransitivity; [apply TEW_ax; apply amp_zero|].
  symmetry. apply (@compose_respects C W I0 W); [reflexivity|exact (bundle_one_epsilon R)].
Qed.
Lemma gain_one : gain (rig_one R) ≈ @id C W.
Proof. apply TEW_ax. apply amp_one. Qed.
Lemma gain_times a b : gain b ∘ gain a ≈ gain (rig_mul R a b).
Proof. apply TEW_ax. apply amp_mul. Qed.

Definition hd (n : nat) : S n ~{C}~> 1 := @exl C K W n.
Definition tl (n : nat) : S n ~{C}~> n := @exr C K W n.
Definition cons {n : nat} a (f : n ~{C}~> W) : S n ~{C}~> W :=
  sum (gain a ∘ hd n) (f ∘ tl n).

Fixpoint column (n : nat) : (n ~{C}~> W) → Type :=
  match n as k return (k ~{C}~> W) → Type with
  | 0 => fun f => f ≈ null I0
  | S k => fun f => {a : carrier (rig_setoid R) & {g : k ~{C}~> W &
      column k g * (f ≈ cons a g)}}
  end.

Lemma col_equiv {n} {f g : n ~{C}~> W} : f ≈ g → column n f → column n g.
Proof.
  intros H F. destruct n; cbn [column] in *.
  - rewrite <- H. exact F.
  - destruct F as [a [u [U E1]]]. exists a, u. split; [exact U|].
    rewrite <- H. exact E1.
Qed.

Lemma col_null n : column n (null n).
Proof.
  induction n as [|n IH]; cbn [column]; [reflexivity|].
  exists (rig_zero R), (null n). split; [exact IH|].
  unfold cons. rewrite gain_zero, !null_comp, sum_null. reflexivity.
Qed.

Lemma col_hd n : column (S n) (hd n).
Proof.
  exists (rig_one R), (null n). split; [apply col_null|].
  unfold cons. rewrite gain_one, id_left, null_comp, sum_null_r. reflexivity.
Qed.

Lemma col_tail {n} (f : n ~{C}~> W) :
  column n f → column (S n) (f ∘ tl n).
Proof.
  intro F. exists (rig_zero R), f. split; [exact F|].
  unfold cons. rewrite gain_zero, null_comp, sum_null. reflexivity.
Qed.

Lemma col_gain {n} a (f : n ~{C}~> W) :
  column n f → column n (gain a ∘ f).
Proof.
  induction n as [|n IH]; cbn [column]; intro H.
  - rewrite H. apply gain_null.
  - destruct H as [b [g [G U]]]. exists (rig_mul R b a), (gain a ∘ g).
    split; [apply IH; exact G|]. rewrite U. unfold cons.
    rewrite gain_sum, !comp_assoc, gain_times. reflexivity.
Qed.

Lemma col_sum {n} (f g : n ~{C}~> W) :
  column n f → column n g → column n (sum f g).
Proof.
  induction n as [|n IH]; cbn [column]; intros F G.
  - rewrite F, G. apply sum_null.
  - destruct F as [a [p [P H]]], G as [b [q [Q J]]].
    exists (rig_add R a b), (sum p q). split; [apply IH; assumption|].
    rewrite H, J. unfold cons. rewrite <- gain_plus, !sum_comp.
    rewrite !sum_assoc, <- (sum_assoc (p ∘ tl n)), (sum_comm (p ∘ tl n) (gain b ∘ hd n)),
      sum_assoc. reflexivity.
Qed.

Fixpoint columns (m n : nat) : (m ~{C}~> n) → Type :=
  match n as k return (m ~{C}~> k) → Type with
  | 0 => fun _ => unit
  | S k => fun f => (column m (hd k ∘ f) * columns m k (tl k ∘ f))%type
  end.

Lemma cols_equiv {m n} {f g : m ~{C}~> n} : f ≈ g → columns m n f → columns m n g.
Proof.
  induction n as [|n IH]; cbn [columns]; intros H F; [constructor|].
  split.
  - eapply col_equiv; [|exact (fst F)]. rewrite H. reflexivity.
  - eapply IH; [|exact (snd F)]. rewrite H. reflexivity.
Qed.

Lemma cols_cons {m n : nat} (f : m ~{C}~> W) (g : m ~{C}~> n) :
  columns m (S n) (f △ g) ↔ (column m f * columns m n g)%type.
Proof.
  assert (L : hd n ∘[C] (f △ g) ≈[C] f) by exact (@exl_fork C K m W n f g).
  assert (H : tl n ∘[C] (f △ g) ≈[C] g) by exact (@exr_fork C K m W n f g).
  split; intros [F G]; split.
  - exact (col_equiv L F).
  - exact (cols_equiv H G).
  - exact (col_equiv (symmetry L) F).
  - exact (cols_equiv (symmetry H) G).
Qed.

Lemma cols_pair {m a b : nat} (f : m ~{C}~> a) (g : m ~{C}~> b) :
  columns m (a+b) (f △ g) ↔ (columns m a f * columns m b g)%type.
Proof.
  induction a as [|a IH].
  - split.
    + intro H. split; [constructor|exact (cols_equiv (pair_empty f g) H)].
    + intros [_ H]. exact (cols_equiv (symmetry (pair_empty f g)) H).
  - assert (H : f △ g ≈[C] (hd a ∘ f) △ ((tl a ∘ f) △ g)).
    { rewrite <- pair_assoc. apply fork_respects; [exact (@pair_eta m W a f)|reflexivity]. }
    split.
    + intro F. destruct (fst (cols_cons _ _) (cols_equiv H F)) as [U V].
      destruct (fst (IH _) V) as [P Q]. exact ((U,P),Q).
    + intros [[U P] Q]. apply (cols_equiv (symmetry H)).
      apply (snd (cols_cons _ _)). split; [exact U|apply (snd (IH _)); split; assumption].
Qed.

Lemma cols_one {m : nat} (f : m ~{C}~> W) : columns m 1 f ↔ column m f.
Proof.
  assert (H : hd 0 ≈[C] @id C W).
  { cbn. repeat rewrite T_cast_id. eapply TEW_trans.
    - apply TEW_termeq. apply TermEq.TE_id_left.
    - apply TEW_termeq. exact (TermEq.TE_tens_id 1 0). }
  assert (P : hd 0 ∘ f ≈ f) by (rewrite H, id_left; reflexivity).
  split; [intros [U _]; exact (col_equiv P U)|].
  intro U. split; [exact (col_equiv (symmetry P) U)|constructor].
Qed.

Lemma cols_tail {m n} (f : m ~{C}~> n) :
  columns m n f → columns (S m) n (f ∘ tl m).
Proof.
  induction n as [|n IH]; cbn [columns]; intro H; [constructor|].
  split.
  - eapply col_equiv; [|exact (col_tail _ (fst H))]. apply comp_assoc_sym.
  - eapply cols_equiv; [|exact (IH _ (snd H))]. apply comp_assoc_sym.
Qed.

Lemma cols_id n : columns n n (@id C n).
Proof.
  induction n as [|n IH]; [constructor|].
  split.
  - eapply col_equiv; [|apply col_hd]. symmetry. apply id_right.
  - eapply cols_equiv; [|exact (cols_tail _ IH)]. rewrite id_left, id_right. reflexivity.
Qed.

Lemma cols_split {m a b} (f : m ~{C}~> (a+b)) : columns m (a+b) f →
  (columns m a (@exl C K a b ∘ f) * columns m b (@exr C K a b ∘ f))%type.
Proof.
  intro H. apply (fst (cols_pair _ _)). exact (cols_equiv (@pair_eta m a b f) H).
Qed.

Lemma cols_gen {m a b} (t : SFSig R a b) (f : m ~{C}~> a) :
  columns m a f → columns m b (T_gen t ∘[C] f).
Proof.
  destruct t; intro H.
  - apply (snd (cols_one _)). destruct (@cols_split m 1 1 f H) as [P Q].
    eapply col_equiv; [|exact (col_sum _ _ (fst (cols_one _) P) (fst (cols_one _) Q))].
    unfold sum. apply compose_respects; [reflexivity|symmetry; exact (@pair_eta m 1 1 f)].
  - apply (snd (cols_one _)). eapply col_equiv; [|apply col_null].
    apply compose_respects; [reflexivity|symmetry; apply SF_terminal].
  - eapply cols_equiv; [|exact (snd (cols_pair f f) (H,H))].
    assert (D : @fork C K W W W (@id C W) (@id C W) ≈[C] T_gen (SF_copy R)).
    { etransitivity; [|exact (bundle_one_delta R)].
      change (@bimap C C C (@tensor C M) W W W W (@id C W) (@id C W) ∘[C]
        @copy C _ (SF_copy_discard R) W ≈[C] @copy C _ (SF_copy_discard R) W).
      rewrite bimap_id_id, id_left. reflexivity. }
    rewrite <- D, <- (@fork_comp C K m W W W (@id C W) (@id C W) f), !id_left.
    reflexivity.
  - constructor.
  - apply (snd (cols_one _)). exact (col_gain c f (fst (cols_one _) H)).
Qed.

Lemma cols_action {m a b} (t : Term (SFSig R) a b) (f : m ~{C}~> a) :
  columns m a f → columns m b (t ∘[C] f).
Proof.
  revert f. induction t as [k|a b|a b c t IH u J|a b c d t IH u J|a b t]; intros f F.
  - eapply cols_equiv; [|exact F]. symmetry. exact (id_left f).
  - destruct (@cols_split m a b f F) as [P Q].
    eapply cols_equiv; [|exact (snd (cols_pair _ _) (Q,P))].
    symmetry. etransitivity; [apply compose_respects; [reflexivity|exact (@pair_eta m a b f)]|].
    apply pair_swap.
  - eapply cols_equiv; [|exact (IH _ (J _ F))]. exact (@comp_assoc C m a b c t u f).
  - destruct (@cols_split m a c f F) as [P Q].
    eapply cols_equiv; [|exact (snd (cols_pair _ _) (IH _ P,J _ Q))].
    symmetry. etransitivity; [apply compose_respects; [reflexivity|exact (@pair_eta m a c f)]|].
    apply pair_map.
  - apply cols_gen. exact F.
Qed.

Theorem all_columns {m n} (f : m ~{C}~> n) : columns m n f.
Proof.
  eapply cols_equiv; [|exact (cols_action f _ (cols_id m))]. apply id_right.
Qed.

(** Restriction to the first input and to the remaining inputs
    recovers the two parts of a nonempty column. *)
Fixpoint silence (x n : nat) : x ~{C}~> n :=
  match n with
  | 0 => @discard C _ (SF_copy_discard R) x
  | S k => @fork C K x W k (null x) (silence x k)
  end.

Lemma col_silence {m x} (f : m ~{C}~> W) :
  column m f → f ∘ silence x m ≈ null x.
Proof.
  induction m as [|m IH]; cbn [column]; intro H.
  - rewrite H. apply null_comp.
  - destruct H as [a [g [G U]]]. rewrite U. unfold cons. rewrite sum_comp.
    cbn [silence]. unfold hd, tl.
    rewrite <- !comp_assoc, (@exl_fork C K x W m), (@exr_fork C K x W m),
      gain_null, sum_null. exact (IH g G).
Qed.

Definition inject_head (m : nat) : W ~{C}~> S m :=
  @fork C K W W m (@id C W) (silence 1 m).
Definition inject_tail (m : nat) : m ~{C}~> S m :=
  @fork C K m W m (null m) (@id C m).

Lemma read_head {m} a (f : m ~{C}~> W) :
  column m f → cons a f ∘ inject_head m ≈ gain a.
Proof.
  intro H. unfold cons, inject_head, hd, tl.
  rewrite sum_comp, <- !comp_assoc, (@exl_fork C K W W m), (@exr_fork C K W W m),
    id_right, (col_silence f H), sum_null_r. reflexivity.
Qed.

Lemma read_tail {m} a (f : m ~{C}~> W) : cons a f ∘ inject_tail m ≈ f.
Proof.
  unfold cons, inject_tail, hd, tl.
  rewrite sum_comp, <- !comp_assoc, (@exl_fork C K m W m), (@exr_fork C K m W m),
    id_right, gain_null, sum_null. reflexivity.
Qed.
End Linear.

Require Import Category.Construction.PROP.
Require Import Category.Construction.PROP.Functor.
Require Import Category.Instance.Matr.PROP.

(** Only here do we use matrix semantics: precompose by the same
    restrictions on both sides, then read off a single amplifier
    entry. Its setoid equality identifies the raw labels by #842. *)
Section Separation.
Context (R : RigObject) `{L : RigCarrierLeibniz R}.
Local Abbreviation C := (PresentedCat (SFSMT R)).
Local Abbreviation F := (@pf_functor _ _ (SF_semantics R)).
Local Abbreviation K := (SF_cartesian R).
Local Existing Instance SF_cartesian.

Lemma restrict_inputs {m n k : C} (f g : m ~> n) (u : k ~> m) :
  fmap[F] f ≈ fmap[F] g → fmap[F] (f ∘ u) ≈ fmap[F] (g ∘ u).
Proof. intro H. rewrite !fmap_comp, H. reflexivity. Qed.

Lemma separate_column {m} (f g : m ~{C}~> 1) :
  column R m f → column R m g → fmap[F] f ≈ fmap[F] g → f ≈[C] g.
Proof using L R.
  induction m as [|m IH]; cbn [column]; intros P Q H.
  - rewrite P, Q. reflexivity.
  - destruct P as [a [p [P U]]], Q as [b [q [Q V]]].
    rewrite U, V in H |- *.
    pose proof (restrict_inputs _ _ (inject_head R m) H) as A.
    pose proof (restrict_inputs _ _ (inject_tail R m) H) as B.
    rewrite (read_head R a p P), (read_head R b q Q) in A.
    rewrite !read_tail in B.
    assert (e : a = b) by (apply (@rig_equiv_eq R L); exact (A Fin.F1 Fin.F1)).
    subst b. unfold cons, sum. rewrite (IH p q P Q B). reflexivity.
Qed.

Theorem separate_outputs {m n} (f g : m ~{C}~> n) :
  fmap[F] f ≈ fmap[F] g → f ≈[C] g.
Proof using L R.
  induction n as [|n IH]; intro H.
  - etransitivity; [apply SF_terminal|symmetry; apply SF_terminal].
  - etransitivity; [exact (pair_eta R f (a:=1) (b:=n))|].
    symmetry. etransitivity; [exact (pair_eta R g (a:=1) (b:=n))|].
    apply (@fork_respects C K m 1 n).
    + apply separate_column; [apply (fst (cols_one R _)); apply all_columns
        |apply (fst (cols_one R _)); apply all_columns|].
      rewrite !fmap_comp, H. reflexivity.
    + apply IH. rewrite !fmap_comp, H. reflexivity.
Qed.

Definition SF_faithful : @Faithful C (Mat_PROP R) F :=
  @Build_Faithful C (Mat_PROP R) F (@separate_outputs).
End Separation.
