Require Import Category.Lib.
Require Import Category.Functor.Bifunctor.
Require Import Category.Structure.Monoidal.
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
Require Import Category.Construction.PROP.Signature.
Require Import Category.Construction.PROP.Tietze.
Require Import Category.Instance.Mat.Underlying.
Require Import Category.Instance.Rel.Rig.
Require Import Category.Instance.SignalFlow.Semantics.
Require Import Category.Instance.Rel.Rig.Converse.

(** * Behaviors of signal-flow graphs (Seven Sketches §5.4.3)

    The simplified syntax uses #842’s [RigCarrierLeibniz] convention for
    amplifiers. The copaired valuation, free extension and Exercise 5.77
    compute for any rig. As for #844, uniqueness requires preservation
    of symmetry, not just the two laws of [PROPFunctor]. *)
Section Behavior.
Context (R : RigObject).
Local Abbreviation P := (RelR_PROP R).
Local Abbreviation S := (SFSig R).
Local Abbreviation V := (vectors R).

#[local] Instance RelR_HomEqProp : HomEqProp P :=
  Build_HomEqProp P (fun m n f g => forall x y, iff (f x y) (g x y))
    (fun _ _ _ _ H => H) (fun _ _ _ _ H => H).
#[local] Instance RelR_ObjDecEq : ObjDecEq P := Nat.eq_dec.

Definition forward : Valuation P S :=
  fun m n g => fmap[matrix_graph R] (signal_table R m n g).
Definition backward : Valuation P (Op_Sig S) :=
  fun m n g => RelR_converse R (forward n m g).

(** (5.81): keep the two copies disjoint even at arity (1,1). *)
Definition plus_sig := Sum_Sig S (Op_Sig S).
Definition behavior_table : Valuation P plus_sig := copair_val forward backward.

Context `{L : RigCarrierLeibniz R}.
Definition SFGplus : PROP := FreePROP plus_sig.
Definition include_simple : PROPFunctor (SFG R) SFGplus :=
  PROPFunctor_of_RelabelFunctor sig_inl.
Definition mirror {m n} (g : S m n) : Term plus_sig n m :=
  T_gen (sig_inr n m g).

Lemma mirror_amp_respects (a b : carrier (rig_setoid R)) (E : a ≈ b) :
  mirror (SF_amp R a) ≈[SFGplus] mirror (SF_amp R b).
Proof using Type L. destruct (rig_equiv_eq a b E). reflexivity. Qed.

(** Package InterpF directly: PROPFunctor_of_InterpF would identify
    the hom level of the syntax with that of the predicates. *)
Definition SFGplus_behavior : PROPFunctor SFGplus P.
Proof.
  refine (@Build_PROPFunctor SFGplus P (InterpF plus_sig P behavior_table)
    (fun _ => eq_refl) _).
  intros a b c d f g.
  change ((@id (RelR R) (b+d)%nat ∘[RelR R]
        parallel R (interp P plus_sig behavior_table f) (interp P plus_sig behavior_table g)
        ∘[RelR R] id) ∘[RelR R] id ≈ id ∘[RelR R]
        parallel R (interp P plus_sig behavior_table f) (interp P plus_sig behavior_table g)).
  rewrite !id_right; reflexivity.
Defined.
Definition behavior_plus {m n} (t : Term plus_sig m n) : RelHom R m n :=
  @fmap SFGplus P SFGplus_behavior m n t.

(** (5.75): the graph of right multiplication by the signal matrix. *)
Definition behavior {m n} (t : Term S m n) : RelHom R m n :=
  graph R (act R (signal_matrix R t)).

(** Compose on arrows explicitly because [Compose] shares all three
    hom universes, unlike the two functors being composed. *)
Definition behavior_functor : SFG R ⟶ P.
Proof.
  refine (@Build_Functor (SFG R) P (fun n => n) (@behavior) _ _ _).
  - intros m n f g E. exact (@fmap_respects _ _ (matrix_graph R) _ _ _ _
      (@fmap_respects _ _ (SFG_semantics R) _ _ _ _ E)).
  - intro n. exact (@fmap_id _ _ (matrix_graph R) n).
  - intros m n p g f. exact (@fmap_comp _ _ (matrix_graph R) _ _ _
      (signal_matrix R g) (signal_matrix R f)).
Defined.

Definition SFG_behavior : PROPFunctor (SFG R) P.
Proof.
  refine (@Build_PROPFunctor (SFG R) P behavior_functor (fun _ => eq_refl) _).
  intros a b c d f g.
  change (behavior (T_tens f g) ∘[RelR R] id ≈ id ∘[RelR R] parallel R (behavior f) (behavior g)).
  rewrite id_right, id_left.
  etransitivity; [exact (@fmap_respects _ _ (matrix_graph R) _ _ _ _ (signal_tensor R f g))|].
  exact (graph_tensor R (signal_matrix R f) (signal_matrix R g)).
Defined.

Lemma behavior_composite {m n} (t : Term S m n) :
  behavior t ≈[RelR R] fmap[Mat_RelR R] (fmap[SFG_semantics R] t).
Proof. reflexivity. Qed.

Lemma behavior_comp {m n p} (f : Term S m n) (g : Term S n p) :
  behavior (T_comp g f) ≈[RelR R] behavior g ∘[RelR R] behavior f.
Proof. exact (@fmap_comp _ _ SFG_behavior _ _ _ g f). Qed.

(** (5.76): a mirrored icon exchanges inputs and outputs. *)
Lemma mirror_behavior {m n} (g : S m n) :
  behavior_plus (mirror g) ≈[RelR R] RelR_converse R (behavior (T_gen g)).
Proof. reflexivity. Qed.

(** At a shared hom level, use the library’s strict symmetric
    universal property with the canonical comparison maps. *)
Definition extends_behavior (G : PROPFunctor SFGplus P) : Type :=
  SymmetricStrict plus_sig P G (pf_strict G) *
  (forall m n (g : plus_sig m n),
    fmap[G] (T_gen g) ≈ hom_cast (eq_sym (@pf_obj _ _ G m))
      (eq_sym (@pf_obj _ _ G n)) (behavior_table m n g)).

Lemma behavior_extends : extends_behavior SFGplus_behavior.
Proof.
  split; [|intros; reflexivity].
  intros m n.
  pose proof (InterpF_SymmetricStrict plus_sig P behavior_table m n) as E.
  cbn in E |- *.
  rewrite (id_cast_irr (pf_ap_path SFGplus_behavior m n) (@prop_tensor_plus P m n)),
    (id_cast_irr (pf_ap_path SFGplus_behavior n m) (@prop_tensor_plus P n m)).
  exact E.
Qed.

Theorem SFGplus_behavior_unique (G : PROPFunctor SFGplus P)
    (ext : extends_behavior G) m n (t : Term plus_sig m n) :
  fmap[G] t ≈ hom_cast (eq_sym (@pf_obj _ _ G m)) (eq_sym (@pf_obj _ _ G n))
    (behavior_plus t).
Proof.
  exact (interp_unique plus_sig P behavior_table G (pf_strict G)
    (fst ext) (@pf_obj _ _ G) (snd ext) m n t).
Qed.

(** The underlying valuation does not need Leibniz equality of labels.
    This form also applies to diagrams over a field with setoid equality. *)
Definition row_matrix {m n} (g : Term S m n) : Matrix R m n :=
  interp (Mat_PROP R) S (signal_table R) g.

Lemma forward_graph {m n} (g : Term S m n) :
  interp P S forward g ≈[RelR R] graph R (act R (row_matrix g)).
Proof.
  induction g; cbn [interp].
  - symmetry. exact (@fmap_id _ _ (matrix_graph R) _).
  - change (id ∘[RelR R] fmap[matrix_graph R] (Mat_braid R m n) ∘[RelR R] id ≈[RelR R]
      graph R (act R (row_matrix (T_braid m n)))).
    rewrite id_left, id_right. symmetry.
    exact (@fmap_respects _ _ (matrix_graph R) _ _ _ _ (prop_Mat_braid R m n)).
  - rewrite IHg1, IHg2. symmetry. exact (@fmap_comp _ _ (matrix_graph R) _ _ _
      (row_matrix g1) (row_matrix g2)).
  - change (id ∘[RelR R] parallel R (interp (RelR_PROP R) S (forward) g1)
      (interp (RelR_PROP R) S (forward) g2) ∘[RelR R] id ≈[RelR R]
      graph R (act R (row_matrix (T_tens g1 g2)))).
    rewrite id_left, id_right.
    etransitivity; [exact (@fmap_respects _ _ (rel_tensor R) (m1,m2) (n1,n2)
      (interp (RelR_PROP R) S (forward) g1,interp (RelR_PROP R) S (forward) g2)
      (graph R (act R (row_matrix g1)),graph R (act R (row_matrix g2))) (IHg1,IHg2))|].
    symmetry. etransitivity; [exact (@fmap_respects _ _ (matrix_graph R) _ _ _ _
      (prop_direct_sum R (row_matrix g1) (row_matrix g2)))|].
    exact (graph_tensor R (row_matrix g1) (row_matrix g2)).
  - reflexivity.
Qed.

Lemma behavior_interp {m n} (t : Term S m n) :
    interp P S forward t ≈[RelR R] behavior t.
Proof. exact (forward_graph t). Qed.

Theorem behavior_agrees {m n} (t : Term S m n) :
    behavior_plus (fmap[include_simple] t) ≈[RelR R] behavior t.
Proof.
  etransitivity; [exact (interp_copair_inl forward backward t)|apply behavior_interp].
Qed.

(** The strict comparison API above shares a hom universe. For a small
    signature and a larger relational target, spell out preservation
    of the named braids instead, using the tensor square of G. *)
Definition matches {m n} (G : PROPFunctor SFGplus P) (t : Term plus_sig m n) :=
  fmap[G] t ≈ hom_cast (eq_sym (@pf_obj _ _ G m)) (eq_sym (@pf_obj _ _ G n))
    (behavior_plus t).

Theorem behavior_unique_named (G : PROPFunctor SFGplus P)
    (gen : forall m n (g : plus_sig m n), matches G (T_gen g))
    (swap : forall m n, matches G (T_braid m n))
    m n (t : Term plus_sig m n) : matches G t.
Proof.
  induction t as [k|a b|a b c g Hg f Hf|a b c d f Hf g Hg|a b g].
  - unfold matches. change (fmap[G] (T_id k) ≈ hom_cast (eq_sym (@pf_obj _ _ G k))
      (eq_sym (@pf_obj _ _ G k)) (@id P k)).
    rewrite hom_cast_id. exact (@fmap_id _ _ G k).
  - apply swap.
  - unfold matches in *. etransitivity; [exact (@fmap_comp _ _ G a b c g f)|].
    rewrite Hg, Hf, hom_cast_comp. reflexivity.
  - unfold matches in *.
    etransitivity.
    + exact (comp_cast_shift (named_tensor_path G (@pf_obj _ _ G) a c) _ _
        (@pf_tensor _ _ G a b c d f g)).
    + rewrite Hf, Hg, (bimap_hom_cast P).
      unfold behavior_plus. cbn [fmap SFGplus_behavior pf_functor InterpF interp].
      unfold prop_tensor_hom. rewrite !hom_cast_decompose, !id_cast_conj_fuse.
      apply id_cast_conj_irr.
  - apply gen.
Qed.

Lemma behavior_named_extends m n (t : Term plus_sig m n) : matches SFGplus_behavior t.
Proof. unfold matches. reflexivity. Qed.

(** Exercise 5.77: the reversed addition icon relates x to all
    decompositions y + z of x. The reversed copy icon accepts just
    the pairs (x,x), returning their common value. *)
Local Abbreviation first := (@Fin.F1 0).
Local Abbreviation lo := (@Fin.F1 1).
Local Abbreviation hi := (Fin.FS first).

Lemma reversed_add (x : V 1) (yz : V 2) :
  iff (behavior_plus (mirror (SF_add R)) x yz)
      (pequiv (rig_add R (yz lo) (yz hi)) (x first)).
Proof.
  change (iff (forward 2%nat 1%nat (SF_add R) yz x)
    (pequiv (rig_add R (yz lo) (yz hi)) (x first))).
  split.
  - intro E. apply pequiv_from. pose proof (vout R E first) as H.
    cbn in H. now rewrite !rig_mul_one_r, rig_add_zero_r in H.
  - intro E. apply (vin R). intro i.
    cbn. rewrite !rig_mul_one_r, rig_add_zero_r.
    assert (H : i = first).
    { refine (Fin.caseS' i (fun j => j = first) eq_refl _).
      intro k. inversion k. }
    rewrite H. apply pequiv_to, E.
Qed.

Lemma reversed_copy (yz : V 2) (x : V 1) :
  iff (behavior_plus (mirror (SF_copy R)) yz x)
      (and (pequiv (yz lo) (x first)) (pequiv (yz hi) (x first))).
Proof.
  change (iff (forward 1%nat 2%nat (SF_copy R) x yz)
    (and (pequiv (yz lo) (x first)) (pequiv (yz hi) (x first)))).
  split.
  - intro E. split; apply pequiv_from; symmetry.
    + pose proof (vout R E lo) as H. cbn in H. now rewrite rig_mul_one_r, rig_add_zero_r in H.
    + pose proof (vout R E hi) as H. cbn in H. now rewrite rig_mul_one_r, rig_add_zero_r in H.
  - intros [H K]. apply (vin R). intro i. cbn. rewrite rig_mul_one_r, rig_add_zero_r.
    symmetry. apply pequiv_to.
    refine (Fin.caseS' i (fun j => pequiv (yz j) (x first)) H _).
    intro k. refine (Fin.caseS' k (fun j => pequiv (yz (Fin.FS j)) (x first)) K _).
    intro l. inversion l.
Qed.

Theorem exercise_5_77 (x : V 1) (yz : V 2) :
  and (iff (behavior_plus (mirror (SF_add R)) x yz)
           (pequiv (rig_add R (yz lo) (yz hi)) (x first)))
      (iff (behavior_plus (mirror (SF_copy R)) yz x)
           (and (pequiv (yz lo) (x first)) (pequiv (yz hi) (x first)))).
Proof. split; [apply reversed_add|apply reversed_copy]. Qed.
End Behavior.

(** These applications guard the distinct hom levels of terms and relations. *)
Check (SFGplus_behavior Nat_Rig).
Check (behavior_unique_named Nat_Rig).
Check (@behavior_agrees Nat_Rig Nat_RigCarrierLeibniz).
Check (exercise_5_77 Nat_Rig).
