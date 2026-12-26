Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Lists.List.
Require Import Stdlib.Vectors.Fin.
Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Skeleton.
Require Import Category.Functor.Bifunctor.
Require Import Category.Construction.Opposite.
Require Import Category.Construction.Opposite.Monoidal.
Require Import Category.Structure.Cartesian.
Require Import Category.Structure.Cocartesian.
Require Import Category.Structure.Terminal.
Require Import Category.Structure.Initial.
Require Import Category.Structure.Monoidal.
Require Import Category.Structure.Monoidal.Strict.
Require Import Category.Structure.Monoidal.Braided.
Require Import Category.Structure.Monoidal.Symmetric.
Require Import Category.Structure.Monoidal.Internal.Product.
Require Import Category.Construction.PROP.
Require Import Category.Construction.PROP.StrictPROP.
Require Import Category.Instance.FinSet.
Require Import Category.Instance.FinSet.Monoidal.
Require Import Category.Instance.FinSet.Skeleton.
Require Import Category.Instance.Rel.

Local Open Scope nat_scope.

(** * FinRel: finite relations with disjoint union

    Fong and Spivak, Seven Sketches in Compositionality, §5.2.1,
    Example 5.8, footnote 3 and Exercise 5.10 (printed pp. 150–151,
    PDF pp. 162–163, arXiv:1803.05316v3).  Restrict [Rel] to [Fin.t]:
    all Prop-valued relations are allowed, not just decidable ones.
    Equivalence is pointwise bi-implication.  The book writes the first
    relation first; its composite of [R] then [S] is [S ∘ R] here.

    Disjoint union is the categorical coproduct. The strict associator
    and unitors are transported diagonals, not definitional arithmetic on
    open terms. The examples decide membership in the actual PROP tensor
    using the two-block formula, without deciding arbitrary relations. *)

Definition FinRel : Category := {|
  obj := nat;
  hom := fun m n => Fin.t m ~{Rel}~> Fin.t n;
  homset := fun m n => @homset Rel (Fin.t m) (Fin.t n);
  id := fun m => @id Rel (Fin.t m);
  compose := fun m n p => @compose Rel (Fin.t m) (Fin.t n) (Fin.t p);
  compose_respects := fun _ _ _ => @compose_respects Rel _ _ _;
  id_left := fun _ _ => @id_left Rel _ _;
  id_right := fun _ _ => @id_right Rel _ _;
  comp_assoc := fun _ _ _ _ => @comp_assoc Rel _ _ _ _;
  comp_assoc_sym := fun _ _ _ _ => @comp_assoc_sym Rel _ _ _ _
|}.

#[local] Obligation Tactic := idtac.

Program Definition FinRel_to_Rel : FinRel ⟶ Rel := {|
  fobj := Fin.t;
  fmap := fun _ _ R => R
|}.
Next Obligation. intros m n R S H; exact H. Qed.
Next Obligation. intro m; reflexivity. Qed.
Next Obligation. intros m n p R S; reflexivity. Qed.

#[export] Program Instance FinRel_to_Rel_Full : Full FinRel_to_Rel := {|
  prefmap := fun _ _ R => R
|}.
Next Obligation. intros m n R; reflexivity. Qed.
#[export] Instance FinRel_to_Rel_Faithful : Faithful FinRel_to_Rel.
Proof. constructor; intros m n R S H; exact H. Qed.

Lemma FinRel_id_iff {n} (i j : Fin.t n) : @id FinRel n i j <-> i = j.
Proof. split; intro H; destruct H; constructor. Qed.

(** Relational inverses give actual inverse functions for the purpose
    of comparing cardinalities.  The finite selection stays in Prop. *)
Local Lemma finrel_select {m n} (R : Fin.t m -> Fin.t n -> Prop) :
  (forall i, exists j, R i j)%type ->
  (exists f : Fin.t m -> Fin.t n, forall i, R i (f i))%type.
Proof.
  induction m as [|m IH]; intro H.
  - exists (Fin.case0 (fun _ => Fin.t n)); intro i; inversion i.
  - destruct (H Fin.F1) as [y Hy].
    destruct (IH (fun i => R (Fin.FS i)) (fun i => H (Fin.FS i))) as [f Hf].
    exists (fun i => Fin.caseS' i (fun _ => Fin.t n) y f).
    intro i; pattern i; refine (Fin.caseS' i _ Hy Hf).
Qed.

Theorem FinRel_Skeletal : Skeletal FinRel.
Proof.
  intros m n e.
  destruct (@finrel_select m n (fun i j => to e i j ∧ from e j i)
    (fun i => snd (iso_from_to e i i) (proj2 (FinRel_id_iff i i) eq_refl))) as [f Hf].
  destruct (@finrel_select n m (fun j i => from e j i ∧ to e i j)
    (fun j => snd (iso_to_from e j j) (proj2 (FinRel_id_iff j j) eq_refl))) as [g Hg].
  apply (fin_bijection_index f g).
  - intro j. symmetry; apply FinRel_id_iff, (fst (iso_to_from e _ _)).
    exists (g j); split; [apply Hg | apply Hf].
  - intro i. symmetry; apply FinRel_id_iff, (fst (iso_from_to e _ _)).
    exists (f i); split; [apply Hf | apply Hg].
Qed.

(** ** Disjoint union as coproduct

    The injections are graphs.  Copairing inspects the source tag;
    after composing with the injections this gives the two diagonal
    blocks of the tensor. *)
#[export] Instance FinRel_Initial : Initial FinRel :=
  @Build_Terminal (FinRel^op) 0%nat (fun _ _ _ => False)
    ltac:(intros x f g i; inversion i).

#[export] Program Instance FinRel_Cocartesian : @Cocartesian FinRel := {|
  product_obj := Nat.add;
  fork := fun x y z (R : y ~{FinRel}~> x) (S : z ~{FinRel}~> x) p =>
    match @fin_split y z p with
    | Datatypes.inl i => R i
    | Datatypes.inr j => S j
    end;
  exl := fun x y i j => Fin.L y i = j;
  exr := fun x y i j => Fin.R x i = j
|}.
Next Obligation.
  intros x y z R R' HR S S' HS p q; cbn.
  destruct (@fin_split y z p) as [i|j]; [exact (HR i q) | exact (HS j q)].
Qed.
Next Obligation.
  intros x y z R S T; cbn; split.
  - intro H; split; intros i j.
    + specialize (H (Fin.L z i) j); rewrite fin_split_L in H.
      split.
      * intros [k [<- Hk]]; now apply H.
      * intro Hk; exists (Fin.L z i); split; [reflexivity | now apply H].
    + specialize (H (Fin.R y i) j); rewrite fin_split_R in H.
      split.
      * intros [k [<- Hk]]; now apply H.
      * intro Hk; exists (Fin.R y i); split; [reflexivity | now apply H].
  - intros [HL HR] p q.
    rewrite <- (@fin_join_split y z p), fin_split_join.
    destruct (@fin_split y z p) as [i|i]; cbn; split.
    + intro H; apply (HL i q); exists (Fin.L z i); now split.
    + intro H; apply (HL i q) in H; destruct H as [k [<- Hk]]; exact Hk.
    + intro H; apply (HR i q); exists (Fin.R y i); now split.
    + intro H; apply (HR i q) in H; destruct H as [k [<- Hk]]; exact Hk.
Qed.

(** As for [FinSet], dualize the cartesian tower on the opposite. *)
Definition FinRel_Monoidal : @Monoidal FinRel :=
  @Monoidal_op (FinRel^op) (@CC_Monoidal (FinRel^op) FinRel_Cocartesian FinRel_Initial).
Definition FinRel_BraidedMonoidal : @BraidedMonoidal FinRel :=
  @Braided_op (FinRel^op) (@CC_BraidedMonoidal (FinRel^op) FinRel_Cocartesian FinRel_Initial).
Definition FinRel_SymmetricMonoidal : @SymmetricMonoidal FinRel :=
  @Symmetric_op (FinRel^op) (@CC_SymmetricMonoidal (FinRel^op) FinRel_Cocartesian FinRel_Initial).

(** The transported diagonal is the graph of the transported identity
    function.  Thus the strictness proofs on [FinSet] supply precisely
    the equalities of positions needed here. *)
Local Lemma finrel_transport {m n : nat} (e : m = n) (i : Fin.t m) (j : Fin.t n) :
  (match e in _ = q return (m ~{FinRel}~> q) with
   | eq_refl => @id FinRel m end) i j ↔
  (match e in _ = q return (m ~{FinSet}~> q) with
   | eq_refl => @id FinSet m end) i = j.
Proof. destruct e; split; apply FinRel_id_iff. Qed.

Program Definition FinRel_StrictMonoidal : @StrictMonoidal FinRel := {|
  strict_is_monoidal := FinRel_Monoidal;
  strict_assoc_obj := fun x y z => eq_sym (Nat.add_assoc x y z);
  strict_unit_left_obj := fun _ => eq_refl;
  strict_unit_right_obj := fun x => Nat.add_0_r x
|}.
Next Obligation.
  intros x y z i j.
  pose proof (@strict_assoc_to FinSet FinSet_StrictMonoidal x y z i) as H.
  transitivity (to (@tensor_assoc FinSet FinSet_Monoidal x y z) i = j).
  - cbn. destruct (@fin_split (x + y) z i) as [k|k].
    + destruct (@fin_split x y k); [reflexivity |].
      split; [intros [w [<- E]]; exact E | intro E; eexists; now split].
    + split; [intros [w [<- E]]; exact E | intro E; eexists; now split].
  - cbn in H |- *; rewrite H. symmetry; apply finrel_transport.
Qed.
Next Obligation. intro x; reflexivity. Qed.
Next Obligation.
  intros x i j.
  pose proof (@strict_unit_right_to FinSet FinSet_StrictMonoidal x i) as H.
  transitivity (to (@unit_right FinSet FinSet_Monoidal x) i = j).
  - cbn; destruct (@fin_split x 0 i) as [k|k].
    + split; apply FinRel_id_iff.
    + inversion k.
  - cbn in H |- *; rewrite H. symmetry; apply finrel_transport.
Qed.

#[export] Existing Instance FinRel_Monoidal.
#[export] Existing Instance FinRel_BraidedMonoidal.
#[export] Existing Instance FinRel_SymmetricMonoidal.
#[export] Existing Instance FinRel_StrictMonoidal.

Definition FinRel_PROP : PROP := {|
  prop_cat := FinRel;
  prop_strict := FinRel_StrictMonoidal;
  prop_symmetric := FinRel_SymmetricMonoidal;
  prop_monoidal_coherence := eq_refl;
  prop_of_nat := fun n => n;
  prop_unit_zero := eq_refl;
  prop_tensor_plus := fun _ _ => eq_refl
|}.
#[export] Instance FinRel_StrictPROP : @StrictPROP FinRel_PROP.
Proof.
  refine {| prop_of_nat_bijective := _ |}; intro x.
  refine {| unique_obj := x; unique_property := eq_refl; uniqueness := _ |}.
  intros n E; symmetry; exact E.
Defined.

(** ** Exercise 5.10: the five data, projected from the actual PROP *)
Definition FinRel_prop_data := prop_book_data FinRel_PROP.
Definition FinRel_prop_hom (m n : nat) := @phom FinRel_prop_data m n.
Definition FinRel_prop_id (n : nat) := @pid FinRel_prop_data n.
Definition FinRel_prop_sym (m n : nat) := @psym FinRel_prop_data m n.
Definition FinRel_prop_comp {m n p} (R : FinRel_prop_hom m n) (S : FinRel_prop_hom n p) :=
  @pcomp FinRel_prop_data m n p R S.
Definition FinRel_prop_tensor {a b c d} (R : FinRel_prop_hom a b) (S : FinRel_prop_hom c d) :=
  @ptensor FinRel_prop_data a b c d R S.

(* The casts in the generic PROP operations reduce to diagonal relations;
   composing with them is a setoid identity, not a definitional identity. *)
Local Lemma finrel_uncast {m n} (R : m ~{FinRel}~> n) :
  id ∘ R ∘ id ≈ R.
Proof. now rewrite id_left, id_right. Qed.

Lemma FinRel_prop_sym_is_paws (m n : nat) :
  FinRel_prop_sym m n ≈[FinRel] @paws FinRel FinRel_Cocartesian m n.
Proof. apply finrel_uncast. Qed.

Lemma FinRel_prop_sym_left {m n} (i : Fin.t m) (j : Fin.t (n + m)) :
  FinRel_prop_sym m n (Fin.L n i) j <-> Fin.R n i = j.
Proof.
  pose proof (FinRel_prop_sym_is_paws m n (Fin.L n i) j) as H.
  cbn in H; rewrite fin_split_L in H; split; apply H.
Qed.
Lemma FinRel_prop_sym_right {m n} (i : Fin.t n) (j : Fin.t (n + m)) :
  FinRel_prop_sym m n (Fin.R m i) j <-> Fin.L m i = j.
Proof.
  pose proof (FinRel_prop_sym_is_paws m n (Fin.R m i) j) as H.
  cbn in H; rewrite fin_split_R in H; split; apply H.
Qed.

Lemma FinRel_prop_comp_iff {m n p} (R : FinRel_prop_hom m n) (S : FinRel_prop_hom n p)
    (i : Fin.t m) (k : Fin.t p) :
  FinRel_prop_comp R S i k <-> (exists j : Fin.t n, R i j /\ S j k)%type.
Proof. split; intros [j [Hr Hs]]; exists j; now split. Qed.

Lemma FinRel_prop_tensor_is_cover {a b c d} (R : FinRel_prop_hom a b) (S : FinRel_prop_hom c d) :
  FinRel_prop_tensor R S ≈[FinRel] @cover FinRel FinRel_Cocartesian a b c d R S.
Proof. apply finrel_uncast. Qed.

(** Footnote 3: both cross-blocks are empty. *)
Lemma FinRel_prop_tensor_blocks {a b c d} (R : FinRel_prop_hom a b) (S : FinRel_prop_hom c d)
    (i : Fin.t (a + c)) (j : Fin.t (b + d)) :
  FinRel_prop_tensor R S i j <->
  match @fin_split a c i, @fin_split b d j with
  | Datatypes.inl x, Datatypes.inl y => R x y
  | Datatypes.inr x, Datatypes.inr y => S x y
  | _, _ => False
  end.
Proof.
  transitivity (@cover FinRel FinRel_Cocartesian a b c d R S i j).
  { split; apply (FinRel_prop_tensor_is_cover R S i j). }
  cbn; destruct (@fin_split a c i) as [x|x]; split.
  - intros [y [Hr <-]]; now rewrite fin_split_L.
  - rewrite <- (@fin_join_split b d j), fin_split_join.
    destruct (@fin_split b d j) as [y|y]; [intro Hr; exists y; now split | contradiction].
  - intros [y [Hs <-]]; now rewrite fin_split_R.
  - rewrite <- (@fin_join_split b d j), fin_split_join.
    destruct (@fin_split b d j) as [y|y]; [contradiction | intro Hs; exists y; now split].
Qed.

(** ** The picture in Example 5.8

    Read from top to bottom, the left relation connects input 1 to both
    outputs. The right connects inputs 1 and 3 to its sole output. The
    tables list all pairs, one row per input, in [fin_enum] order. *)
Definition finrel_ex58_left : FinRel_prop_hom 2 2 := fun i _ => i = Fin.F1.
Definition finrel_ex58_right : FinRel_prop_hom 3 1 := fun i _ => i <> Fin.FS Fin.F1.
Definition finrel_ex58_tensor : FinRel_prop_hom 5 3 :=
  FinRel_prop_tensor finrel_ex58_left finrel_ex58_right.

Local Definition finrel_dec {m n} (R : FinRel_prop_hom m n) :=
  forall i j, {R i j} + {~ R i j}.
Local Definition finrel_tensor_dec {a b c d} (R : FinRel_prop_hom a b) (S : FinRel_prop_hom c d)
    (decR : finrel_dec R) (decS : finrel_dec S) : finrel_dec (FinRel_prop_tensor R S).
Proof.
  intros i j.
  pose proof (FinRel_prop_tensor_blocks R S i j) as H.
  destruct (@fin_split a c i) as [x|x], (@fin_split b d j) as [y|y].
  - destruct (decR x y); [left; now apply H | right; now rewrite H].
  - right; exact (proj1 H).
  - right; exact (proj1 H).
  - destruct (decS x y); [left; now apply H | right; now rewrite H].
Defined.

Local Definition finrel_table {m n} {R : FinRel_prop_hom m n} (dec : finrel_dec R) :=
  List.map (fun i => List.map (fun j => if dec i j then true else false) (fin_enum n))
    (fin_enum m).
Local Definition finrel_ex58_left_dec : finrel_dec finrel_ex58_left :=
  fun i _ => Fin.eq_dec i Fin.F1.
Local Definition finrel_ex58_right_dec : finrel_dec finrel_ex58_right.
Proof.
  intros i j; unfold finrel_ex58_right.
  destruct (Fin.eq_dec i (Fin.FS Fin.F1)); [right | left]; auto.
Defined.

Import ListNotations.
Example finrel_ex58_left_values : finrel_table finrel_ex58_left_dec =
  [[true; true]; [false; false]] := eq_refl.
Example finrel_ex58_right_values : finrel_table finrel_ex58_right_dec =
  [[true]; [false]; [true]] := eq_refl.
Example finrel_ex58_tensor_values :
  finrel_table (R := finrel_ex58_tensor)
    (finrel_tensor_dec _ _ finrel_ex58_left_dec finrel_ex58_right_dec) =
  [[true; true; false]; [false; false; false]; [false; false; true];
   [false; false; false]; [false; false; true]] := eq_refl.
