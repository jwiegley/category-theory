Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Functor.Bifunctor.
Require Import Category.Construction.Opposite.
Require Import Category.Construction.Opposite.Monoidal.
Require Import Category.Structure.Cartesian.
Require Import Category.Structure.Terminal.
Require Import Category.Structure.Monoidal.
Require Import Category.Structure.Monoidal.Strict.
Require Import Category.Structure.Monoidal.Braided.
Require Import Category.Structure.Monoidal.Symmetric.
Require Import Category.Structure.Monoidal.Internal.Product.
Require Import Category.Construction.PROP.
Require Import Category.Construction.PROP.StrictPROP.
Require Import Category.Instance.Cat.
Require Import Category.Instance.FinSet.
Require Import Category.Instance.FinSet.Monoidal.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Matr.
Require Import Category.Theory.Algebra.Rig.
Require Import Stdlib.Arith.PeanoNat.
Local Open Scope nat_scope.

(** * The matrix PROP (Seven Sketches §5.3.3)

    In Remark 5.49 the input is a row vector: an arrow m → n has m
    rows and n columns. Thus [Mat] is exactly the opposite of [Matr],
    not another implementation of multiplication. Its category laws use
    [fin_sum_swap] and Kronecker collapse unchanged. Transposition back
    to the column convention requires commutation of scalar products.

    We construct products in [Matr] by stacking rows. Dually these are
    coproducts in [Mat], so the library's canonical symmetric monoidal
    structure gives block sum and the exchange permutation. *)
Section Matrices.
Context (R : RigObject).
Definition Mat : Category := (Matr R)^op.

Lemma Mat_compose_is_book_semicolon {m n p : nat} (f : m ~{Mat}~> n) (g : n ~{Mat}~> p)
    (i : Fin.t m) (j : Fin.t p) :
  (g ∘[Mat] f) i j ≈ fin_sum R (fun k => rig_mul R (f i k) (g k j)).
Proof. reflexivity. Qed.

Example Mat_compose_Proper (m n p : nat) :
  Proper (equiv ==> equiv ==> equiv) (@compose Mat m n p) :=
  @compose_respects Mat m n p.

Definition Mat_transpose_iso (comm : forall a b, rig_mul R a b ≈ rig_mul R b a) :
  Mat ≅[Cat] (Mat^op) := iso_sym (Matr_transpose_iso R comm).

Definition row_stack {a b c : nat} (f : Matrix R a c) (g : Matrix R b c) :
    Matrix R (a+b) c := fun i =>
  match fin_split i with Datatypes.inl x => f x | Datatypes.inr y => g y end.

Definition row_select {m n : nat} (s : Fin.t m → Fin.t n) : Matrix R m n :=
  fun i j => delta R (s i) j.

Lemma select_row {a b c : nat} (s : Fin.t a → Fin.t b) (f : Matrix R b c) i j :
  (@compose Mat a b c f (row_select s)) i j ≈ f (s i) j.
Proof. exact (fin_sum_delta_l R (s i) (fun k => f k j)). Qed.

Definition Matr_Cartesian : @Cartesian (Matr R).
Proof.
  unshelve refine (@Build_Cartesian (Matr R) Nat.add
    (fun x y z => @row_stack y z x)
    (fun x y => row_select (@Fin.L x y)) (fun x y => row_select (@Fin.R y x)) _ _).
  - intros x y z f f' E g g' F i j. unfold row_stack.
    destruct (fin_split i); [apply E | apply F].
  - intros x y z f g h. split.
    + intro E. split; intros i j.
      * etransitivity; [apply select_row |]. etransitivity; [apply E |].
        unfold row_stack. rewrite fin_split_L. reflexivity.
      * etransitivity; [apply select_row |]. etransitivity; [apply E |].
        unfold row_stack. rewrite fin_split_R. reflexivity.
    + intros [E F] i j. rewrite <- (fin_join_split i). unfold row_stack.
      rewrite fin_split_join. destruct (fin_split i) as [k|k].
      * etransitivity; [symmetry; exact (select_row (Fin.L z) h k j) | exact (E k j)].
      * etransitivity; [symmetry; exact (select_row (Fin.R y) h k j) | exact (F k j)].
Defined.

Definition Matr_Terminal : @Terminal (Matr R).
Proof.
  unshelve refine (@Build_Terminal (Matr R) 0 (fun _ _ _ => rig_zero R) _).
  intros x f g i. exact (Fin.case0 (fun k => forall j, f k j ≈ g k j) i).
Defined.

Definition Mat_Monoidal : @Monoidal Mat :=
  @Monoidal_op (Matr R) (@CC_Monoidal (Matr R) Matr_Cartesian Matr_Terminal).
Definition Mat_Symmetric : @SymmetricMonoidal Mat :=
  @Symmetric_op (Matr R) (@CC_SymmetricMonoidal (Matr R) Matr_Cartesian Matr_Terminal).

(** Transporting the matrix identity amounts to transporting the index
    of its unique selected column. This lets us reuse FinSet's proofs
    that reassociation and unit removal preserve finite positions. *)
Local Lemma transport_delta {a b : nat} (e : a = b) (i : Fin.t a) (j : Fin.t b) :
  delta R (match e in _ = t return Fin.t a → Fin.t t with eq_refl => fun x => x end i) j ≈
  (match e in _ = t return a ~{Mat}~> t with eq_refl => @id Mat a end) i j.
Proof. destruct e. reflexivity. Qed.

Definition Mat_Strict : @StrictMonoidal Mat.
Proof.
  unshelve refine (@Build_StrictMonoidal Mat Mat_Monoidal
    (fun a b c => eq_sym (Nat.add_assoc a b c)) (fun _ => eq_refl) Nat.add_0_r _ _ _).
  - intros a b c i j. etransitivity; [|apply transport_delta].
    rewrite <- (@strict_assoc_to FinSet FinSet_StrictMonoidal a b c i).
    cbn. unfold row_stack, row_select.
    destruct (@fin_split (a+b) c i) as [ab|k].
    + destruct (@fin_split a b ab) as [k|k]; [reflexivity |].
      exact (fin_sum_delta_l R (Fin.L c k) (fun l => delta R (Fin.R a l) j)).
    + exact (fin_sum_delta_l R (Fin.R b k) (fun l => delta R (Fin.R a l) j)).
  - intros a i j. reflexivity.
  - intros a i j. etransitivity; [|apply transport_delta].
    rewrite <- (@strict_unit_right_to FinSet FinSet_StrictMonoidal a i).
    cbn. unfold row_stack. destruct (@fin_split a 0 i) as [k|k].
    + reflexivity.
    + inversion k.
Defined.

Definition Mat_PROP : PROP := {|
  prop_cat := Mat;
  prop_strict := Mat_Strict;
  prop_symmetric := Mat_Symmetric;
  prop_monoidal_coherence := eq_refl;
  prop_of_nat := fun n => n;
  prop_unit_zero := eq_refl;
  prop_tensor_plus := fun _ _ => eq_refl
|}.

#[export] Instance Mat_StrictPROP : @StrictPROP Mat_PROP.
Proof.
  refine {| prop_of_nat_bijective := _ |}. intro x.
  refine {| unique_obj := x; unique_property := eq_refl; uniqueness := _ |}.
  intros n E. symmetry. exact E.
Defined.

Definition direct_sum {a b c d : nat} (f : Matrix R a b) (g : Matrix R c d) :
  Matrix R (a+c) (b+d) := @bimap Mat Mat Mat (@tensor Mat Mat_Monoidal) a b c d f g.

Lemma prop_direct_sum {a b c d : nat} (f : Matrix R a b) (g : Matrix R c d) :
  @ptensor (prop_book_data Mat_PROP) a b c d f g ≈[Mat] direct_sum f g.
Proof.
  change (@compose Mat _ _ _ (@compose Mat _ _ _ (@id Mat (b+d)) (direct_sum f g))
    (@id Mat (a+c)) ≈[Mat] direct_sum f g).
  etransitivity; [apply id_right | apply id_left].
Qed.

Local Lemma delta_injection {a b : nat} (s : Fin.t a → Fin.t b)
    (inj : forall i j, s i = s j → i = j) i j : delta R (s i) (s j) ≈ delta R i j.
Proof.
  destruct (Fin.eq_dec i j) as [->|ne].
  - etransitivity; [apply delta_refl | symmetry; apply delta_refl].
  - etransitivity; [apply delta_neq; intro e; apply ne, inj, e | symmetry; apply delta_neq, ne].
Qed.

Lemma direct_sum_left {a b c d : nat} (f : Matrix R a b) (g : Matrix R c d)
    (i : Fin.t a) (j : Fin.t b) : direct_sum f g (Fin.L c i) (Fin.L d j) ≈ f i j.
Proof.
  unfold direct_sum. cbn. unfold row_stack. rewrite fin_split_L.
  etransitivity; [|exact (fin_sum_delta_r R j (f i))].
  apply fin_sum_respects. intro k. apply rig_mul_respects; [reflexivity |].
  apply (delta_injection (Fin.L d)). intros x y e.
  apply (f_equal (@fin_split b d)) in e. rewrite !fin_split_L in e. congruence.
Qed.
Lemma direct_sum_right {a b c d : nat} (f : Matrix R a b) (g : Matrix R c d)
    (i : Fin.t c) (j : Fin.t d) : direct_sum f g (Fin.R a i) (Fin.R b j) ≈ g i j.
Proof.
  unfold direct_sum. cbn. unfold row_stack. rewrite fin_split_R.
  etransitivity; [|exact (fin_sum_delta_r R j (g i))].
  apply fin_sum_respects. intro k. apply rig_mul_respects; [reflexivity |].
  apply (delta_injection (Fin.R b)). intros x y e.
  apply (f_equal (@fin_split b d)) in e. rewrite !fin_split_R in e. congruence.
Qed.

Lemma direct_sum_lr {a b c d : nat} (f : Matrix R a b) (g : Matrix R c d)
    (i : Fin.t a) (j : Fin.t d) : direct_sum f g (Fin.L c i) (Fin.R b j) ≈ rig_zero R.
Proof.
  unfold direct_sum. cbn. unfold row_stack. rewrite fin_split_L.
  etransitivity; [|apply (fin_sum_zero R (n:=b))].
  apply fin_sum_respects. intro k. etransitivity; [|apply rig_mul_zero_r].
  apply rig_mul_respects; [reflexivity |]. apply delta_neq. intro e.
  apply (f_equal (@fin_split b d)) in e. rewrite fin_split_L, fin_split_R in e. discriminate.
Qed.

Lemma direct_sum_rl {a b c d : nat} (f : Matrix R a b) (g : Matrix R c d)
    (i : Fin.t c) (j : Fin.t b) : direct_sum f g (Fin.R a i) (Fin.L d j) ≈ rig_zero R.
Proof.
  unfold direct_sum. cbn. unfold row_stack. rewrite fin_split_R.
  etransitivity; [|apply (fin_sum_zero R (n:=d))].
  apply fin_sum_respects. intro k. etransitivity; [|apply rig_mul_zero_r].
  apply rig_mul_respects; [reflexivity |]. apply delta_neq. intro e.
  apply (f_equal (@fin_split b d)) in e. rewrite fin_split_L, fin_split_R in e. discriminate.
Qed.

Definition Mat_braid (a b : nat) : Matrix R (a+b) (b+a) :=
  @braid Mat (@symmetric_is_braided Mat Mat_Symmetric) a b.

Lemma prop_Mat_braid (a b : nat) :
  @psym (prop_book_data Mat_PROP) a b ≈[Mat] Mat_braid a b.
Proof.
  change (@compose Mat _ _ _ (@compose Mat _ _ _ (@id Mat (b+a)) (Mat_braid a b))
    (@id Mat (a+b)) ≈[Mat] Mat_braid a b).
  etransitivity; [apply id_right | apply id_left].
Qed.

Lemma Mat_braid_permutation (a b : nat) (i : Fin.t (a+b)) (j : Fin.t (b+a)) :
  Mat_braid a b i j ≈ delta R (match fin_split i with
    | Datatypes.inl x => Fin.R b x | Datatypes.inr y => Fin.L a y end) j.
Proof.
  unfold Mat_braid. cbn. unfold row_stack. destruct (fin_split i); reflexivity.
Qed.
End Matrices.
