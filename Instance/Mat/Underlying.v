Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Functor.Bifunctor.
Require Import Category.Structure.Monoidal.
Require Import Category.Structure.Monoidal.Braided.
Require Import Category.Structure.Monoidal.Symmetric.
Require Import Category.Functor.Structure.Monoidal.
Require Import Category.Functor.Structure.Monoidal.Braided.
Require Import Category.Construction.Opposite.
Require Import Category.Construction.Opposite.Monoidal.
Require Import Category.Theory.Algebra.Monoid.
Require Import Category.Theory.Algebra.Monoid.Hom.
Require Import Category.Theory.Algebra.CommutativeMonoid.
Require Import Category.Structure.Cartesian.
Require Import Category.Structure.Terminal.
Require Import Category.Structure.Monoidal.Internal.Product.
Require Import Category.Instance.FinSet.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Matr.
Require Import Category.Theory.Algebra.Rig.
Require Import Category.Instance.Matr.PROP.
Require Import Category.Instance.Mat.Bimonoid.
Require Import Category.Instance.Sets.Cartesian.
Require Import Category.Instance.Fun.
Require Import Category.Construction.Product.
Require Import Category.Functor.Construction.Product.
Require Import Category.Functor.Structure.Monoidal.MonoidTransport.

(** * Row vectors (Seven Sketches, Exercise 5.69)

    Use the cartesian symmetric structure on Sets throughout. A row
    acts on the right by a matrix, so functoriality is associativity
    in Mat on a one-row input, even for noncommutative scalars. *)
Section Underlying.
Context (R : RigObject).
Local Abbreviation K := (carrier (rig_setoid R)).
Local Abbreviation C := (Mat R).
Local Abbreviation SM := (@CC_Monoidal Sets Sets_Cartesian Sets_Terminal).
Local Abbreviation SS := (@CC_SymmetricMonoidal Sets Sets_Cartesian Sets_Terminal).

Definition vectors (n : nat) : SetoidObject.
Proof using Type R.
  unshelve refine {| carrier := Fin.t n → K;
    is_setoid := {| equiv := fun u v => ∀ i, u i ≈ v i |} |}.
  all: try typeclasses eauto.
  split.
  - intros x i. reflexivity.
  - intros x y E i. symmetry. apply E.
  - intros x y z E H i. transitivity (y i); [apply E|apply H].
Defined.

Definition action {m n} (M : Matrix R m n) (v : Fin.t m → K) (j : Fin.t n) :=
  fin_sum R (fun i => rig_mul R (v i) (M i j)).

Definition act {m n} (M : Matrix R m n) : vectors m ~{Sets}~> vectors n.
Proof using Type R.
  refine {| morphism := action M |}.
  intros x y E j. apply fin_sum_respects. intro i.
  apply rig_mul_respects; [apply E|reflexivity].
Defined.

Definition Mat_Underlying : C ⟶ Sets.
Proof using Type R.
  refine (@Build_Functor C Sets vectors (fun m n => @act m n) _ _ _).
  - intros m n M N E v j. apply fin_sum_respects. intro i.
    apply rig_mul_respects; [reflexivity|exact (E i j)].
  - intros m v j. apply fin_sum_delta_r.
  - intros m n p f g v j.
    exact (@comp_assoc_sym C 1%nat m n p f g (fun _ => v) (@Fin.F1 0) j).
Defined.

(** Concatenation and restriction are inverse pointwise. Naturality
    amounts to the four block equations for direct sum. *)
Definition join {m n} (v : Fin.t m → K) (w : Fin.t n → K) (i : Fin.t (m+n)) :=
  match @fin_split m n i with Datatypes.inl k => v k | Datatypes.inr k => w k end.

Definition join_iso (m n : nat) : @product_obj Sets Sets_Cartesian (vectors m) (vectors n)
    ≅[Sets] vectors (m+n).
Proof using Type R.
  unshelve refine (@Build_Isomorphism Sets (@product_obj Sets Sets_Cartesian (vectors m) (vectors n)) (vectors (m+n))
    {| morphism := fun p => join (fst p) (snd p) |}
    {| morphism := fun v => (fun i => v (Fin.L n i), fun j => v (Fin.R m j)) |} _ _).
  - intros u v [E H] i. unfold join. destruct (fin_split i); [apply E|apply H].
  - intros u v E. split; intro i; apply E.
  - intros v i. cbn. unfold join.
    pose proof (@fin_join_split m n i) as H. destruct (fin_split i); cbn in H; now rewrite H.
  - intros [v w]. split; intro i; cbn; unfold join; now rewrite ?fin_split_L, ?fin_split_R.
Defined.

Lemma sum_blocks (a b : nat) (h : Fin.t (a+b) → K) :
  fin_sum R h ≈ rig_add R (fin_sum R (fun i : Fin.t a => h (Fin.L b i)))
    (fin_sum R (fun j : Fin.t b => h (Fin.R a j))).
Proof.
  revert h. induction a; intro h; cbn.
  - now rewrite rig_add_zero_l.
  - rewrite (IHa (fun i => h (Fin.FS i))). now rewrite rig_add_assoc.
Qed.

Lemma act_blocks {a b c d} (f : Matrix R a b) (g : Matrix R c d)
    (v : Fin.t a → K) (w : Fin.t c → K) j :
  action (direct_sum R f g) (join v w) j ≈ join (action f v) (action g w) j.
Proof.
  unfold action. rewrite (sum_blocks a c).
  rewrite <- (@fin_join_split b d j). destruct (fin_split j) as [k|k]; cbn [fin_join].
  - unfold join. rewrite fin_split_L.
    etransitivity; [|apply rig_add_zero_r]. apply rig_add_respects.
    + apply fin_sum_respects. intro i. rewrite fin_split_L, direct_sum_left. reflexivity.
    + etransitivity; [|apply fin_sum_zero]. apply fin_sum_respects. intro i.
      rewrite direct_sum_rl. apply rig_mul_zero_r.
  - unfold join. rewrite fin_split_R.
    etransitivity; [|apply rig_add_zero_l]. apply rig_add_respects.
    + etransitivity; [|apply fin_sum_zero]. apply fin_sum_respects. intro i.
      rewrite direct_sum_lr. apply rig_mul_zero_r.
    + apply fin_sum_respects. intro i. rewrite fin_split_R, direct_sum_right. reflexivity.
Qed.

Local Abbreviation U := Mat_Underlying.
Local Abbreviation TM := (@tensor C (Mat_Monoidal R)).
Local Abbreviation TP := (@tensor Sets SM).

Definition join_natural : TP ◯ U ∏⟶ U ≅[[C ∏ C, Sets]] U ◯ TM.
Proof.
  apply equiv_iso. exists (fun p => join_iso (fst p) (snd p)).
  intros [a c] [b d] [f g].
  transitivity (from (join_iso b d) ∘ to (join_iso b d) ∘ fmap[TP ◯ U ∏⟶ U] (f,g)).
  - rewrite iso_from_to, id_left. reflexivity.
  - rewrite <- !comp_assoc. apply compose_respects; [reflexivity|].
    intros [v w] j. symmetry. exact (act_blocks f g v w j).
Defined.

Definition empty_iso : @I Sets SM ≅[Sets] vectors 0.
Proof.
  unshelve refine (@Build_Isomorphism Sets (@I Sets SM) (vectors 0)
    {| morphism := fun _ _ => rig_zero R |} {| morphism := fun _ => ttt |} _ _).
  - intros x y E i. reflexivity.
  - intros x y E. reflexivity.
  - intros x i. exact (False_rect _ (Fin.case0 (fun _ => False) i)).
  - intros []. reflexivity.
Defined.

Local Definition pair_iso {a b c d : Sets} (i : a ≅ b) (j : c ≅ d) :=
  @bifunctor_respects Sets Sets Sets TP (a,c) (b,d) (i,j).

Definition Mat_Underlying_Monoidal : @MonoidalFunctor C Sets (Mat_Monoidal R) SM U.
Proof.
  refine (@Build_MonoidalFunctor C Sets (Mat_Monoidal R) SM U empty_iso join_natural
    (fun x => iso_compose (join_iso 0 x) (pair_iso empty_iso iso_id))
    (fun x => iso_compose (join_iso x 0) (pair_iso iso_id empty_iso))
    (fun x y z => iso_compose (join_iso x (y+z))
      (iso_compose (pair_iso iso_id (join_iso y z)) (@tensor_assoc Sets SM (vectors x) (vectors y) (vectors z)))) _ _ _).
  - intros x [[] v] j. symmetry. apply fin_sum_delta_r.
  - intros x [v []] j. cbn. rewrite (sum_blocks x 0). cbn.
    rewrite rig_add_zero_r. symmetry. etransitivity; [|apply fin_sum_delta_r].
    apply fin_sum_respects. intro i. unfold join, row_stack. rewrite fin_split_L. reflexivity.
  - intros x y z [[u v] w] j. cbn.     etransitivity; [|exact (fin_sum_delta_r R j (join u (join v w)))].
    rewrite (sum_blocks (x+y) z), (sum_blocks x y), (sum_blocks x (y+z)),
      (sum_blocks y z), rig_add_assoc.
    apply rig_add_respects; [|apply rig_add_respects];
      apply fin_sum_respects; intro i; unfold join, row_stack, row_select;
      rewrite ?fin_split_L, ?fin_split_R, ?fin_split_L;
      apply rig_mul_respects; try reflexivity; apply fin_sum_delta_l.
Defined.

Definition Mat_Underlying_Braided : @BraidedMonoidalFunctor C Sets
    (@symmetric_is_braided C (Mat_Symmetric R)) (@symmetric_is_braided Sets SS) U.
Proof.
  refine (@Build_BraidedMonoidalFunctor C Sets
    (@symmetric_is_braided C (Mat_Symmetric R)) (@symmetric_is_braided Sets SS) U Mat_Underlying_Monoidal _).
  intros x y [v w] j. cbn.
  etransitivity; [|exact (fin_sum_delta_r R j (join w v))].
  rewrite (sum_blocks x y), (sum_blocks y x), rig_add_comm.
  apply rig_add_respects; apply fin_sum_respects; intro i;
    unfold join, row_stack, row_select; rewrite fin_split_L, fin_split_R; reflexivity.
Defined.
End Underlying.

(** The diagonal of a cartesian category gives a commutative monoid
    in its opposite. In Mat this stacks two identity matrices. *)
Section Diagonal.
Context {A : Category} `{P : @Cartesian A} `{T : @Terminal A}.
Local Abbreviation S := (@Symmetric_op A (@CC_SymmetricMonoidal A P T)).
Definition diagonal_monoid (x : A) : @CommutativeMonoid (A^op) S x.
Proof.
  unshelve refine (@Build_CommutativeMonoid (A^op) S x
    (@Build_Monoid (A^op) (@Monoidal_op A (@CC_Monoidal A P T)) x
      (id[x] △ id[x]) (@one A T x) _ _ _) _).
  all: cbn; repeat rewrite <- fork_comp; cat.
  - rewrite <- !comp_assoc, !exr_fork, exl_fork. reflexivity.
  - apply fork_respects; [apply one_unique|reflexivity].
  - apply fork_respects; [reflexivity|apply one_unique].
  - unfold swap. rewrite <- fork_comp, exr_fork, exl_fork. reflexivity.
Defined.
End Diagonal.

Section Addition.
Context (R : RigObject).
Local Abbreviation V := (vectors R).
Local Abbreviation SS := (@CC_SymmetricMonoidal Sets Sets_Cartesian Sets_Terminal).

(** Part (2), including the induced map of homomorphisms. *)
Definition Mat_monoids : @Mon (Mat R) (Mat_Monoidal R) ⟶
    @Mon Sets (@CC_Monoidal Sets Sets_Cartesian Sets_Terminal) :=
  Mon_transport (Mat_Underlying R) (MonoidalFunctor_Is_Lax (Mat_Underlying_Monoidal R)).

Definition Mat_transport {n : nat} (M : @CommutativeMonoid (Mat R) (Mat_Symmetric R) n) :
    @CommutativeMonoid Sets SS (V n) :=
  @CommutativeMonoid_transport (Mat R) Sets (Mat_Symmetric R) SS (Mat_Underlying R)
    (BraidedMonoidalFunctor_Is_Lax (Mat_Underlying_Braided R)) n M.

Definition vector_monoid (n : nat) : @CommutativeMonoid Sets SS (V n) :=
  Mat_transport (@diagonal_monoid (Matr R) (Matr_Cartesian R) (Matr_Terminal R) n).

Lemma vector_add (n : nat) (v w : V n) (j : Fin.t n) :
  (cmon_mu (vector_monoid n) : SetoidMorphism _ _) (v,w) j ≈ rig_add R (v j) (w j).
Proof.
  cbn. rewrite (sum_blocks R n n). apply rig_add_respects.
  - etransitivity; [|apply fin_sum_delta_r]. apply fin_sum_respects. intro i.
    unfold join, row_stack. rewrite fin_split_L. reflexivity.
  - etransitivity; [|apply fin_sum_delta_r]. apply fin_sum_respects. intro i.
    unfold join, row_stack. rewrite fin_split_R. reflexivity.
Qed.

Lemma vector_zero (n : nat) (j : Fin.t n) :
  (cmon_eta (vector_monoid n) : SetoidMorphism _ _) ttt j ≈ rig_zero R.
Proof. reflexivity. Qed.

(** Part (3) uses the actual one-wire monoid from Example 5.68. *)
Definition one_monoid : @CommutativeMonoid Sets SS (V 1) :=
  Mat_transport (Mat_one_CommutativeMonoid R).

Definition eval_one : V 1 ≅[Sets] rig_setoid R.
Proof.
  unshelve refine (@Build_Isomorphism Sets (V 1) (rig_setoid R)
    {| morphism := fun v => v Fin.F1 |} {| morphism := fun x _ => x |} _ _).
  - intros v w E. apply E.
  - intros x y E i. exact E.
  - intro x. reflexivity.
  - intros v i. rewrite (Fin.caseS' i (fun j => Fin.F1 = j) eq_refl
      (fun k => Fin.case0 (fun l => Fin.F1 = Fin.FS l) k)). reflexivity.
Defined.

Lemma one_add (v w : V 1) :
  (to eval_one : SetoidMorphism _ _) ((cmon_mu one_monoid : SetoidMorphism _ _) (v,w))
    ≈ rig_add R (v Fin.F1) (w Fin.F1).
Proof. cbn. now rewrite !rig_mul_one_r, rig_add_zero_r. Qed.

Lemma one_zero :
  (to eval_one : SetoidMorphism _ _) ((cmon_eta one_monoid : SetoidMorphism _ _) ttt)
    ≈ rig_zero R.
Proof. reflexivity. Qed.
End Addition.
