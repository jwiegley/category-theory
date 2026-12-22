Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Structure.Monoidal.Preorder.Weak.
Require Import Category.Structure.Monoidal.Preorder.
Require Import Category.Structure.Monoidal.Preorder.Closed.Calculus.
Require Import Category.Instance.Proset.Limit.
Require Import Category.Structure.Quantale.
Require Import Stdlib.Classes.RelationClasses.
Require Import Stdlib.Relations.Relation_Definitions.

(** * Matrices over a quantale

    Seven Sketches, Definition 2.100, (2.101) and Exercise 2.104.
    Unlike [Matr], the middle index is an arbitrary type in the join
    universe, not necessarily finite. We follow the book's source-first
    convention: [vmatrix_mult M N] means M followed by N.

    The diagonal is a join of copies of the unit indexed by equality.
    This needs no decision procedure for equality of objects' elements.
    It gives the unit on the diagonal and the empty join elsewhere, up
    to mutual order, which is the only uniqueness available for joins.
    Both tensor orientations below use Proposition 2.87(b). *)
Section Matrices.
  Context {A : Type} {R : relation A} {P : PreOrder R} (Q : Quantale P).
  Local Abbreviation D := (@q_monoidal _ _ P Q).
  Local Abbreviation H := (@q_closed _ _ P Q).
  Local Abbreviation times := (@smp_tensor _ _ P D).
  Local Abbreviation unitV := (@smp_unit _ _ P D).

  Definition VMatrix (_ : Quantale P) (X Y : Type) := X → Y → A.
  #[export] Instance VMatrix_Setoid (X Y : Type) : Setoid (VMatrix Q X Y).
  Proof using P.
    refine {| Setoid.equiv := fun M N => forall x y, mutual_order R (M x y) (N x y) |}.
    constructor.
    - intros M x y. split; reflexivity.
    - intros M N E x y. destruct (E x y). now split.
    - intros M N L E F x y. destruct (E x y), (F x y).
      split; transitivity (N x y); assumption.
  Defined.

  Definition vmatrix_mult {X Y Z : Type} (M : VMatrix Q X Y) (N : VMatrix Q Y Z) :
    VMatrix Q X Z := fun x z => quantale_join Q (fun y => times (M x y) (N y z)).

  Definition vmatrix_id (X : Type) : VMatrix Q X X :=
    fun x y => quantale_join Q (fun _ : x = y => unitV).

  Lemma vmatrix_id_diag {X : Type} (x : X) : mutual_order R (vmatrix_id X x x) unitV.
  Proof.
    pose (L := quantale_join_lub Q (fun _ : x = x => unitV)). split.
    - apply (snd L). intro. exact (@PreOrder_Reflexive _ _ P _).
    - exact (fst L eq_refl).
  Qed.

  Lemma vmatrix_id_off {X : Type} (x y : X) (ne : x <> y) :
    mutual_order R (vmatrix_id X x y) (quantale_bottom Q).
  Proof.
    split.
    - apply (snd (quantale_join_lub Q (fun _ : x = y => unitV))).
      intro e. contradiction.
    - apply quantale_bottom_least.
  Qed.

  Local Lemma mult_lub {X Y Z : Type} (M : VMatrix Q X Y) (N : VMatrix Q Y Z) x z :
    IsLUB R (fun y => times (M x y) (N y z)) (vmatrix_mult M N x z).
  Proof. apply quantale_join_lub. Qed.

  #[export] Instance vmatrix_mult_Proper (X Y Z : Type) :
    Proper (Setoid.equiv ==> Setoid.equiv ==> Setoid.equiv) (@vmatrix_mult X Y Z).
  Proof.
    intros M M' E N N' F x z. split.
    - apply (snd (mult_lub M N x z)). intro y. unfold op_rel.
      etransitivity; [| exact (fst (mult_lub M' N' x z) y)].
      exact (quantale_tensor_monotone Q _ _ _ _ (proj1 (E x y)) (proj1 (F y z))).
    - apply (snd (mult_lub M' N' x z)). intro y. unfold op_rel.
      etransitivity; [| exact (fst (mult_lub M N x z) y)].
      exact (quantale_tensor_monotone Q _ _ _ _ (proj2 (E x y)) (proj2 (F y z))).
  Qed.

  Lemma vmatrix_id_left {X Y : Type} (M : VMatrix Q X Y) :
    vmatrix_mult M (vmatrix_id Y) ≈ M.
  Proof.
    intros x y. pose (L := mult_lub M (vmatrix_id Y) x y). split.
    - apply (snd L). intro z.
      apply (snd (tensor_left_preserves_join D H (M x z) _ _
        (quantale_join_lub Q (fun _ : z = y => unitV)))).
      intros ->. unfold op_rel. rewrite smp_unit_right. reflexivity.
    - etransitivity; [| exact (fst L y)].
      rewrite <- (@smp_unit_right _ _ P D (M x y)) at 1.
      apply smp_monotone; [reflexivity | exact (proj2 (vmatrix_id_diag y))].
  Qed.

  Lemma vmatrix_id_right {X Y : Type} (M : VMatrix Q X Y) :
    vmatrix_mult (vmatrix_id X) M ≈ M.
  Proof.
    intros x y. pose (L := mult_lub (vmatrix_id X) M x y). split.
    - apply (snd L). intro z.
      apply (snd (tensor_preserves_join D H (M z y) _ _
        (quantale_join_lub Q (fun _ : x = z => unitV)))).
      intros ->. unfold op_rel. rewrite smp_unit_left. reflexivity.
    - etransitivity; [| exact (fst L x)].
      rewrite <- (@smp_unit_left _ _ P D (M x y)) at 1.
      apply smp_monotone; [exact (proj2 (vmatrix_id_diag x)) | reflexivity].
  Qed.

  Lemma vmatrix_assoc {W X Y Z : Type} (M : VMatrix Q W X)
      (N : VMatrix Q X Y) (L : VMatrix Q Y Z) :
    vmatrix_mult (vmatrix_mult M N) L ≈ vmatrix_mult M (vmatrix_mult N L).
  Proof.
    intros w z.
    pose (left := mult_lub (vmatrix_mult M N) L w z).
    pose (right := mult_lub M (vmatrix_mult N L) w z).
    pose (row := fun y => tensor_preserves_join D H (L y z) _ _ (mult_lub M N w y)).
    pose (col := fun x => tensor_left_preserves_join D H (M w x) _ _ (mult_lub N L x z)).
    split.
    - apply (snd left). intro y. apply (snd (row y)). intro x. unfold op_rel.
      rewrite smp_assoc. etransitivity; [exact (fst (col x) y) | exact (fst right x)].
    - apply (snd right). intro x. apply (snd (col x)). intro y. unfold op_rel.
      rewrite <- smp_assoc. etransitivity; [exact (fst (row y) x) | exact (fst left y)].
  Qed.

  Definition Mat : Category := {|
    obj := Type;
    hom := VMatrix Q;
    homset := VMatrix_Setoid;
    id := vmatrix_id;
    compose := fun _ _ _ N M => vmatrix_mult M N;
    compose_respects := fun _ _ _ N N' F M M' E => vmatrix_mult_Proper _ _ _ M M' E N N' F;
    id_left := @vmatrix_id_left;
    id_right := @vmatrix_id_right;
    comp_assoc := fun _ _ _ _ L N M => vmatrix_assoc M N L;
    comp_assoc_sym := fun _ _ _ _ L N M x z =>
      let e := vmatrix_assoc M N L x z in conj (proj2 e) (proj1 e)
  |}.
End Matrices.
