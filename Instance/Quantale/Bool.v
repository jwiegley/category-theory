Require Import Category.Lib.
Require Import Category.Instance.Proset.Order.
Require Import Category.Instance.Proset.Skeletal.
Require Import Category.Instance.Proset.Limit.
Require Import Category.Structure.Monoidal.Preorder.
Require Import Category.Structure.Monoidal.Preorder.Closed.
Require Import Stdlib.Classes.RelationClasses.
Require Import Stdlib.Bool.Bool.
Require Import Category.Structure.Quantale.

(** Seven Sketches' Boolean tensor and residual are constructive.
    Arbitrary selected Boolean joins, however, yield informative weak
    excluded middle: [bool_joins_wlem] proves the converse of
    [bool_joins]. Thus [bool_quantale] takes that principle as explicit
    data, rather than postulating an axiom or claiming an unconditional
    model. Its underlying Boolean order is skeletal independently of
    that hypothesis. *)
Definition bool_tensor : SymmetricMonoidalPreorder bool_PreOrder.
Proof.
  unshelve refine (symmetric_monoidal_preorder bool_PreOrder true andb _ _ _ _ _).
  - intros [] [] [] []; unfold bool_le; cbn; intuition discriminate.
  - intros []; reflexivity.
  - intros []; reflexivity.
  - intros [] [] []; reflexivity.
  - intros [] []; reflexivity.
Defined.

Definition bool_closed : ClosedMonoidalPreorder bool_PreOrder bool_tensor.
Proof.
  unshelve refine (closed_monoidal_preorder _ bool_tensor (fun v w => orb (negb v) w) _).
  intros [] [] []; unfold bool_le; cbn [bool_tensor]; intuition congruence.
Defined.

Definition bool_joins (wlem : forall P : Prop, (~P) + (~~P)) : HasAllJoins bool_le.
Proof.
  intros Ix f.
  destruct (wlem (ex (fun i : Ix => f i = true))) as [no | notno].
  - exists false. split.
    + intros i. unfold op_rel, bool_le. intro fi. exfalso. apply no. exists i. exact fi.
    + intros n _. unfold op_rel, bool_le. discriminate.
  - exists true. split.
    + intros i. unfold op_rel, bool_le. intros _. reflexivity.
    + intros n Hn. destruct n.
      * unfold op_rel, bool_le. intros _. reflexivity.
      * unfold op_rel, bool_le. intros _.
        exfalso. apply notno. intros [i Hi]. specialize (Hn i).
        unfold op_rel, bool_le in Hn. specialize (Hn Hi). discriminate.
Defined.

Definition bool_quantale (wlem : forall P : Prop, (~P) + (~~P)) : Quantale bool_PreOrder := {|
  q_monoidal := bool_tensor;
  q_closed := bool_closed;
  q_joins := bool_joins wlem
|}.

Definition bool_quantale_skeletal (Q : Quantale bool_PreOrder) : QuantaleSkeletal Q :=
  snd (Proset_Skeletal_iff_Antisymmetric bool_PreOrder)
    (TotalOrder_Antisymmetric bool_TotalOrder).

Definition bool_joins_wlem (J : HasAllJoins bool_le) : forall P : Prop, (~P) + (~~P).
Proof.
  intro P.
  destruct (J P (fun _ => true)) as [m [upper least]].
  destruct m.
  - right. intro nP.
    assert (H : IsUpperBound bool_le (fun _ : P => true) false).
    { intro p. destruct (nP p). }
    pose proof (least false H) as bad.
    unfold op_rel, bool_le in bad. specialize (bad eq_refl). discriminate.
  - left. intro p. specialize (upper p).
    unfold op_rel, bool_le in upper. specialize (upper eq_refl). discriminate.
Defined.

Definition bool_quantale_wlem (Q : Quantale bool_PreOrder) : forall P : Prop, (~P) + (~~P) :=
  bool_joins_wlem (@q_joins _ _ bool_PreOrder Q).

Definition bool_quantale_iff_wlem :
  Quantale bool_PreOrder ↔ (forall P : Prop, (~P) + (~~P)) :=
  (bool_quantale_wlem, bool_quantale).
