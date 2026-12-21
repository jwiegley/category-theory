Require Import Category.Lib.
Require Import Category.Instance.Proset.Closure.
Require Import Category.Instance.Proset.Limit.
Require Import Category.Structure.Monoidal.Preorder.
Require Import Category.Structure.Monoidal.Preorder.Closed.
Require Import Stdlib.Classes.RelationClasses.
Require Import Stdlib.Relations.Relation_Definitions.
Require Import Category.Structure.Quantale.

(** The product preorder and its chosen unit, tensor, residual and joins
    are computed componentwise. The underlying preorder is the existing
    [PreOrder_prod], rather than a second product relation. *)
Section QuantaleProduct.
  Context {A B : Type} {R : relation A} {S : relation B}
          {P : PreOrder R} {T : PreOrder S} (Q : Quantale P) (U : Quantale T).
  Local Definition D := @q_monoidal _ _ P Q.
  Local Definition E := @q_monoidal _ _ T U.
  Local Definition H := @q_closed _ _ P Q.
  Local Definition K := @q_closed _ _ T U.

  Definition quantale_product_monoidal : SymmetricMonoidalPreorder (PreOrder_prod P T).
  Proof using Q U.
    unshelve refine (@symmetric_monoidal_preorder _ _ (PreOrder_prod P T)
      (@smp_unit _ _ _ D, @smp_unit _ _ _ E)
      (fun p q => (@smp_tensor _ _ _ D (fst p) (fst q), @smp_tensor _ _ _ E (snd p) (snd q)))
      _ _ _ _ _).
    - intros [a b] [c d] [e f] [g h] [Hac Hbd] [Heg Hfh].
      split; cbn.
      + exact (@smp_monotone _ _ _ D a c e g Hac Heg).
      + exact (@smp_monotone _ _ _ E b d f h Hbd Hfh).
    - intros [a b]; cbn. rewrite (@smp_unit_left _ _ _ D a), (@smp_unit_left _ _ _ E b). reflexivity.
    - intros [a b]; cbn. rewrite (@smp_unit_right _ _ _ D a), (@smp_unit_right _ _ _ E b). reflexivity.
    - intros [a b] [c d] [e f]; cbn. rewrite (@smp_assoc _ _ _ D a c e), (@smp_assoc _ _ _ E b d f). reflexivity.
    - intros [a b] [c d]; cbn. rewrite (@smp_comm _ _ _ D a c), (@smp_comm _ _ _ E b d). reflexivity.
  Defined.

  Definition quantale_product_closed : ClosedMonoidalPreorder (PreOrder_prod P T) quantale_product_monoidal.
  Proof using Q U.
    unshelve refine (@closed_monoidal_preorder _ _ (PreOrder_prod P T) quantale_product_monoidal
      (fun p q => (@cmp_hom _ _ _ D H (fst p) (fst q), @cmp_hom _ _ _ E K (snd p) (snd q))) _).
    intros [a b] [v w] [x y]; cbn. split; intros [H1 H2]; split.
    - exact (proj1 (@cmp_resid _ _ _ D H a v x) H1).
    - exact (proj1 (@cmp_resid _ _ _ E K b w y) H2).
    - exact (proj2 (@cmp_resid _ _ _ D H a v x) H1).
    - exact (proj2 (@cmp_resid _ _ _ E K b w y) H2).
  Defined.

  Definition quantale_product_joins : HasAllJoins (prod_rel R S).
  Proof using Q U.
    intros Ix f.
    destruct (@q_joins _ _ P Q Ix (fun i => fst (f i))) as [a Ha].
    destruct (@q_joins _ _ T U Ix (fun i => snd (f i))) as [b Hb].
    exists (a,b); split.
    - intros i. exact (fst Ha i, fst Hb i).
    - intros [x y] Hxy; cbn. split.
      + apply (snd Ha x). intros i. exact (fst (Hxy i)).
      + apply (snd Hb y). intros i. exact (snd (Hxy i)).
  Defined.

  Definition quantale_product : Quantale (PreOrder_prod P T) := {|
    q_monoidal := quantale_product_monoidal;
    q_closed := quantale_product_closed;
    q_joins := quantale_product_joins
  |}.

  Example product_join_first {Ix : Type} (f : Ix -> A * B) :
    fst (quantale_join quantale_product f) = quantale_join Q (fun i => fst (f i)).
  Proof.
    unfold quantale_join, quantale_product, quantale_product_joins; cbn.
    destruct (@q_joins _ _ P Q Ix (fun i => fst (f i))).
    destruct (@q_joins _ _ T U Ix (fun i => snd (f i))). reflexivity.
  Qed.

  Example product_join_second {Ix : Type} (f : Ix -> A * B) :
    snd (quantale_join quantale_product f) = quantale_join U (fun i => snd (f i)).
  Proof.
    unfold quantale_join, quantale_product, quantale_product_joins; cbn.
    destruct (@q_joins _ _ P Q Ix (fun i => fst (f i))).
    destruct (@q_joins _ _ T U Ix (fun i => snd (f i))). reflexivity.
  Qed.
End QuantaleProduct.
