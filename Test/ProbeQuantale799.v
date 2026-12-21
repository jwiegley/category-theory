Require Import Category.Lib.
Require Import Category.Instance.Proset.Order.
Require Import Category.Instance.Proset.
Require Import Category.Theory.Skeleton.
Require Import Category.Instance.Proset.Skeletal.
Require Import Category.Instance.Proset.Limit.
Require Import Category.Structure.Monoidal.Preorder.
Require Import Category.Structure.Monoidal.Preorder.Closed.
Require Import Stdlib.Classes.RelationClasses.
Require Import Stdlib.Relations.Relation_Definitions.
Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.micromega.Lia.
Require Import Category.Structure.Quantale.
Require Import Category.Structure.Quantale.Product.
Require Import Category.Structure.Quantale.Thin.
Require Import Category.Structure.Thin.
Require Import Category.Structure.Complete.
Require Import Category.Structure.Terminal.
Require Import Category.Construction.Opposite.
Require Import Category.Instance.Quantale.Bool.

Definition trivial_rel (_ _ : unit) : Prop := True.
Definition trivial_preorder : PreOrder trivial_rel.
Proof. constructor; unfold trivial_rel; auto. Defined.
Definition trivial_monoidal : SymmetricMonoidalPreorder trivial_preorder.
Proof.
  unshelve refine (symmetric_monoidal_preorder trivial_preorder tt (fun _ _ => tt) _ _ _ _ _).
  - unfold trivial_rel. auto.
  - intros []; reflexivity.
  - intros []; reflexivity.
  - intros [] [] []; reflexivity.
  - intros [] []; reflexivity.
Defined.
Definition trivial_closed : ClosedMonoidalPreorder trivial_preorder trivial_monoidal.
Proof.
  unshelve refine (closed_monoidal_preorder _ trivial_monoidal (fun _ _ => tt) _).
  intros a v w. unfold trivial_rel. split; intros; exact I.
Defined.
Definition trivial_quantale : Quantale trivial_preorder.
Proof.
  unshelve refine {| q_monoidal := trivial_monoidal; q_closed := trivial_closed; q_joins := _ |}.
  intros Ix f. exists tt. split.
  - intro i. exact I.
  - intros n Hn. exact I.
Defined.

Definition finite_cost_no_quantale :
  Quantale (flip_PreOrder Nat.le_preorder) -> False.
Proof.
  intro Q.
  pose proof (quantale_bottom_least Q (S (quantale_bottom Q))) as bad.
  change (S (quantale_bottom Q) <= quantale_bottom Q)%nat in bad. lia.
Defined.

Definition finite_cost_order_skeletal : Skeletal (Proset (flip_PreOrder Nat.le_preorder)) :=
  snd (Proset_Skeletal_iff_Antisymmetric (flip_PreOrder Nat.le_preorder))
    (TotalOrder_Antisymmetric nat_ge_TotalOrder).

Example product_of_trivial_quantales := quantale_product trivial_quantale trivial_quantale.
Example product_bottom_first :
  fst (quantale_bottom product_of_trivial_quantales) = tt := eq_refl.
Example product_join_pointwise (Ix : Type) (f : Ix -> unit * unit) :
  fst (quantale_join product_of_trivial_quantales f) =
  quantale_join trivial_quantale (fun i => fst (f i)) :=
  product_join_first trivial_quantale trivial_quantale f.

Example bool_quantale_example (wlem : forall P : Prop, (~P) + (~~P)) :
  Quantale bool_PreOrder := bool_quantale wlem.
Example bool_quantale_skeletal_example (wlem : forall P : Prop, (~P) + (~~P)) :
  QuantaleSkeletal (bool_quantale wlem) := bool_quantale_skeletal (bool_quantale wlem).

Example trivial_cocomplete : @Cocomplete (Proset trivial_preorder) :=
  quantale_cocomplete trivial_quantale.
Example trivial_initial_empty :
  IsLUB (thin_preorder (Proset trivial_preorder)) (@empty_family unit)
    (@terminal_obj ((Proset trivial_preorder)^op) (quantale_initial trivial_quantale)) :=
  initial_is_empty_join (quantale_initial trivial_quantale).
