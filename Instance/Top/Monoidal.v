Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Structure.Terminal.
Require Import Category.Structure.Cartesian.
Require Import Category.Structure.Monoidal.Symmetric.
Require Import Category.Structure.Monoidal.Internal.Product.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Top.
Require Import Category.Instance.Top.Prop.
Require Import Category.Instance.Top.Complete.

(** * Spaces with product and point (Riehl §E.2, clause (a)) *)

(* Every preimage along the map to the point is a constant predicate. *)
Definition PTop_Terminal@{o so | o < so +} : @Terminal PTopCat@{o so}.
Proof.
  refine (@Build_Terminal PTopCat@{o so} PPoint@{o}
    (fun X => @Build_PMor X PPoint (pconst X PPoint ttt)
      (fun U _ => popen_const X (U ttt))) _).
  intros X f g x. destruct (pmap f x), (pmap g x); reflexivity.
Defined.

Definition PTop_SymmetricMonoidal : @SymmetricMonoidal PTopCat :=
  @CC_SymmetricMonoidal PTopCat PTop_Cartesian PTop_Terminal.

Definition PTop_Monoidal : @Monoidal PTopCat := PTop_SymmetricMonoidal.

(* For Type-valued opens, [Top_Terminal] supplies the point but the
   designated products of ball spaces in FundamentalGroupoid/Product.v
   do not supply binary products for arbitrary spaces. *)
Definition Top_SymmetricMonoidal (products : @Cartesian Top) : @SymmetricMonoidal Top :=
  @CC_SymmetricMonoidal Top products Top_Terminal.

Definition Top_Monoidal (products : @Cartesian Top) : @Monoidal Top :=
  Top_SymmetricMonoidal products.
