Require Import Category.Lib.
Require Import Category.Structure.Monoidal.
Require Import Category.Structure.Monoidal.Symmetric.
Require Import Category.Structure.Monoidal.Internal.Product.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Cartesian.
Require Import Category.Instance.Cat.
Require Import Category.Instance.Cat.Cartesian.
Require Import Category.Instance.One.

(** Riehl, §E.2, example (a): finite products give symmetric monoidal
    structures on [Sets] (setoids) and [Cat]. These are plain definitions:
    the product construction agrees with [Sets_prod_Monoidal] in Instance/Grp.v,
    not definitionally with the existing instance [Sets_Product_Monoidal]. *)

Definition Sets_Monoidal : @Monoidal Sets :=
  @CC_Monoidal Sets Sets_Cartesian Sets_Terminal.

Definition Sets_SymmetricMonoidal : @SymmetricMonoidal Sets :=
  @CC_SymmetricMonoidal Sets Sets_Cartesian Sets_Terminal.

Definition Cat_Monoidal : @Monoidal Cat :=
  @CC_Monoidal Cat Cat_Cartesian Cat_Terminal.

Definition Cat_SymmetricMonoidal : @SymmetricMonoidal Cat :=
  @CC_SymmetricMonoidal Cat Cat_Cartesian Cat_Terminal.
