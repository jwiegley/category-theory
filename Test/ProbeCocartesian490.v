Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Structure.Cocartesian.
Require Import Category.Structure.Initial.
Require Import Category.Structure.Monoidal.
Require Import Category.Structure.Monoidal.Braided.
Require Import Category.Structure.Monoidal.Symmetric.
Require Import Category.Structure.Monoidal.Cocartesian.
Require Import Category.Construction.Product.
Require Import Category.Structure.Cartesian.
Require Import Category.Structure.Terminal.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Cartesian.
Require Import Category.Instance.Cat.
Require Import Category.Instance.Cat.Cartesian.
Require Import Category.Instance.One.
Require Import Category.Instance.Top.
Require Import Category.Instance.Top.Prop.
Require Import Category.Instance.Top.Complete.
Require Import Category.Instance.CartesianExamples.
Require Import Category.Instance.Top.Monoidal.

(** Read the entire structure through the symmetric projection, not
    through a separately inferred monoidal structure on the same base. *)
Section CoproductReadback.
  Context {C : Category} `{S : @Cocartesian C} `{Z : @Initial C}.
  Local Abbreviation B := (@symmetric_is_braided C Cocartesian_SymmetricMonoidal).
  Local Abbreviation M := (@braided_is_monoidal C B).

  Example coproduct_tensor_shared : M = Cocartesian_Monoidal := eq_refl.
  Example coproduct_tensor_objects (x y : C) :
    fobj[@tensor C M] (x, y) = @Coprod C S x y := eq_refl.
  Example coproduct_tensor_unit : @I C M = @initial_obj C Z := eq_refl.

  Example coproduct_unitor_left_inverse (x : C) :
    from (@unit_left C M x) ≈[C] @inr C S (@initial_obj C Z) x.
  Proof. reflexivity. Qed.

  Example coproduct_unitor_right_inverse (x : C) :
    from (@unit_right C M x) ≈[C] @inl C S x (@initial_obj C Z).
  Proof. reflexivity. Qed.

  Example coproduct_associator_inverse (x y z : C) :
    from (@tensor_assoc C M x y z) ≈[C] from (@coprod_assoc C S x y z).
  Proof. reflexivity. Qed.

  Example coproduct_braid_inverse (x y : C) :
    @braid C B y x ≈[C] from (@coprod_comm C S x y).
  Proof. reflexivity. Qed.
End CoproductReadback.

(* Importing these definitions does not change typeclass search. *)
Definition inferred_sets : @Monoidal Sets := ltac:(typeclasses eauto).
Example sets_default : inferred_sets = Sets_Product_Monoidal := eq_refl.

Example sets_projection :
  @braided_is_monoidal Sets (@symmetric_is_braided Sets Sets_SymmetricMonoidal)
  = Sets_Monoidal := eq_refl.
Example cat_projection :
  @braided_is_monoidal Cat (@symmetric_is_braided Cat Cat_SymmetricMonoidal)
  = Cat_Monoidal := eq_refl.

Example sets_product (X Y : Sets) :
  @tensor Sets Sets_Monoidal (X, Y) = @product_obj Sets Sets_Cartesian X Y := eq_refl.
Example sets_carrier (X Y : Sets) :
  carrier (@tensor Sets Sets_Monoidal (X, Y)) = (carrier X * carrier Y)%type := eq_refl.
Example sets_unit : @I Sets Sets_Monoidal = @terminal_obj Sets Sets_Terminal := eq_refl.
Example sets_singleton : carrier (@I Sets Sets_Monoidal) = poly_unit := eq_refl.
Example sets_swap (X Y : Sets) :
  @braid Sets Sets_SymmetricMonoidal X Y ≈ @swap Sets Sets_Cartesian X Y.
Proof. reflexivity. Qed.

Example cat_product (C D : Cat) :
  @tensor Cat Cat_Monoidal (C, D) = @product_obj Cat Cat_Cartesian C D := eq_refl.
Example cat_product_category (C D : Cat) :
  @tensor Cat Cat_Monoidal (C, D) = Product C D := eq_refl.
Example cat_unit : @I Cat Cat_Monoidal = @terminal_obj Cat Cat_Terminal := eq_refl.
Example cat_one : @I Cat Cat_Monoidal = _1 := eq_refl.
Example cat_swap (C D : Cat) :
  @braid Cat Cat_SymmetricMonoidal C D ≈ @swap Cat Cat_Cartesian C D.
Proof. reflexivity. Qed.

Example p490_ptop_shared :
  @braided_is_monoidal PTopCat PTop_SymmetricMonoidal = PTop_Monoidal := eq_refl.

Example p490_ptop_tensor (X Y : PTop) :
  fobj[@tensor PTopCat PTop_SymmetricMonoidal] (X, Y) = PPair X Y := eq_refl.

Example p490_ptop_unit : @I PTopCat PTop_SymmetricMonoidal = PPoint := eq_refl.

Example p490_ptop_braid (X Y : PTop) :
  @braid PTopCat PTop_SymmetricMonoidal X Y ≈ @swap PTopCat PTop_Cartesian X Y.
Proof. reflexivity. Qed.

Example p490_top_shared (products : @Cartesian Top) :
  @braided_is_monoidal Top (Top_SymmetricMonoidal products) = Top_Monoidal products := eq_refl.

Example p490_top_tensor (products : @Cartesian Top) (X Y : TopSpace) :
  fobj[@tensor Top (Top_SymmetricMonoidal products)] (X, Y) =
    @product_obj Top products X Y := eq_refl.

Example p490_top_unit (products : @Cartesian Top) :
  @I Top (Top_SymmetricMonoidal products) = Point_Top := eq_refl.

Example p490_top_braid (products : @Cartesian Top) (X Y : TopSpace) :
  @braid Top (Top_SymmetricMonoidal products) X Y ≈ @swap Top products X Y.
Proof. reflexivity. Qed.
