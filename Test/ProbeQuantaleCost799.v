Require Import Category.Lib.
Require Import Category.Instance.Met.Extended.
Require Import Category.Instance.Proset.Limit.
Require Import Stdlib.Reals.Reals.
Require Import Category.Structure.Quantale.
Require Import Category.Structure.Quantale.Product.
Require Import Category.Instance.Quantale.Bool.
Require Import Category.Instance.Quantale.Cost.

Local Open Scope R_scope.

Example cost_hom_infinite_source (w : Cost) :
  cost_residual cost_infinity w = cost_zero := eq_refl.

Example cost_hom_infinite_target (x : R) (Hx : 0 <= x) :
  cost_residual (exist _ (RFin x) Hx) cost_infinity = cost_infinity := eq_refl.

Example cost_hom_both_infinite :
  cost_residual cost_infinity cost_infinity = cost_zero := eq_refl.

Example cost_hom_finite (x y : R) (Hx : 0 <= x) (Hy : 0 <= y) :
  proj1_sig (cost_residual (exist _ (RFin x) Hx) (exist _ (RFin y) Hy)) =
    RFin (Rmax 0 (y - x)) := eq_refl.

Definition cost_skeletal_check : QuantaleSkeletal cost_quantale := cost_skeletal.

Example cost_empty_join : quantale_bottom cost_quantale = cost_infinity.
Proof.
  apply cost_antisymmetric.
  - apply quantale_bottom_least.
  - exact (Rinf_le_RInf _).
Qed.

Example cost_infinite_join (Ix : Type) :
  quantale_join cost_quantale (fun _ : Ix => cost_infinity) = cost_infinity.
Proof.
  apply cost_antisymmetric.
  - apply (snd (quantale_join_lub cost_quantale (fun _ : Ix => cost_infinity))).
    intro i. exact I.
  - exact (Rinf_le_RInf _).
Qed.

Example cost_mixed_join (x : Cost) :
  quantale_join cost_quantale (fun b : bool => if b then x else cost_infinity) = x.
Proof.
  pose proof (quantale_join_lub cost_quantale
    (fun b : bool => if b then x else cost_infinity)) as H.
  apply cost_antisymmetric.
  - apply (snd H). intros [|]; [exact (Rinf_le_refl _)|exact (Rinf_le_RInf _)].
  - exact (fst H true).
Qed.

Definition cost_arbitrary_join_lub (Ix : Type) (d : Ix -> Cost) :
  IsLUB cost_order d (quantale_join cost_quantale d) := quantale_join_lub cost_quantale d.


(** The index universe can be strictly larger than Set. *)
Definition cost_large_index@{j +| Set < j +} (Ix : Type@{j}) (d : Ix -> Cost) :
  IsLUB cost_order d (quantale_join cost_quantale d) := quantale_join_lub cost_quantale d.

Example cost_bool_product_first (wlem : forall P : Prop, (~P) + (~~P))
  (Ix : Type) (f : Ix -> Cost * bool) :
  fst (quantale_join (quantale_product cost_quantale (bool_quantale wlem)) f) =
  quantale_join cost_quantale (fun i => fst (f i)) :=
  product_join_first cost_quantale (bool_quantale wlem) f.
