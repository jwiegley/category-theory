Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Construction.Opposite.
Require Import Category.Construction.Subcategory.
Require Import Category.Instance.CMon.
Require Import Category.Instance.Ab.
Require Import Category.Instance.Ab.Character.Finite.
Require Import Category.Instance.Ab.Coproduct.
Require Import Category.Instance.Ab.Finite.Carrier.
Require Import Category.Structure.Terminal.
Require Import Category.Structure.Initial.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Preadditive.
Require Import Category.Structure.AbCategory.
Require Import Category.Structure.Biproduct.
Require Import Category.Structure.Additive.

(** Finite abelian groups form a full subcategory. No compatibility with
    the chosen enumerations is required of homomorphisms. *)
Definition FinAb_Sub : Subcategory Ab :=
  @Build_Subcategory Ab FiniteCarrier (fun _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ _ _ _ _ => I) (fun _ _ => I).

Definition FinAb : Category := Sub Ab FinAb_Sub.
Definition FinAb_Incl : FinAb ⟶ Ab := Incl Ab FinAb_Sub.
Definition FinAb_Full : Functor.Full FinAb_Incl :=
  Full_Implies_Full_Functor Ab FinAb_Sub (fun _ _ _ _ _ => I).

Definition finab_arrow {X Y : FinAb} (f : `1 X ~{Ab}~> `1 Y) :
  X ~{FinAb}~> Y := (f; I).

(** A unique ambient factorization between retained objects is already
    unique in the full subcategory: equality ignores membership proofs. *)
Definition finab_unique {X Y : FinAb} (P : (`1 X ~{Ab}~> `1 Y) -> Type)
  (U : ∃! u, P u) : ∃! u : X ~{FinAb}~> Y, P (`1 u) :=
  {| unique_obj := finab_arrow (unique_obj U);
     unique_property := unique_property U;
     uniqueness := fun v => uniqueness U (`1 v) |}.

Definition finab_trivial : FinAb := (Ab_trivial; ab_trivial_finite).
Definition FinAb_Terminal : @Terminal FinAb :=
  @Build_Terminal FinAb finab_trivial
    (fun X => @finab_arrow X finab_trivial (Ab_one (`1 X)))
    (fun X f g => @one_unique Ab Ab_Terminal (`1 X) (`1 f) (`1 g)).
Definition FinAb_Initial : @Initial FinAb :=
  @Build_Terminal (FinAb^op) finab_trivial
    (fun X => @finab_arrow finab_trivial X (Ab_zero_hom (`1 X)))
    (fun X f g => @one_unique (Ab^op) Ab_Initial (`1 X) (`1 f) (`1 g)).
Definition FinAb_Zero : ZeroObject FinAb :=
  @Build_ZeroObject FinAb FinAb_Terminal FinAb_Initial iso_id.

Definition FinAb_Preadditive : Preadditive FinAb.
Proof.
  unshelve notypeclasses refine (@Build_Preadditive FinAb
    (fun X Y f g => @finab_arrow X Y (ab_hom_add (`1 f) (`1 g)))
    (fun X Y => @finab_arrow X Y ab_hom_zero) _ _ _ _ _ _ _ _).
  - intros X Y f f' E g g' H; exact (@padd_respects Ab Ab_Preadditive _ _ _ _ E _ _ H).
  - intros X Y f g h; apply (@padd_assoc Ab Ab_Preadditive).
  - intros X Y f g; apply (@padd_comm Ab Ab_Preadditive).
  - intros X Y f; apply (@padd_zero_left Ab Ab_Preadditive).
  - intros X Y Z h f g; apply (@compose_padd_left Ab Ab_Preadditive).
  - intros X Y Z f g h; apply (@compose_padd_right Ab Ab_Preadditive).
  - intros X Y Z f; apply (@compose_pzero_left Ab Ab_Preadditive).
  - intros X Y Z f; apply (@compose_pzero_right Ab Ab_Preadditive).
Defined.

Definition finab_product (X Y : FinAb) : FinAb :=
  (Ab_product (`1 X) (`1 Y); ab_product_finite (`2 X) (`2 Y)).

Definition FinAb_Biproduct (X Y : FinAb) : @Biproduct FinAb FinAb_Zero X Y.
Proof.
  unshelve notypeclasses refine (@Build_Biproduct FinAb FinAb_Zero X Y
    (finab_product X Y)
    (@finab_arrow X (finab_product X Y) (Ab_inl _ _)) (@finab_arrow Y (finab_product X Y) (Ab_inr _ _))
    (@finab_arrow (finab_product X Y) X (Ab_exl _ _)) (@finab_arrow (finab_product X Y) Y (Ab_exr _ _))
    (Ab_exl_inl _ _) (Ab_exr_inr _ _) (Ab_exl_inr _ _) (Ab_exr_inl _ _) _ _).
  - intros Z f g; exact (@finab_unique Z (finab_product X Y) _ (Ab_is_product _ _ _ (`1 f) (`1 g))).
  - intros Z f g; exact (@finab_unique (finab_product X Y) Z _ (Ab_is_coproduct _ _ _ (`1 f) (`1 g))).
Defined.

Definition FinAb_Additive : Additive FinAb :=
  @Build_Additive FinAb FinAb_Zero FinAb_Preadditive
    (@Build_HasBiproducts FinAb FinAb_Zero FinAb_Biproduct)
    (fun X Y f => @finab_arrow X Y (ab_hom_neg (`1 f)))
    (fun _ _ f g E => @abneg_respects Ab Ab_AbEnriched _ _ (`1 f) (`1 g) E)
    (fun _ _ f => @padd_abneg Ab Ab_AbEnriched _ _ (`1 f)).
