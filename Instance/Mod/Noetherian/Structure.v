Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Algebra.Rig.
Require Import Category.Construction.Opposite.
Require Import Category.Construction.Subcategory.
Require Import Category.Instance.CMon.
Require Import Category.Instance.Ab.
Require Import Category.Instance.Mod.
Require Import Category.Instance.Mod.Coproduct.
Require Import Category.Instance.Mod.Bimodule.
Require Import Category.Instance.Mod.FiniteGeneration.
Require Import Category.Structure.Terminal.
Require Import Category.Structure.Initial.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Preadditive.
Require Import Category.Structure.AbCategory.
Require Import Category.Structure.Biproduct.
Require Import Category.Structure.Additive.

(** The full subcategory retains all linear maps and does not remember
    a choice of generators. Its additive structure works over any ring. *)
Definition FGMod_Sub (R : RingObject) : Subcategory (RMod R) :=
  @Build_Subcategory (RMod R) (@FinitelyGenerated R)
    (fun _ _ _ _ _ => True) (fun _ _ _ _ _ _ _ _ _ _ => I) (fun _ _ => I).
Definition FGMod (R : RingObject) : Category := Sub (RMod R) (FGMod_Sub R).
Definition FGMod_Incl (R : RingObject) : FGMod R ⟶ RMod R := Incl _ (FGMod_Sub R).
Definition FGMod_Full (R : RingObject) : Functor.Full (FGMod_Incl R) :=
  Full_Implies_Full_Functor _ (FGMod_Sub R) (fun _ _ _ _ _ => I).

Section AdditiveStructure.
Context {R : RingObject}.
Local Abbreviation C := (FGMod R).

Definition fg_arrow {X Y : C} (f : RModHom (projT1 X) (projT1 Y)) : X ~{C}~> Y :=
  (f; I).

Definition fg_unique {X Y : C} (P : (projT1 X ~{RMod R}~> projT1 Y) -> Type)
  (U : ∃! u, P u) : ∃! u : X ~{C}~> Y, P (projT1 u) :=
  {| unique_obj := fg_arrow (unique_obj U);
     unique_property := unique_property U;
     uniqueness := fun v => uniqueness U (projT1 v) |}.

Definition fg_zero_obj : C := (RMod_trivial R; fg_trivial R).
Definition FGMod_Terminal : @Terminal C :=
  @Build_Terminal C fg_zero_obj
    (fun X => @fg_arrow X fg_zero_obj (RMod_one (projT1 X)))
    (fun X f g => @one_unique (RMod R) (RMod_Terminal R) _ (projT1 f) (projT1 g)).
Definition FGMod_Initial : @Initial C :=
  @Build_Terminal (C^op) fg_zero_obj
    (fun X => @fg_arrow fg_zero_obj X (RMod_zero_hom (projT1 X)))
    (fun X f g => @one_unique ((RMod R)^op) (RMod_Initial R) _ (projT1 f) (projT1 g)).
Definition FGMod_Zero : ZeroObject C :=
  @Build_ZeroObject C FGMod_Terminal FGMod_Initial iso_id.

Definition FGMod_Preadditive : Preadditive C.
Proof.
  unshelve notypeclasses refine (@Build_Preadditive C
    (fun X Y f g => @fg_arrow X Y (rmod_hom_add (projT1 f) (projT1 g)))
    (fun X Y => @fg_arrow X Y rmod_hom_zero) _ _ _ _ _ _ _ _).
  - intros X Y f f' E g g' H; exact (@padd_respects (RMod R) (RMod_Preadditive R) _ _ _ _ E _ _ H).
  - intros X Y f g h; apply (@padd_assoc (RMod R) (RMod_Preadditive R)).
  - intros X Y f g; apply (@padd_comm (RMod R) (RMod_Preadditive R)).
  - intros X Y f; apply (@padd_zero_left (RMod R) (RMod_Preadditive R)).
  - intros X Y Z h f g; apply (@compose_padd_left (RMod R) (RMod_Preadditive R)).
  - intros X Y Z f g h; apply (@compose_padd_right (RMod R) (RMod_Preadditive R)).
  - intros X Y Z f; apply (@compose_pzero_left (RMod R) (RMod_Preadditive R)).
  - intros X Y Z f; apply (@compose_pzero_right (RMod R) (RMod_Preadditive R)).
Defined.

Definition fg_sum (X Y : C) : C :=
  (RMod_product (projT1 X) (projT1 Y); fg_product _ _ (projT2 X) (projT2 Y)).
Definition FGMod_Biproduct (X Y : C) : @Biproduct C FGMod_Zero X Y.
Proof.
  unshelve notypeclasses refine (@Build_Biproduct C FGMod_Zero X Y (fg_sum X Y)
    (@fg_arrow X (fg_sum X Y) (RMod_inl _ _)) (@fg_arrow Y (fg_sum X Y) (RMod_inr _ _))
    (@fg_arrow (fg_sum X Y) X (RMod_exl _ _)) (@fg_arrow (fg_sum X Y) Y (RMod_exr _ _))
    (RMod_exl_inl _ _) (RMod_exr_inr _ _) (RMod_exl_inr _ _) (RMod_exr_inl _ _) _ _).
  - intros Z f g; exact (@fg_unique Z (fg_sum X Y) _ (RMod_is_product _ _ _ (projT1 f) (projT1 g))).
  - intros Z f g; exact (@fg_unique (fg_sum X Y) Z _ (RMod_is_coproduct _ _ _ (projT1 f) (projT1 g))).
Defined.

Definition FGMod_Additive : Additive C :=
  @Build_Additive C FGMod_Zero FGMod_Preadditive
    (@Build_HasBiproducts C FGMod_Zero FGMod_Biproduct)
    (fun X Y f => @fg_arrow X Y (rmod_hom_negate (projT1 f)))
    (fun _ _ f g E => @abneg_respects (RMod R) (RMod_AbEnriched R) _ _ (projT1 f) (projT1 g) E)
    (fun _ _ f => @padd_abneg (RMod R) (RMod_AbEnriched R) _ _ (projT1 f)).
End AdditiveStructure.
