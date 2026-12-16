Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Construction.Opposite.
Require Import Category.Construction.Product.
Require Import Category.Functor.Diagonal.
Require Import Category.Functor.Bifunctor.
Require Import Category.Functor.Hom.Limit.
Require Import Category.Instance.Fun.
Require Import Category.Instance.One.
Require Import Category.Instance.Two.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Regular.
Require Import Category.Instance.Sets.Coend.
Require Import Category.Instance.Sets.Cocomplete.
Require Import Category.Structure.Complete.
Require Import Category.Structure.Monoidal.
Require Import Category.Structure.Coend.
Require Import Category.Structure.Limit.Power.SetoidCopower.
Require Import Category.Construction.FunctorTensor.

(** The monoidal product is taken in the fibres, before the coend.
    The nonidentity arrow of the walking arrow glues the summands. *)
Local Abbreviation B := bool_setoid_object.
Local Abbreviation W := (@Diagonal Sets (_2^op) B).
Local Abbreviation V := (@Diagonal Sets _2 unit_setoid_object).
Local Abbreviation E := (SetsCoend (tensor_integrand W V)).
Example tensor_is_sum_quotient :
  functor_tensor W V E = coend_apex_setoid (tensor_integrand W V) := eq_refl.
Example tensor_glue (b : bool) :
  @equiv _ (is_setoid (functor_tensor W V E))
    (functor_tensor_inj W V E TwoX (b, ttt)) (functor_tensor_inj W V E TwoY (b, ttt)).
Proof. exact (functor_tensor_balance W V E TwoXY (b, ttt)). Qed.

(** Index equivalence is not equality of the underlying booleans. *)
Local Abbreviation coarse := (sets_coarse True).
Example quotient_glue :
  setoid_inj Sets_Cocomplete coarse B false ≈ setoid_inj Sets_Cocomplete coarse B true.
Proof.
  apply (setoid_inj_respects Sets_Cocomplete coarse B false true); right; exact Logic.I.
Qed.

(** In the copower coend, the arrow X → Y can act on either hom. *)
Definition hom_inputs : ([_2^op, Sets] ∏ [_2, Sets])%category :=
  (@HomTo _2 TwoY, @HomFrom _2 TwoX).
Example move_arrow :
  copower_tensor_leg Sets_Cocomplete hom_inputs TwoX TwoXY TwoIdX ≈
  copower_tensor_leg Sets_Cocomplete hom_inputs TwoY TwoIdY TwoXY.
Proof.
  exact (copower_tensor_balance Sets_Cocomplete hom_inputs TwoXY TwoIdY TwoIdX).
Qed.

Section Sizes.
Universes o h d.
Constraint o < h.
Constraint h < d.
Context {C : Category@{o h h}} {D : Category@{d h h}} (H : @Cocomplete@{h h h d} D).
Example tensor_type : [C^op, Sets] ∏ [C, D] ⟶ D := CopowerTensor H.
End Sizes.

(** Both transformations matter. Take the tensor over 1 of two
    singleton diagrams to that of two Boolean diagrams. Read the
    result back by a cowedge, independently of the chosen colimits. *)
Local Abbreviation Inputs := ([_1^op, Sets] ∏ [_1, Sets])%category.
Definition constants (A : Sets) : Inputs := (@Diagonal Sets (_1^op) A, @Diagonal Sets _1 A).
Local Abbreviation src := (constants unit_setoid_object).
Local Abbreviation dst := (constants B).
Definition picks : src ~{Inputs}~> dst :=
  (fmap[Diagonal (_1^op)] pick_true, fmap[Diagonal _1] pick_false).

Definition tag (b : B) : B ~{Sets}~> (B ⨂ B)%object.
Proof.
  unshelve notypeclasses refine {| morphism := fun t => (b, t) |}.
  intros x y e; split; [reflexivity|exact e].
Defined.
Lemma tag_proper : Proper (equiv ==> equiv) tag.
Proof. intros b c e t; split; [exact e|reflexivity]. Qed.
Local Abbreviation read_pair := (setoid_copower_ump Sets_Cocomplete B B tag tag_proper).
Local Abbreviation K := (paired_diagram (SetoidCopower Sets_Cocomplete) dst).
Lemma read_cowedge : Cowedge_cond K (B ⨂ B)%object (fun _ => unique_obj read_pair).
Proof.
  intros x y f.
  change (unique_obj read_pair ∘ bimap[SetoidCopower Sets_Cocomplete] (@id Sets B) (@id Sets B) ≈
          unique_obj read_pair ∘ bimap[SetoidCopower Sets_Cocomplete] (@id Sets B) (@id Sets B)).
  reflexivity.
Qed.
Local Abbreviation cp := (copower_coend Sets_Cocomplete dst).
Local Abbreviation decode := (coend_med cp _ _ read_cowedge).
Example read_both :
  decode (fmap[CopowerTensor Sets_Cocomplete] picks
    (copower_tensor_leg Sets_Cocomplete src ttt ttt ttt)) ≈ (true, false).
Proof.
  etransitivity.
  - apply proper_morphism; exact (copower_tensor_action Sets_Cocomplete picks ttt ttt ttt).
  - etransitivity.
    + exact (coend_med_inj cp _ _ read_cowedge ttt (setoid_inj Sets_Cocomplete B B true false)).
    + exact (unique_property read_pair true false).
Qed.
