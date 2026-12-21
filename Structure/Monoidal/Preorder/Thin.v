Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Functor.Bifunctor.
Require Import Category.Construction.Product.
Require Import Category.Structure.Thin.
Require Import Category.Structure.Monoidal.
Require Import Category.Structure.Monoidal.Braided.
Require Import Category.Structure.Monoidal.Symmetric.

(** * Monoidal data on a thin category

    The hom-types themselves form a Type-valued preorder.  On a thin
    category, tensoring arrows and opposing unit/associativity arrows
    supply all the categorical coherence automatically.  Adding a swap
    gives the symmetric case.  Conversely every monoidal or symmetric
    monoidal structure supplies this data; [thin_data_roundtrip] and
    [thin_sym_data_roundtrip] recover the arrow-valued data definitionally.
    The reverse round trip is not claimed to identify whole structure
    records.  This is not the Prop-squashed [thin_preorder] construction,
    whose inverse needs the explicit [HomChoice] of [Structure/Thin.v]. *)

Record ThinTensorData (C : Category) : Type := {
  ttd_unit : C;
  ttd_tensor : C -> C -> C;
  ttd_map : forall {a b c d : C}, a ~> b -> c ~> d -> ttd_tensor a c ~> ttd_tensor b d;
  ttd_left_to : forall x : C, ttd_tensor ttd_unit x ~> x;
  ttd_left_from : forall x : C, x ~> ttd_tensor ttd_unit x;
  ttd_right_to : forall x : C, ttd_tensor x ttd_unit ~> x;
  ttd_right_from : forall x : C, x ~> ttd_tensor x ttd_unit;
  ttd_assoc_to : forall x y z : C, ttd_tensor (ttd_tensor x y) z ~> ttd_tensor x (ttd_tensor y z);
  ttd_assoc_from : forall x y z : C, ttd_tensor x (ttd_tensor y z) ~> ttd_tensor (ttd_tensor x y) z
}.
Arguments ttd_unit {C} _.
Arguments ttd_tensor {C} _ _ _.
Arguments ttd_map {C} _ {a b c d} _ _.
Arguments ttd_left_to {C} _ _.
Arguments ttd_left_from {C} _ _.
Arguments ttd_right_to {C} _ _.
Arguments ttd_right_from {C} _ _.
Arguments ttd_assoc_to {C} _ _ _ _.
Arguments ttd_assoc_from {C} _ _ _ _.
Record ThinSymTensorData (C : Category) : Type := {
  tst_tensor : ThinTensorData C;
  tst_swap : forall x y : C, ttd_tensor tst_tensor x y ~> ttd_tensor tst_tensor y x
}.
Arguments tst_tensor {C} _.
Arguments tst_swap {C} _ _ _.

Definition thin_monoidal_data {C : Category} (M : @Monoidal C) : ThinTensorData C := {|
  ttd_unit := @I C M;
  ttd_tensor := fun x y => @tensor C M (x,y);
  ttd_map := fun a b c d f g => @bimap _ _ _ (@tensor C M) a b c d f g;
  ttd_left_to := fun x => to (@unit_left C M x);
  ttd_left_from := fun x => from (@unit_left C M x);
  ttd_right_to := fun x => to (@unit_right C M x);
  ttd_right_from := fun x => from (@unit_right C M x);
  ttd_assoc_to := fun x y z => to (@tensor_assoc C M x y z);
  ttd_assoc_from := fun x y z => from (@tensor_assoc C M x y z)
|}.
Definition thin_symmetric_data {C : Category} (S : @SymmetricMonoidal C) : ThinSymTensorData C := {|
  tst_tensor := thin_monoidal_data S;
  tst_swap := fun x y => @braid C (@symmetric_is_braided C S) x y
|}.

Definition thin_tensor_functor {C : Category} (T : Thin C) (D : ThinTensorData C) : C ∏ C ⟶ C.
Proof.
  refine (@Build_Functor (C ∏ C) C (fun xy => ttd_tensor D (fst xy) (snd xy))
    (fun xy zw fg => ttd_map D (fst fg) (snd fg)) _ _ _).
  - intros [a b] [c d] [f g] [f' g'] _; apply T.
  - intros [a b]; apply T.
  - intros [a b] [c d] [e f] [g h] [i j]; apply T.
Defined.

Definition thin_monoidal_of_data {C : Category} (T : Thin C) (D : ThinTensorData C) : @Monoidal C.
Proof.
  refine (@Build_Monoidal C (ttd_unit D) (thin_tensor_functor T D)
     (fun x => @thin_iso C T _ _ (ttd_left_to D x) (ttd_left_from D x))
     (fun x => @thin_iso C T _ _ (ttd_right_to D x) (ttd_right_from D x))
     (fun x y z => @thin_iso C T _ _ (ttd_assoc_to D x y z) (ttd_assoc_from D x y z))
     _ _ _ _ _ _ _ _); intros; apply T.
Defined.

Definition thin_braided_of_data {C : Category} (T : Thin C) (D : ThinSymTensorData C) : @BraidedMonoidal C.
Proof.
  refine (@Build_BraidedMonoidal C (thin_monoidal_of_data T (tst_tensor D))
      (fun x y => tst_swap D x y) _ _ _).
  - unfold Naturality.natural; cbn; intros; apply T.
  - intros; apply T.
  - intros; apply T.
Defined.
Definition thin_symmetric_of_data {C : Category} (T : Thin C) (D : ThinSymTensorData C) : @SymmetricMonoidal C.
Proof.
  refine (@Build_SymmetricMonoidal C (thin_braided_of_data T D) _); intros; apply T.
Defined.

Definition thin_monoidal_iff_data {C : Category} (T : Thin C) : (@Monoidal C) ↔ ThinTensorData C :=
  (thin_monoidal_data, thin_monoidal_of_data T).
Definition thin_symmetric_iff_data {C : Category} (T : Thin C) : (@SymmetricMonoidal C) ↔ ThinSymTensorData C :=
  (thin_symmetric_data, thin_symmetric_of_data T).
Lemma thin_data_roundtrip {C : Category} (T : Thin C) (D : ThinTensorData C) :
  thin_monoidal_data (thin_monoidal_of_data T D) = D.
Proof. destruct D; reflexivity. Qed.
Lemma thin_sym_data_roundtrip {C : Category} (T : Thin C) (D : ThinSymTensorData C) :
  thin_symmetric_data (thin_symmetric_of_data T D) = D.
Proof. destruct D as [D swap]; destruct D; reflexivity. Qed.
