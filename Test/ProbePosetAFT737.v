Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Instance.Proset.
Require Import Category.Instance.Proset.Monotone.
Require Import Category.Instance.Proset.Galois.
Require Import Category.Adjunction.Choice.
Require Import Category.Instance.Pos.AFT.
Require Import Category.Instance.Pos.AFT.Meet.
Require Import Category.Instance.Pos.AFT.Binary.
Require Import Category.Instance.Proset.Order.
Require Import Category.Instance.Proset.Limit.
Require Import Category.Structure.Cartesian.
Require Import Category.Structure.Cocartesian.
Require Import Category.Functor.Structure.Cartesian.
Require Import Category.Functor.Opposite.
Require Import Category.Construction.Opposite.
Require Import Stdlib.Arith.PeanoNat.
Require Import Category.Structure.Quantale.
Require Import Category.Structure.Lattice.Complete.
Require Import Stdlib.Classes.RelationClasses.
Require Import Stdlib.Relations.Relation_Definitions.
Require Import Category.Instance.Quantale.Bool.
Require Import Category.Test.ProbeQuantale799.

(** Counterexample to the binary reading of the prose after Seven
    Sketches Proposition 1.111. The source has all joins and the target
    may be supplied with all joins under explicit informative WLEM. *)
Definition f (_ : unit) : bool := true.
Definition source_binary_join (_ _ : unit) : unit := tt.
Definition target_binary_join := orb.

Lemma source_binary_join_lub (a b : unit) :
  IsLUB trivial_rel (pair_family a b) (source_binary_join a b).
Proof.
  split.
  - intros i. exact I.
  - intros n H. exact I.
Qed.

Lemma target_binary_join_lub (a b : bool) :
  IsLUB bool_le (pair_family a b) (target_binary_join a b).
Proof.
  unfold IsLUB, IsGLB, IsLowerBound, pair_family, target_binary_join, bool_le, op_rel.
  destruct a, b; split.
  all: try (intros []; simpl; intuition congruence).
  all: intros [] H; pose proof (H true) as H1; pose proof (H false) as H2;
       simpl in *; intuition congruence.
Qed.

Lemma binary_no_effect (a b : unit) :
  bool_le (f (source_binary_join a b)) (target_binary_join (f a) (f b)) *
  bool_le (target_binary_join (f a) (f b)) (f (source_binary_join a b)).
Proof. unfold f, source_binary_join, target_binary_join, bool_le. split; auto. Qed.

Definition binary_generative_effect : Prop :=
  ex (fun a : unit => ex (fun b : unit =>
    ~ bool_le (f (source_binary_join a b)) (target_binary_join (f a) (f b)))).

Lemma no_binary_generative_effect : ~ binary_generative_effect.
Proof.
  intros [a [b H]]. apply H. exact (fst (binary_no_effect a b)).
Qed.

Lemma not_left_adjoint_order :
  (forall g : bool -> unit,
    (forall p q, bool_le (f p) q <-> trivial_rel p (g q)) -> False).
Proof.
  intros g H. specialize (H tt false). destruct H as [_ backward].
  pose proof (backward I) as absurdity. unfold bool_le, f in absurdity.
  specialize (absurdity eq_refl). discriminate.
Qed.

Definition constant_true_map : @MonotoneFun _ trivial_rel _ bool_le := {|
  mono_map := f;
  mono_pres := fun x y h => fun _ => eq_refl
|}.
Definition constant_true_functor : Proset trivial_preorder ⟶ Proset bool_PreOrder :=
  Functor_of_monotone trivial_preorder bool_PreOrder constant_true_map.

Lemma constant_true_no_right_adjoint : HasRightAdjoint constant_true_functor -> False.
Proof.
  intros [U H].
  pose (G := GaloisOfAdjunction trivial_preorder bool_PreOrder constant_true_functor U H).
  pose proof (gal_from G tt false I) as bad.
  change (bool_le true false) in bad. unfold bool_le in bad.
  specialize (bad eq_refl). discriminate.
Qed.

Lemma constant_true_has_arbitrary_join_effect :
  NoArbitraryJoinEffect trivial_preorder bool_PreOrder constant_true_functor -> False.
Proof.
  intro H.
  pose (J := @q_joins _ _ _ trivial_quantale False (@empty_family unit)).
  destruct J as [m Hm]. destruct m.
  pose proof (H False (@empty_family unit) tt Hm false (fun e => match e with end)) as bad.
  change (bool_le true false) in bad. unfold bool_le in bad.
  specialize (bad eq_refl). discriminate.
Qed.

Definition source_all_joins : HasAllJoins trivial_rel := @q_joins _ _ _ trivial_quantale.
Definition target_all_joins (wlem : forall P : Prop, (~P) + (~~P)) : HasAllJoins bool_le := bool_joins wlem.


Section BoolIdentity.
  Context (wlem : forall P : Prop, (~P) + (~~P)).
  Local Definition J := bool_joins wlem.
  Local Definition M := all_meets_of_joins J.
  Local Definition BI : Proset bool_PreOrder ⟶ Proset bool_PreOrder := Id.
  Local Definition BJ : PreservesJoins bool_PreOrder bool_PreOrder BI :=
    fun Ix d m h => h.
  Local Definition BM : PreservesMeets bool_PreOrder bool_PreOrder BI :=
    fun Ix d m h => h.

  Definition bool_identity_meet_adjunction :=
    left_adjunction bool_PreOrder bool_PreOrder BI M BM.
  Definition bool_identity_join_adjunction :=
    right_adjunction bool_PreOrder bool_PreOrder BI J BJ.

  Example bool_identity_right_value (b : bool) :
    right_value bool_PreOrder bool_PreOrder BI J b = b.
  Proof.
    apply (TotalOrder_Antisymmetric bool_TotalOrder).
    - exact (right_value_from bool_PreOrder bool_PreOrder BI J BJ _ b
        (@PreOrder_Reflexive bool bool_le bool_PreOrder _)).
    - exact (right_value_to bool_PreOrder bool_PreOrder BI J b b
        (@PreOrder_Reflexive bool bool_le bool_PreOrder b)).
  Qed.
  Example bool_identity_left_value (b : bool) :
    left_value bool_PreOrder bool_PreOrder BI M b = b.
  Proof.
    apply (TotalOrder_Antisymmetric bool_TotalOrder).
    - exact (snd (left_value_rule bool_PreOrder bool_PreOrder BI M BM b b)
        (@PreOrder_Reflexive bool bool_le bool_PreOrder b)).
    - exact (fst (left_value_rule bool_PreOrder bool_PreOrder BI M BM b _)
        (@PreOrder_Reflexive bool bool_le bool_PreOrder _)).
  Qed.
End BoolIdentity.

Definition nat_cocartesian : @Cocartesian (Proset Nat.le_preorder) :=
  Proset_Cocartesian Nat.le_preorder Nat.max Nat.le_max_l Nat.le_max_r
    (fun n x y => Nat.max_lub x y n).

Definition nat_shift_products (k : nat) :
  @CartesianFunctor (Proset Nat.le_preorder) (Proset Nat.le_preorder)
    (GaloisFunctor_r _ _ (nat_shift_galois k)) Nat_Cartesian Nat_Cartesian :=
  preorder_right_preserves_binary_meets Nat.le_preorder Nat.le_preorder _ _
    (nat_shift_adjunction k) Nat_Cartesian Nat_Cartesian.

Definition nat_shift_coproducts (k : nat) :
  @CartesianFunctor ((Proset Nat.le_preorder)^op) ((Proset Nat.le_preorder)^op)
    ((GaloisFunctor_l _ _ (nat_shift_galois k))^op) nat_cocartesian nat_cocartesian :=
  preorder_left_preserves_binary_joins Nat.le_preorder Nat.le_preorder _ _
    (nat_shift_adjunction k) nat_cocartesian nat_cocartesian.

(** Completeness does not imply skeletalness: selected joins need only be
    unique up to the preorder equivalence, not equality of carriers. *)
Definition indiscrete_bool_rel (_ _ : bool) : Prop := True.
Definition indiscrete_bool_preorder : PreOrder indiscrete_bool_rel.
Proof. constructor; unfold indiscrete_bool_rel; auto. Defined.
Definition indiscrete_bool_joins : HasAllJoins indiscrete_bool_rel.
Proof.
  intros Ix d. exists false. split.
  - intros i; exact I.
  - intros n H; exact I.
Defined.
Definition indiscrete_identity_preserves :
  PreservesJoins indiscrete_bool_preorder indiscrete_bool_preorder Id :=
  fun Ix d m h => h.
Definition indiscrete_identity_adjunction :=
  right_adjunction indiscrete_bool_preorder indiscrete_bool_preorder Id
    indiscrete_bool_joins indiscrete_identity_preserves.
Example indiscrete_right_value_true :
  right_value indiscrete_bool_preorder indiscrete_bool_preorder Id
    indiscrete_bool_joins true = false := eq_refl.
Example indiscrete_right_value_not_equal :
  right_value indiscrete_bool_preorder indiscrete_bool_preorder Id
    indiscrete_bool_joins true <> true.
Proof. discriminate. Qed.

(** The explicit adjoint formulas are visible on the selected functors;
    object universes may differ and bound-index levels may be larger. *)
Section FormulaUniverses.
  Universes a b j k.
  Constraint a < b.
  Constraint a < j.
  Constraint b < k.
  Context {A : Type@{a}} {B : Type@{b}} {R : relation A} {S : relation B}.
  Context (P : PreOrder R) (Q : PreOrder S)
          (F : Proset P ⟶ Proset Q) (U : Proset Q ⟶ Proset P).
  Context (J : HasAllJoins@{a _ _ j _ _} R)
          (M : HasAllMeets@{b _ k _ _} S).
  Context (HJ : PreservesJoins P Q F) (HM : PreservesMeets P Q U).

  Example selected_right_formula (y : B) :
    (projT1 (fst (join_preserves_iff_right_adjoint P Q F J) HJ)) y =
    projT1 (J _ (fun t : {x : A & S (F x) y} => projT1 t)) := eq_refl.
  Example selected_left_formula (x : A) :
    (projT1 (fst (meet_preserves_iff_left_adjoint P Q U M) HM)) x =
    projT1 (M _ (fun t : {y : B & R x (U y)} => projT1 t)) := eq_refl.
End FormulaUniverses.

Example nat_shift_join_3_4 :
  IsLUB Nat.le
    (fun i : bool => (GaloisFunctor_l _ _ (nat_shift_galois 1%nat)) (pair_family 3%nat 4%nat i))
    ((GaloisFunctor_l _ _ (nat_shift_galois 1%nat)) 4%nat) :=
  left_adjoint_preserves_joins Nat.le_preorder Nat.le_preorder
    (GaloisFunctor_l _ _ (nat_shift_galois 1%nat))
    (GaloisFunctor_r _ _ (nat_shift_galois 1%nat)) (nat_shift_adjunction 1%nat)
    bool (pair_family 3%nat 4%nat) 4%nat
    (cocartesian_coproduct_IsLUB Nat.le_preorder nat_cocartesian 3%nat 4%nat).

Example nat_shift_meet_3_4 :
  IsGLB Nat.le
    (fun i : bool => (GaloisFunctor_r _ _ (nat_shift_galois 1%nat)) (pair_family 3%nat 4%nat i))
    ((GaloisFunctor_r _ _ (nat_shift_galois 1%nat)) 3%nat) :=
  right_adjoint_preserves_meets Nat.le_preorder Nat.le_preorder
    (GaloisFunctor_r _ _ (nat_shift_galois 1%nat))
    (GaloisFunctor_l _ _ (nat_shift_galois 1%nat)) (nat_shift_adjunction 1%nat)
    bool (pair_family 3%nat 4%nat) 3%nat
    (cartesian_product_IsGLB Nat.le_preorder Nat_Cartesian 3%nat 4%nat).

Example nat_shift_join_value :
  (GaloisFunctor_l _ _ (nat_shift_galois 1%nat)) 4%nat = 3%nat := eq_refl.
Example nat_shift_meet_value :
  (GaloisFunctor_r _ _ (nat_shift_galois 1%nat)) 3%nat = 4%nat := eq_refl.

Section ReverseCarrierUniverses.
  Universes a b j k.
  Constraint b < a.
  Constraint a < j.
  Constraint b < k.
  Context {A : Type@{a}} {B : Type@{b}} {R : relation A} {S : relation B}.
  Context (P : PreOrder R) (Q : PreOrder S)
          (F : Proset P ⟶ Proset Q) (U : Proset Q ⟶ Proset P).
  Context (J : HasAllJoins@{a _ _ j _ _} R)
          (M : HasAllMeets@{b _ k _ _} S).
  Context (HJ : PreservesJoins P Q F) (HM : PreservesMeets P Q U).

  Example reversed_right_formula (y : B) :
    (projT1 (fst (join_preserves_iff_right_adjoint P Q F J) HJ)) y =
    projT1 (J _ (fun t : {x : A & S (F x) y} => projT1 t)) := eq_refl.
  Example reversed_left_formula (x : A) :
    (projT1 (fst (meet_preserves_iff_left_adjoint P Q U M) HM)) x =
    projT1 (M _ (fun t : {y : B & R x (U y)} => projT1 t)) := eq_refl.
End ReverseCarrierUniverses.
