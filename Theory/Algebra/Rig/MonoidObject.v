Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Structure.Monoidal.
Require Import Category.Structure.Monoid.
Require Import Category.Theory.Algebra.Monoid.
Require Import Category.Theory.Algebra.Monoid.Product.
Require Import Category.Theory.Algebra.CommutativeMonoid.
Require Import Category.Theory.Algebra.Rig.
Require Import Category.Instance.Sets.
Require Import Category.Instance.CMon.
Require Import Category.Instance.CMon.Tensor.
Require Import Category.Instance.CMon.Monoidal.

(** * Rigs as internal monoids (Seven Sketches, Example 5.73)

    The two distributivity laws and the two annihilation laws are
    precisely the data needed to extend multiplication over the tensor.
    The unit map sends n to the sum of n copies of one. *)

Definition NMon_extend@{s +} (A : CMonObject@{s s s}) (a : carrier A) : CMonHom NMon@{s} A.
Proof.
  unshelve refine (@Build_CMonHom NMon A (@Build_SetoidMorphism _ _ _ _ (fun n => nat_smul A n a) _) _ _).
  - intros n m H. rewrite (NMon_eq n m H). reflexivity.
  - reflexivity.
  - intros n m. apply nat_smul_add.
Defined.

Lemma NMon_ext {A : CMonObject} (f g : CMonHom NMon A) :
  f NMon_one ≈ g NMon_one → f ≈ g.
Proof.
  intros E n. rewrite <- (nat_smul_NMon_one n).
  rewrite !nat_smul_hom. apply nat_smul_respects. exact E.
Qed.

Section FromRig.
Context (R : RigObject).
Local Abbreviation A := (rig_cmon R).

Definition rig_bilinear : Bilinear A A A :=
  @Build_Bilinear A A A (rig_mul R) (rig_mul_respects R)
    (rig_distr_r R) (rig_distr_l R) (rig_mul_zero_l R) (rig_mul_zero_r R).

Definition rig_monoid : @MonoidObject CMon CMon_Monoidal A.
Proof.
  refine (@Build_MonoidObject CMon CMon_Monoidal A
    (NMon_extend A (rig_one R)) (tensor_ump rig_bilinear) _ _ _).
  - intro s; revert s. apply tensor_hom_ext. intros n a.
    change (rig_mul R (nat_smul A n (rig_one R)) a ≈ nat_smul A n a).
    induction n; cbn.
    + apply rig_mul_zero_l.
    + rewrite rig_distr_r, rig_mul_one_l, IHn. reflexivity.
  - intro s; revert s. apply tensor_hom_ext. intros a n.
    change (rig_mul R a (nat_smul A n (rig_one R)) ≈ nat_smul A n a).
    induction n; cbn.
    + apply rig_mul_zero_r.
    + rewrite rig_distr_l, rig_mul_one_r, IHn. reflexivity.
  - intro s; revert s. apply tensor_hom_ext2. intros a b c. apply rig_mul_assoc.
Defined.

Definition commutative_rig_monoid (H : ∀ a b, rig_mul R a b ≈ rig_mul R b a) :
    @CommutativeMonoid CMon CMon_Symmetric A.
Proof.
  refine (@Build_CommutativeMonoid CMon CMon_Symmetric A
    (Monoid_of_MonoidObject rig_monoid) _).
  intro s; revert s. apply tensor_hom_ext. intros a b. exact (H b a).
Defined.
End FromRig.

Section ToRig.
Context {A : CMonObject} (M : @MonoidObject CMon CMon_Monoidal A).
Local Abbreviation mul := (@mappend _ _ _ M).
Local Abbreviation unit_map := (@mempty _ _ _ M).

Definition monoid_rig : RigObject.
Proof using Type A M.
  refine (@Build_RigObject (cmon_setoid A) (cmon_zero A) (cmon_plus A)
    (cmon_map unit_map NMon_one) (bilin_map (tensor_restrict mul))
    (cmon_plus_respects A) (bilin_respects (tensor_restrict mul))
    (cmon_plus_assoc A) (cmon_plus_comm A) (cmon_plus_zero_l A)
    _ _ _ (bilin_add_r (tensor_restrict mul)) (bilin_add_l (tensor_restrict mul))
    (bilin_zero_l (tensor_restrict mul)) (bilin_zero_r (tensor_restrict mul)) (cmon_prop A)).
  - intros a b c. exact (@mappend_assoc _ _ _ M
      (@ts_gen (CMonTensor A A) A (ts_gen a b) c)).
  - intro a. exact (transitivity (@mempty_left _ _ _ M (ts_gen NMon_one a)) (nat_smul_one A a)).
  - intro a. exact (transitivity (@mempty_right _ _ _ M (ts_gen a NMon_one)) (nat_smul_one A a)).
Defined.

Lemma monoid_roundtrip_mu : @mappend _ _ _ (rig_monoid monoid_rig) ≈[CMon] mul.
Proof. intro s; revert s. apply tensor_hom_ext. intros a b. reflexivity. Qed.

Lemma monoid_roundtrip_eta : @mempty _ _ _ (rig_monoid monoid_rig) ≈[CMon] unit_map.
Proof. apply NMon_ext. exact (nat_smul_one A (cmon_map unit_map NMon_one)). Qed.
End ToRig.

Lemma rig_roundtrip (R : RigObject) :
  let S := monoid_rig (rig_monoid R) in
  (rig_zero S ≈ rig_zero R) * (∀ a b, rig_add S a b ≈ rig_add R a b) *
  (rig_one S ≈ rig_one R) * (∀ a b, rig_mul S a b ≈ rig_mul R a b).
Proof.
  cbn. repeat split; intros; try reflexivity. apply rig_add_zero_r.
Qed.

(** Bundle the two constructions at the carrier universe of CMon.
    The preceding round trips compare the operations, not proof fields. *)
Definition Rig_iff_MonoidObject_in_CMon@{s o + | s < o +} :
    RigObject@{s s s} ↔ { A : CMonObject@{s s s} &
      @MonoidObject CMon@{o s} CMon_Monoidal A }.
Proof.
  split.
  - intro R. exact (rig_cmon R; rig_monoid R).
  - intros [A M]. exact (monoid_rig M).
Defined.

Lemma commutative_monoid_rig {A : CMonObject} (M : @CommutativeMonoid CMon CMon_Symmetric A) :
  let R := monoid_rig (MonoidObject_of_Monoid (@cmon_monoid _ _ _ M)) in
  ∀ a b, rig_mul R a b ≈ rig_mul R b a.
Proof. intros R a b. exact (@mu_commutative_of_cmon _ _ _ M (ts_gen b a)). Qed.
