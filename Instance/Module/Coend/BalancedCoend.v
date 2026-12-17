Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Algebra.Rig.
Require Import Category.Construction.Opposite.
Require Import Category.Construction.FunctorTensor.
Require Import Category.Structure.Preadditive.
Require Import Category.Structure.AbCategory.
Require Import Category.Functor.Opposite.
Require Import Category.Structure.End.Preservation.
Require Import Category.Structure.End.
Require Import Category.Structure.Coend.
Require Import Category.Instance.Sets.
Require Import Category.Instance.CMon.
Require Import Category.Instance.Ab.
Require Import Category.Instance.Rng.
Require Import Category.Instance.Mod.
Require Import Category.Instance.Ab.ModFunctor.
Require Import Category.Instance.Ab.Tensor.
Require Import Category.Instance.Ab.Monoidal.
Require Import Category.Instance.Mod.Bimodule.

(** * The balanced tensor product as a coend (Mac Lane §IX.6)

    The tensor inside the coend is over the integers, not over R.
    Its bilinearity accounts for addition; the two actions of a scalar
    are identified by the cowedge equation. No commutativity is used. *)
Section Modules.
Context {R : RingObject} (A : RModObject (Ring_op R)) (B : RModObject R).
Local Abbreviation BR := (DeloopRig (ring_rig R)).

(** The opposite delooping and the delooping of the opposite ring have
    the same operations but need not have convertible proof fields. *)
Definition right_module_functor : BR^op ⟶ Ab.
Proof using Type A.
  refine {| fobj := fun _ : BR^op => (rm_ab A : Ab);
           fmap := fun _ _ r => module_act A r;
           fmap_respects := @fmap_respects _ _ (functor_of_module A);
           fmap_id := @fmap_id _ _ (functor_of_module A);
           fmap_comp := @fmap_comp _ _ (functor_of_module A) |}.
Defined.

Definition right_ring_enrichment : AbEnriched (BR^op).
Proof.
  pose (E := DeloopRing_AbEnriched (Ring_op R)).
  pose (P := @abenriched_preadditive _ E).
  exact (@Build_AbEnriched (BR^op)
    (@Build_Preadditive (BR^op) (@padd _ P) (@pzero _ P) (@padd_respects _ P)
      (@padd_assoc _ P) (@padd_comm _ P) (@padd_zero_left _ P)
      (@compose_padd_left _ P) (@compose_padd_right _ P)
      (@compose_pzero_left _ P) (@compose_pzero_right _ P))
    (@abneg _ E) (@abneg_respects _ E) (@padd_abneg _ E)).
Defined.
Definition right_module_additive :
  @AdditiveFunctor _ _ right_ring_enrichment Ab_AbEnriched right_module_functor.
Proof. constructor; exact (@fmap_padd _ _ _ _ _ (functor_of_module_additive A)). Defined.

Definition module_integrand := tensor_integrand right_module_functor (functor_of_module B).
Local Abbreviation ZTensor := (AbTensor (rm_ab A) (rm_ab B)).
Local Abbreviation Balanced := (BalTensor A B).

(** In each direction remove the action of the unit on the untouched
    factor by [rm_smul_one]. The generator calculation determines the
    entire map out of the abelian-group tensor. *)
Section Balance.
Context {G : AbObject} (k : AbHom ZTensor G).
Definition balances : Type := ∀ r a b,
  cmon_map k (ts_gen (rm_smul A r a) b) ≈ cmon_map k (ts_gen a (rm_smul B r b)).

Lemma balance_cowedge (h : balances) : Cowedge_cond module_integrand G (fun _ => k).
Proof.
  intros [] [] r z; refine (@tensor_hom_ext (rm_ab A) (rm_ab B) G _ _ _ z).
  intros a b.
  refine (transitivity (proper_morphism (cmon_map k) _ _
    (te_gen (reflexivity _) (rm_smul_one B b))) _).
  refine (transitivity (h r a b) _).
  symmetry; exact (proper_morphism (cmon_map k) _ _
    (te_gen (rm_smul_one A a) (reflexivity _))).
Qed.
Lemma cowedge_balance (h : Cowedge_cond module_integrand G (fun _ => k)) : balances.
Proof.
  intros r a b; pose proof (h ttt ttt r (ts_gen a b)) as e.
  refine (transitivity _ (transitivity e _)).
  - symmetry; exact (proper_morphism (cmon_map k) _ _
      (te_gen (reflexivity _) (rm_smul_one B b))).
  - exact (proper_morphism (cmon_map k) _ _
      (te_gen (rm_smul_one A a) (reflexivity _))).
Qed.

Definition balanced_map (h : balances) : BalBiadditive A B G.
Proof using Type k.
  refine (@Build_BalBiadditive R A B G (fun a b => cmon_map k (ts_gen a b)) _ _ _ h).
  - intros a a' e b b' e'; exact (proper_morphism (cmon_map k) _ _ (te_gen e e')).
  - intros a a' b.
    refine (transitivity (proper_morphism (cmon_map k) _ _ (te_bilin_l a a' b)) _).
    exact (cmon_map_plus k _ _).
  - intros a b b'.
    refine (transitivity (proper_morphism (cmon_map k) _ _ (te_bilin_r a b b')) _).
    exact (cmon_map_plus k _ _).
Defined.
End Balance.

Definition balance_projection : AbHom ZTensor Balanced :=
  tensor_ump (@Build_Bilinear (rm_ab A) (rm_ab B) Balanced bs_gen
    (bal_respects bal_gen) (bal_add_l bal_gen) (bal_add_r bal_gen)).
Lemma balance_projection_cond : Cowedge_cond module_integrand Balanced (fun _ => balance_projection).
Proof. apply balance_cowedge; intros r a b; exact (@be_balance R A B r a b). Qed.

Definition balanced_coend : Coend module_integrand.
Proof.
  refine (@Build_Coend BR Ab module_integrand Balanced
    (fun _ => balance_projection) balance_projection_cond _).
  intros G i hi.
  assert (h : balances (i ttt)).
  { apply cowedge_balance; intros [] []; exact (hi ttt ttt). }
  pose (β := balanced_map (i ttt) h).
  refine (Build_Unique _ _ _ (bal_med β) _ _).
  - intros [] z; refine (@tensor_hom_ext (rm_ab A) (rm_ab B) G _ _ _ z).
    intros a b; reflexivity.
  - intros u hu; symmetry; apply (bal_med_unique β u); intros a b.
    exact (hu ttt (ts_gen a b)).
Defined.

(** In [Ab^op] the comparison of ends goes the other way on arrows.
    Returning to [Ab] makes the map out of the chosen coend the one
    induced by the projection onto balanced sums. *)
Definition module_tensor_coend (E : Coend module_integrand) :
  functor_tensor right_module_functor (functor_of_module B) E ≅[Ab] Balanced :=
  @Isomorphism_Opposite (Ab^op) _ _
    (end_comparison (@ump_ends _ _ _ E) (@ump_ends _ _ _ balanced_coend)).

Lemma module_tensor_coend_gen (E : Coend module_integrand) (a : A) (b : B) :
  cmon_map (to (module_tensor_coend E))
    (cmon_map (@coend_inj _ _ _ E ttt) (ts_gen a b)) ≈ @bs_gen R A B a b.
Proof.
  exact (unique_property (@ump_ends _ _ _ E (@end_wedge _ _ _ balanced_coend)) ttt
    (ts_gen a b)).
Qed.
End Modules.
