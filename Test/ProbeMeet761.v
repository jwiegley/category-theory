Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Construction.Opposite.
Require Import Category.Structure.Cartesian.
Require Import Category.Structure.Cocartesian.
Require Import Category.Structure.Cone.
Require Import Category.Structure.Limit.
Require Import Category.Structure.Limit.Preservation.
Require Import Category.Structure.Limit.Product.
Require Import Category.Structure.Limit.Coproduct.
Require Import Category.Structure.Lattice.Complete.
Require Import Category.Instance.Discrete.
Require Import Category.Instance.Poset.
Require Import Category.Instance.Proset.
Require Import Category.Instance.Proset.Order.
Require Import Category.Instance.Proset.Skeletal.
Require Import Stdlib.Classes.RelationClasses.
Require Import Stdlib.Relations.Relation_Definitions.
Require Import Stdlib.Arith.PeanoNat.
Require Import Category.Instance.Poset.Meet.
Require Import Category.Instance.Poset.Examples.

(** Exercise 1.85: no structure at all on the ambient category. *)
Section Singleton.
  Context {C : Category} (x y : C).

  Example singleton_projection (f : unit → (y ~> x)) :
    unique_obj (iprod_desc (singleton_product x) f) ≈ f tt.
  Proof. reflexivity. Qed.

  Example singleton_injection (f : unit → (x ~> y)) :
    unique_obj (icoprod_desc (singleton_coproduct x) f) ≈ f tt.
  Proof. reflexivity. Qed.
End Singleton.

Section Poset.
  Context {X : Type} {R : relation X} (P : PreOrder R)
    (Anti : @Antisymmetric X eq eq_equiv R) (x : X).

  Example poset_singletons (m j : X) (M : IsGLB R (fun _ : unit => x) m)
    (J : IsLUB R (fun _ : unit => x) j) : (m = x) * (j = x) :=
    (meet_singleton_poset P Anti x m M, join_singleton_poset P Anti x j J).

  Example poset_singleton_join (j : X) (inj : unit → R x j)
    (J : IsIndexedCoproduct (C:=Proset P) (fun _ : unit => x) j inj) : j = x :=
    @join_singleton_skeletal (Proset P) x
      (snd (Proset_Skeletal_iff_Antisymmetric P) Anti) j inj J.

  Context (CP : @Cartesian (Proset P)) (CC : @Cocartesian (Proset P)).

  Example binary_meet_iso : @product_obj (Proset P) CP x x ≅[Proset P] x :=
    @meet_idempotent_thin (Proset P) CP (proset_thin P) x.

  Example binary_join_iso : @Coprod (Proset P) CC x x ≅[Proset P] x :=
    @join_idempotent_thin (Proset P) CC (proset_thin P) x.

  Example binary_equalities :
    (@product_obj (Proset P) CP x x = x) * (@Coprod (Proset P) CC x x = x) :=
    poset_idempotent P Anti x _ _ (cartesian_product_IsGLB P CP x x)
      (cocartesian_coproduct_IsLUB P CC x x).
End Poset.

(** Proposition 1.91: both inequalities are strict for {1} ⊂ {0,1,2}. *)
Section StrictInclusion.
  Let A := fun x : nat => x = 1%nat.
  Let B := fun x : nat => (x <= 2)%nat.
  Let incl : ∀ x, A x → B x.
  Proof. unfold A, B. intros x ->. constructor. constructor. Qed.

  Let small_meet : IsGLB le (comprehension A) 1%nat.
  Proof.
    split.
    - intros [x H]. unfold A in H. subst x. apply Nat.le_refl.
    - intros n h. exact (h (1%nat; eq_refl)).
  Qed.

  Let small_join : IsLUB le (comprehension A) 1%nat.
  Proof.
    split.
    - intros [x H]. unfold A in H. subst x. apply Nat.le_refl.
    - intros n h. exact (h (1%nat; eq_refl)).
  Qed.

  Let big_meet : IsGLB le (comprehension B) 0%nat.
  Proof.
    split.
    - intros [x H]. apply Nat.le_0_l.
    - intros n h. exact (h (0%nat; Nat.le_0_l 2)).
  Qed.

  Let big_join : IsLUB le (comprehension B) 2%nat.
  Proof.
    split.
    - intros [x H]. exact H.
    - intros n h. exact (h (2%nat; Nat.le_refl 2)).
  Qed.

  Example meet_strict : (0 <= 1)%nat * ((1 <= 0)%nat → False).
  Proof.
    split.
    - exact (meet_antitone_subset Nat.le_preorder incl small_meet big_meet).
    - exact (Nat.nle_succ_diag_l 0).
  Qed.

  Example join_strict : (1 <= 2)%nat * ((2 <= 1)%nat → False).
  Proof.
    split.
    - exact (join_monotone_subset Nat.le_preorder incl small_join big_join).
    - exact (Nat.nle_succ_diag_l 1).
  Qed.

  (** The same meet inequality via the general comparison. The restricted
      diagram is a composite, not literally [DiscreteCat_Functor] on A. *)
  Example reindexed_meet : (0 <= 1)%nat.
  Proof.
    pose (K := DiscreteCat_Functor (C:=DiscreteCat {n : nat & B n})
      (fun i : {n : nat & A n} => (comprehension A i; incl _ (projT2 i)))).
    pose (F := DiscreteCat_Functor (C:=Nat_Proset) (comprehension B)).
    exact (limit_reindex K
      (Proset_Limit_general Nat.le_preorder F 0%nat big_meet)
      (Proset_Limit_general Nat.le_preorder (F ◯ K) 1%nat small_meet)).
  Qed.
End StrictInclusion.

Example reindexed_leg {J' J C : Category} (K : J' ⟶ J) (F : J ⟶ C)
  (L : Limit F) (M : Limit (F ◯ K)) (i : J') :
  cone_leg M i ∘ limit_reindex K L M ≈ cone_leg L (K i) :=
  limit_reindex_leg K L M i.

Section DiscretePair.
  Import DiscreteThree.
  Example no_join :
    { x : point & { inj : ∀ i, pq i ~{Proset order}~> x &
      IsIndexedCoproduct (C:=Proset order) pq x inj } } → False.
  Proof. intros [x [inj H]]. exact (discrete3_no_join x inj H). Qed.

  Example no_colimit :
    Colimit (DiscreteCat_Functor (C:=Proset order) (pair_family p q)) → False :=
    discrete3_no_colimit.
End DiscretePair.

Section FourPoints.
  Import Four.
  Example incomparable : (le a b → False) * (le b a → False).
  Proof. split; discriminate. Qed.

  Example opposing_arrows : le c d * le d c := (to meet_iso, from meet_iso).

  Example distinct_limits :
    (c ≠ d) * IsALimit diagram c * IsALimit diagram d * (c ≅[Proset order] d) :=
    two_distinct_meets.

  (** Without antisymmetry even the meet of {c} need not equal c. *)
  Example singleton_counterexample :
    IsGLB le (fun _ : unit => c) d * (d ≅[Proset order] c) * (d ≠ c).
  Proof.
    assert (H : IsGLB le (fun _ : unit => c) d).
    { split.
      - intros []. exact I.
      - intros x h. exact (@PreOrder_Transitive point le order x c d (h tt) I). }
    split.
    - split; [exact H |].
      exact (@meet_singleton (Proset order) c d _ (Proset_IsIndexedProduct order _ _ H)).
    - discriminate.
  Qed.
End FourPoints.
