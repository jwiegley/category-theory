Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Functor.Bifunctor.
Require Import Category.Functor.Opposite.
Require Import Category.Construction.Product.
Require Import Category.Functor.Construction.Product.
Require Import Category.Construction.Opposite.
Require Import Category.Construction.Opposite.Monoidal.
Require Import Category.Structure.Thin.
Require Import Category.Structure.Monoidal.
Require Import Category.Structure.Monoidal.Preorder.Weak.
Require Import Category.Structure.Monoidal.Preorder.
Require Import Category.Functor.Structure.Monoidal.
Require Import Category.Instance.Fun.
Require Import Category.Instance.Proset.
Require Import Category.Instance.Proset.Order.
Require Import Category.Functor.Structure.Monoidal.Oplax.
From Stdlib Require Import Classes.RelationClasses Relations.Relation_Definitions.
From Stdlib Require Import Arith.PeanoNat Lia.

Generalizable All Variables.

(** * Monoidal monotones

    Fong and Spivak, Seven Sketches, Definition 2.41 and the remark after
    it (printed pp. 55-56). A monoidal monotone between monoidal preorders
    is a monotone map with [I ≤ f I] and [f x ⊗ f y ≤ f (x ⊗ y)]. The
    strong form asks for mutual order, the strict form for equality, and
    the oplax form reverses both comparisons.

    Over a thin target the coherence laws of [LaxMonoidalFunctor] hold
    automatically, so the two comparisons are the whole structure
    ([lax_iff_comparisons]). Between prosets this gives maps in both
    directions between monoidal monotones and lax monoidal functors
    ([monoidal_monotone_iff_lax]), and likewise for the oplax dual. These
    are pairs of maps with definitional object round trips; equality of
    records or proof fields is not claimed.

    The witnesses on (ℕ, ≤, 0, +) inhabit each level: doubling is strict,
    squaring is lax but not strong, and [min n 1] is oplax but not lax.
    They do not separate strong from strict: ℕ is antisymmetric, so a
    strong monoidal monotone into it is strict. *)

(** Over a thin target the coherence laws hold automatically. *)
Section ThinTarget.
Context {C D : Category} `{MC : @Monoidal C} `{MD : @Monoidal D}.
Context (F : C ⟶ D) (T : Thin D).

Record LaxComparisons : Type := {
  cmp_unit : I ~{D}~> F I;
  cmp_tensor (x y : C) : F x ⨂ F y ~{D}~> F (x ⨂ y)
}.

Definition lax_of_comparisons (L : LaxComparisons) : LaxMonoidalFunctor F.
Proof using T.
  unshelve refine {| lax_pure := cmp_unit L;
                     ap_functor_nat := _ |}.
  - unshelve refine (@Build_Transform (C ∏ C) D ((⨂) ◯ F ∏⟶ F) (F ◯ (⨂))
      _ _ _).
    + intros [x y]; exact (cmp_tensor L x y).
    + intros; apply T.
    + intros; apply T.
  - intros; apply T.
  - intros; apply T.
  - intros; apply T.
Defined.

Definition comparisons_of_lax (L : LaxMonoidalFunctor F) : LaxComparisons :=
  {| cmp_unit := lax_pure; cmp_tensor := fun x y => lax_ap |}.

Definition lax_iff_comparisons : LaxMonoidalFunctor F ↔ LaxComparisons :=
  (comparisons_of_lax, lax_of_comparisons).
End ThinTarget.

(** Seven Sketches, Definition 2.41, over the weak monoidal preorders of
    Remark 2.3. *)
Section MonoidalMonotone.
Context {A B : Type} {RA : relation A} {RB : relation B}
        {P : PreOrder RA} {Q : PreOrder RB}
        (WP : WeakSymmetricMonoidalPreorder P)
        (WQ : WeakSymmetricMonoidalPreorder Q).

Record MonoidalMonotone : Type := {
  mm_map :> A → B;
  mm_monotone : ∀ x y, RA x y → RB (mm_map x) (mm_map y);
  mm_unit : RB (weak_unit WQ) (mm_map (weak_unit WP));
  mm_tensor : ∀ x y,
    RB (weak_tensor WQ (mm_map x) (mm_map y)) (mm_map (weak_tensor WP x y))
}.

Record OplaxMonoidalMonotone : Type := {
  omm_map :> A → B;
  omm_monotone : ∀ x y, RA x y → RB (omm_map x) (omm_map y);
  omm_unit : RB (omm_map (weak_unit WP)) (weak_unit WQ);
  omm_tensor : ∀ x y,
    RB (omm_map (weak_tensor WP x y)) (weak_tensor WQ (omm_map x) (omm_map y))
}.

Record StrongMonoidalMonotone : Type := {
  smm_map :> A → B;
  smm_monotone : ∀ x y, RA x y → RB (smm_map x) (smm_map y);
  smm_unit : mutual_order RB (weak_unit WQ) (smm_map (weak_unit WP));
  smm_tensor : ∀ x y, mutual_order RB
    (weak_tensor WQ (smm_map x) (smm_map y)) (smm_map (weak_tensor WP x y))
}.

Record StrictMonoidalMonotone : Type := {
  stm_map :> A → B;
  stm_monotone : ∀ x y, RA x y → RB (stm_map x) (stm_map y);
  stm_unit : weak_unit WQ = stm_map (weak_unit WP);
  stm_tensor : ∀ x y,
    weak_tensor WQ (stm_map x) (stm_map y) = stm_map (weak_tensor WP x y)
}.

Local Lemma mutual_of_eq {x y : B} (e : x = y) : mutual_order RB x y.
Proof using Q. destruct e; split; reflexivity. Qed.

Definition strict_is_strong (f : StrictMonoidalMonotone) :
  StrongMonoidalMonotone :=
  {| smm_map := f; smm_monotone := stm_monotone f;
     smm_unit := mutual_of_eq (stm_unit f);
     smm_tensor := fun x y => mutual_of_eq (stm_tensor f x y) |}.

Definition strong_is_lax (f : StrongMonoidalMonotone) : MonoidalMonotone :=
  {| mm_map := f; mm_monotone := smm_monotone f;
     mm_unit := proj1 (smm_unit f);
     mm_tensor := fun x y => proj1 (smm_tensor f x y) |}.

Definition strong_is_oplax (f : StrongMonoidalMonotone) :
  OplaxMonoidalMonotone :=
  {| omm_map := f; omm_monotone := smm_monotone f;
     omm_unit := proj2 (smm_unit f);
     omm_tensor := fun x y => proj2 (smm_tensor f x y) |}.

(** Lax and oplax together are exactly strong. *)
Definition strong_of_lax_oplax (f : MonoidalMonotone)
  (u : RB (f (weak_unit WP)) (weak_unit WQ))
  (t : ∀ x y, RB (f (weak_tensor WP x y)) (weak_tensor WQ (f x) (f y))) :
  StrongMonoidalMonotone :=
  {| smm_map := f; smm_monotone := mm_monotone f;
     smm_unit := conj (mm_unit f) u;
     smm_tensor := fun x y => conj (mm_tensor f x y) (t x y) |}.

Definition monotone_functor (f : A → B)
  (m : ∀ x y, RA x y → RB (f x) (f y)) : Proset P ⟶ Proset Q.
Proof.
  refine (@Build_Functor (Proset P) (Proset Q) f m _ _ _).
  - intros x y g h e; apply (proset_thin Q).
  - intros; apply (proset_thin Q).
  - intros; apply (proset_thin Q).
Defined.

Local Abbreviation MP := (weak_preorder_monoidal WP).
Local Abbreviation MQ := (weak_preorder_monoidal WQ).

(** A lax monoidal functor between the two prosets, as a pair. *)
Definition LaxBetween : Type :=
  { F : Proset P ⟶ Proset Q & @LaxMonoidalFunctor _ _ MP MQ F }.

Definition OplaxBetween : Type :=
  { F : Proset P ⟶ Proset Q & @OplaxMonoidalFunctor _ _ MP MQ F }.

Definition lax_of_monotone (f : MonoidalMonotone) : LaxBetween :=
  let F := monotone_functor f (mm_monotone f) in
  existT _ F
    (@lax_of_comparisons _ _ MP MQ F (proset_thin Q)
       (@Build_LaxComparisons _ _ MP MQ F (mm_unit f) (mm_tensor f))).

Definition monotone_of_lax (L : LaxBetween) : MonoidalMonotone :=
  {| mm_map := fobj[projT1 L];
     mm_monotone := fun x y h => fmap[projT1 L] h;
     mm_unit := @lax_pure _ _ MP MQ _ (projT2 L);
     mm_tensor := fun x y => @lax_ap _ _ MP MQ _ (projT2 L) x y |}.

Definition monoidal_monotone_iff_lax : MonoidalMonotone ↔ LaxBetween :=
  (lax_of_monotone, monotone_of_lax).

Lemma monotone_of_lax_of_monotone (f : MonoidalMonotone) (x : A) :
  monotone_of_lax (lax_of_monotone f) x = f x.
Proof. reflexivity. Qed.

Lemma lax_of_monotone_of_lax (L : LaxBetween) (x : A) :
  projT1 (lax_of_monotone (monotone_of_lax L)) x = projT1 L x.
Proof. reflexivity. Qed.

Definition oplax_of_monotone (f : OplaxMonoidalMonotone) : OplaxBetween :=
  let F := monotone_functor f (omm_monotone f) in
  existT _ F
    (@lax_of_comparisons _ _ (@Monoidal_op _ MP) (@Monoidal_op _ MQ)
       (F^op) (Thin_Opposite (proset_thin Q))
       (@Build_LaxComparisons _ _ (@Monoidal_op _ MP) (@Monoidal_op _ MQ)
          (F^op) (omm_unit f) (omm_tensor f))).

Definition monotone_of_oplax (L : OplaxBetween) : OplaxMonoidalMonotone :=
  {| omm_map := fobj[projT1 L];
     omm_monotone := fun x y h => fmap[projT1 L] h;
     omm_unit := @oplax_pure _ _ MP MQ _ (projT2 L);
     omm_tensor := fun x y => @oplax_ap _ _ MP MQ _ (projT2 L) x y |}.

Definition oplax_monotone_iff_oplax : OplaxMonoidalMonotone ↔ OplaxBetween :=
  (oplax_of_monotone, monotone_of_oplax).
End MonoidalMonotone.

(** Witnesses on (ℕ, ≤, 0, +). *)
Definition nat_add_weak : WeakSymmetricMonoidalPreorder Nat.le_preorder :=
  strict_to_weak nat_addition.

Definition double_strict : StrictMonoidalMonotone nat_add_weak nat_add_weak.
Proof.
  refine {| stm_map := fun n => (n + n)%nat |}; cbn; intros; lia.
Defined.

Definition square_lax : MonoidalMonotone nat_add_weak nat_add_weak.
Proof.
  refine {| mm_map := fun n => (n * n)%nat |}; cbn; intros; nia.
Defined.

Lemma square_not_strong (f : StrongMonoidalMonotone nat_add_weak nat_add_weak) :
  (∀ n, f n = (n * n)%nat) → False.
Proof.
  intro e. pose proof (proj2 (smm_tensor _ _ f 1 1))%nat as h.
  cbn in h. rewrite !e in h. cbn in h. lia.
Qed.

Definition cap_oplax : OplaxMonoidalMonotone nat_add_weak nat_add_weak.
Proof.
  refine {| omm_map := fun n => Nat.min n 1 |}; cbn; intros; lia.
Defined.

Lemma cap_not_lax (f : MonoidalMonotone nat_add_weak nat_add_weak) :
  (∀ n, f n = Nat.min n 1) → False.
Proof.
  intro e. pose proof (mm_tensor _ _ f 1 1)%nat as h.
  cbn in h. rewrite !e in h. cbn in h. lia.
Qed.

Lemma double_not_identity_on_objects : double_strict 1%nat = 2%nat.
Proof. reflexivity. Qed.
