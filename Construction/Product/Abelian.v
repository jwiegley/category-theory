Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Morphisms.
Require Import Category.Construction.Product.
Require Import Category.Construction.Product.Limit.
Require Import Category.Structure.Cartesian.Product.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Preadditive.
Require Import Category.Structure.Biproduct.Cartesian.
Require Import Category.Structure.Semiadditive.
Require Import Category.Structure.Additive.
Require Import Category.Structure.Equalizer.Fork.
Require Import Category.Structure.Coequalizer.
Require Import Category.Structure.Kernel.
Require Import Category.Structure.Abelian.

(** Mac Lane, VIII.3, Exercise 2. In a product of categories, hom-setoid
    equivalence is a pair of equivalences, so the additive laws and the
    uniqueness parts of both universal properties hold coordinatewise. *)
Section ProductStructures.
Context {C D : Category}.

Definition Product_Preadditive {PC : Preadditive C} {PD : Preadditive D} :
  Preadditive (C ∏ D).
Proof.
  refine (@Build_Preadditive (C ∏ D)
    (fun x y f g => (padd (fst f) (fst g), padd (snd f) (snd g)))
    (fun x y => (@pzero C PC (fst x) (fst y), @pzero D PD (snd x) (snd y)))
    _ _ _ _ _ _ _ _).
  - intros x y f g [H1 H2] u v [H3 H4]. split; apply padd_respects; assumption.
  - intros. split; apply padd_assoc.
  - intros. split; apply padd_comm.
  - intros. split; apply padd_zero_left.
  - intros. split; apply compose_padd_left.
  - intros. split; apply compose_padd_right.
  - intros. split; apply compose_pzero_left.
  - intros. split; apply compose_pzero_right.
Defined.

Definition Product_zero {ZC : ZeroObject C} {ZD : ZeroObject D} : ZeroObject (C ∏ D).
Proof.
  refine (@Build_ZeroObject (C ∏ D)
    (@Product_Terminal C D (@zero_terminal C ZC) (@zero_terminal D ZD))
    (Product_Initial (@zero_initial C ZC) (@zero_initial D ZD)) _).
  refine (@Build_Isomorphism (C ∏ D)
    (@Initial.initial_obj C (@zero_initial C ZC), @Initial.initial_obj D (@zero_initial D ZD))
    (@Terminal.terminal_obj C (@zero_terminal C ZC), @Terminal.terminal_obj D (@zero_terminal D ZD))
    (to (@zero_coincide C ZC), to (@zero_coincide D ZD))
    (from (@zero_coincide C ZC), from (@zero_coincide D ZD)) _ _).
  - split; apply iso_to_from.
  - split; apply iso_from_to.
Defined.

Definition Product_Additive {AC : Additive C} {AD : Additive D} : Additive (C ∏ D).
Proof.
  refine (@Build_Additive (C ∏ D) Product_zero Product_Preadditive
    (@cartesian_has_biproducts (C ∏ D) Product_zero Product_Preadditive
      (@Product_Cartesian C D (@biproduct_Cartesian C _ _) (@biproduct_Cartesian D _ _)))
    (fun x y f => (pneg (fst f), pneg (snd f))) _ _).
  - intros x y f g [H1 H2]. split; apply pneg_respects; assumption.
  - intros. split; apply padd_pneg.
Defined.

Section Kernels.
Context {ZC : ZeroObject C} {ZD : ZeroObject D}.

Definition Product_is_kernel {x y k : C ∏ D} (f : x ~{C ∏ D}~> y) (i : k ~{C ∏ D}~> x)
  (K : IsKernel (fst f) (fst i)) (L : IsKernel (snd f) (snd i)) :
  @IsKernel (C ∏ D) Product_zero x y k f i.
Proof.
  constructor.
  - exact (fork_eq K, fork_eq L).
  - intros z h [H1 H2]. pose (U := eq_desc K (fst h) H1). pose (V := eq_desc L (snd h) H2).
    refine {| unique_obj := (unique_obj U, unique_obj V) |}.
    + exact (unique_property U, unique_property V).
    + intros u [Hu Hv]. exact (uniqueness U (fst u) Hu, uniqueness V (snd u) Hv).
Defined.

Definition Product_is_cokernel {x y q : C ∏ D} (f : x ~{C ∏ D}~> y) (e : y ~{C ∏ D}~> q)
  (K : IsCokernel (fst f) (fst e)) (L : IsCokernel (snd f) (snd e)) :
  @IsCokernel (C ∏ D) Product_zero x y q f e.
Proof.
  constructor.
  - exact (cofork K, cofork L).
  - intros z h [H1 H2]. pose (U := coeq_desc K (fst h) H1). pose (V := coeq_desc L (snd h) H2).
    refine {| unique_obj := (unique_obj U, unique_obj V) |}.
    + exact (unique_property U, unique_property V).
    + intros u [Hu Hv]. exact (uniqueness U (fst u) Hu, uniqueness V (snd u) Hv).
Defined.

Definition Product_HasKernels {KC : @HasKernels C ZC} {KD : @HasKernels D ZD} :
  @HasKernels (C ∏ D) Product_zero.
Proof.
  constructor. intros x y f. pose (U := kernel (fst f)). pose (V := kernel (snd f)).
  exists (`1 U, `1 V), (`1 (`2 U), `1 (`2 V)).
  exact (@Product_is_kernel x y (`1 U, `1 V) f (`1 (`2 U), `1 (`2 V)) (`2 (`2 U)) (`2 (`2 V))).
Defined.

Definition Product_HasCokernels {KC : @HasCokernels C ZC} {KD : @HasCokernels D ZD} :
  @HasCokernels (C ∏ D) Product_zero.
Proof.
  constructor. intros x y f. pose (U := cokernel (fst f)). pose (V := cokernel (snd f)).
  exists (`1 U, `1 V), (`1 (`2 U), `1 (`2 V)).
  exact (@Product_is_cokernel x y (`1 U, `1 V) f (`1 (`2 U), `1 (`2 V)) (`2 (`2 U)) (`2 (`2 V))).
Defined.
End Kernels.

(** Test cancellation in one factor by fixing the identity in the other.
    This step does not require abelian structure or any zero arrows. *)
Lemma product_monic_components {x y : C ∏ D} (f : x ~{C ∏ D}~> y) (M : Monic f) :
  (Monic (fst f) * Monic (snd f))%type.
Proof.
  split; constructor; intros z a b H.
  - exact (fst (@monic (C ∏ D) x y f M (z, snd x)
      (a, @id D (snd x)) (b, @id D (snd x)) (H, reflexivity _))).
  - exact (snd (@monic (C ∏ D) x y f M (fst x, z)
      (@id C (fst x), a) (@id C (fst x), b) (reflexivity _, H))).
Qed.

Lemma product_epic_components {x y : C ∏ D} (f : x ~{C ∏ D}~> y) (E : Epic f) :
  (Epic (fst f) * Epic (snd f))%type.
Proof.
  split; constructor; intros z a b H.
  - exact (fst (@epic (C ∏ D) x y f E (z, snd y)
      (a, @id D (snd y)) (b, @id D (snd y)) (H, reflexivity _))).
  - exact (snd (@epic (C ∏ D) x y f E (fst y, z)
      (@id C (fst y), a) (@id C (fst y), b) (reflexivity _, H))).
Qed.

#[export] Instance Product_Abelian {AC : Abelian C} {AD : Abelian D} : Abelian (C ∏ D).
Proof.
  refine (@Build_Abelian (C ∏ D) Product_Additive Product_HasKernels Product_HasCokernels _ _).
  - intros x y f M. pose (H := product_monic_components f M).
    apply Product_is_kernel.
    + exact (abelian_monic_is_kernel (fst f) (fst H)).
    + exact (abelian_monic_is_kernel (snd f) (snd H)).
  - intros x y f E. pose (H := product_epic_components f E).
    apply Product_is_cokernel.
    + exact (abelian_epic_is_cokernel (fst f) (fst H)).
    + exact (abelian_epic_is_cokernel (snd f) (snd H)).
Defined.
End ProductStructures.
