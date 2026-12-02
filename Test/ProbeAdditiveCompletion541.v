From Stdlib Require Import Vectors.Fin ZArith.
Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Algebra.Rig.
Require Import Category.Structure.Preadditive.
Require Import Category.Structure.Biproduct.
Require Import Category.Structure.Additive.
Require Import Category.Structure.AbCategory.
Require Import Category.Instance.Cat.
Require Import Category.Instance.Matr.
Require Import Category.Instance.Rng.
Require Import Category.Instance.Ab.ModFunctor.
Require Import Category.Construction.Additive.Completion.

Section MatrixTests.
Context {C : Category} (AC : AbEnriched C).
Local Abbreviation P := (@abenriched_preadditive C AC).
Local Abbreviation E := (@Add C P).
Local Abbreviation J := (@Add_inclusion C P).

Example p541_empty_contraction (X Y : E)
  (f : X ~{E}~> add_empty C) (g : add_empty C ~{E}~> Y) :
  g ∘[E] f ≈ @pzero E (@Add_Preadditive C P) X Y.
Proof. intros k i; reflexivity. Qed.

(** The two intermediate objects need not agree. *)
Example p541_two_term (X Z : E) (labels : Fin.t 2 → C)
  (f : X ~{E}~> {| tuple_length := 2; tuple_at := labels |})
  (g : {| tuple_length := 2; tuple_at := labels |} ~{E}~> Z)
  (k : Fin.t (tuple_length Z)) (i : Fin.t (tuple_length X)) :
  (g ∘[E] f) k i ≈
    @padd C P _ _ (g k Fin.F1 ∘[C] f Fin.F1 i)
                  (g k (Fin.FS Fin.F1) ∘[C] f (Fin.FS Fin.F1) i).
Proof. apply (@padd_respects C P); [reflexivity|apply (@padd_zero_right C P)]. Qed.

Example p541_singleton_full {x y : C} (m : add_single x ~{E}~> add_single y) :
  fmap[J] (m Fin.F1 Fin.F1) ≈ m.
Proof. intros k i; rewrite (singleton_position k), (singleton_position i); reflexivity. Qed.

Example p541_block_copair (X Y T : E) (h : add_concat X Y ~{E}~> T) :
  h ≈ add_copair X Y T (h ∘[E] add_block_inl X Y) (h ∘[E] add_block_inr X Y).
Proof. apply add_copair_unique; reflexivity. Qed.

Example p541_block_pair (X Y T : E) (h : T ~{E}~> add_concat X Y) :
  let B := @biproduct E (@Add_zero C P) (@Add_biproducts C P) X Y in
  bi_pair B (bi_exl B ∘[E] h) (bi_exr B ∘[E] h) ≈ h.
Proof. intro B; apply (bi_pair_unique B); reflexivity. Qed.
End MatrixTests.

(** A larger target object universe is allowed; the common hom level
    belongs to the library's AdditiveFunctor. *)
Section LargerTarget.
Universes co dob h.
Constraint co < dob.
Context {C : Category@{co h h}} {D : Category@{dob h h}}
  (AC : AbEnriched C) (AD : Additive D) (F : C ⟶ D).
Local Abbreviation PC := (@abenriched_preadditive C AC).
Local Abbreviation E := (@Add C PC).
Local Abbreviation GD := (@Additive_AbEnriched D AD).
Context (AF : @AdditiveFunctor C D AC GD F).

Example p541_extension_entry {X Y : E} (m : X ~{E}~> Y)
  (j : Fin.t (tuple_length Y)) (i : Fin.t (tuple_length X)) :
  (add_image_proj AD F Y j ∘[D] fmap[Add_extend AC AD F AF] m) ∘[D] add_image_inj AD F X i
    ≈ fmap[F] (m j i).
Proof. exact (add_image_mor_entry AC AD F m i j). Qed.

Example p541_competitors (G G' : E ⟶ D)
  (AG : @AdditiveFunctor E D (@Add_AbEnriched C AC) GD G)
  (AG' : @AdditiveFunctor E D (@Add_AbEnriched C AC) GD G')
  (q : F ≈ G ◯ (@Add_inclusion C PC)) (q' : F ≈ G' ◯ (@Add_inclusion C PC)) : G ≈ G'.
Proof using AC AD AF C D F.
  pose (U := Add_universal AC AD F AF). transitivity (unique_obj U).
  - symmetry; exact (uniqueness U G (AG, q)).
  - exact (uniqueness U G' (AG', q')).
Qed.

Example p541_generator_square {x y : C} (f : x ~{C}~> y) :
  let p := Add_extend_restrict AC AD F AF in
  to (``p y) ∘[D] fmap[F] f
    ≈ fmap[Add_extend AC AD F AF] (fmap[@Add_inclusion C PC] f) ∘[D] to (``p x).
Proof. exact (fun_equiv_to_fmap (Add_extend_restrict AC AD F AF) x y f). Qed.
End LargerTarget.

Section RingTests.
Local Abbreviation K := (DeloopRig (ring_rig Int_Ring)).
Local Abbreviation E := (@Add K (@abenriched_preadditive K (DeloopRing_AbEnriched Int_Ring))).
Local Definition two_entries (a b : Z) (i : Fin.t 2) : Z :=
  match i with Fin.F1 => a | Fin.FS _ => b end.
Local Definition col : ring_tuple Int_Ring 1 ~{E}~> ring_tuple Int_Ring 2 :=
  fun i _ => two_entries (-3)%Z 4%Z i.
Local Definition row : ring_tuple Int_Ring 2 ~{E}~> ring_tuple Int_Ring 1 :=
  fun _ j => two_entries 2%Z 5%Z j.

(** The comparison goes to the matrix category of #221. Both multiplication
    and addition matter: the single output entry is 2*(-3) + 5*4. *)
Example p541_signed_product :
  @equiv _ (@homset K ttt ttt)
    (fmap[to (Add_K_Matr Int_CRng)] (row ∘[E] col) Fin.F1 Fin.F1) 14%Z.
Proof. reflexivity. Qed.

Example p541_matrix_roundtrip (n m : nat) (f : n ~{Matr Int_Rig}~> m) :
  fmap[to (Add_K_Matr Int_CRng)] (fmap[from (Add_K_Matr Int_CRng)] f) ≈ f.
Proof. intros i j; reflexivity. Qed.
End RingTests.
