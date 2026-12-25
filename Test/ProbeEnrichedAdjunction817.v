Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Structure.Monoidal.
Require Import Category.Structure.Monoidal.Preorder.
Require Import Category.Structure.Quantale.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Fun.
Require Import Category.Adjunction.Hom.
Require Import Category.Instance.Two.
Require Import Category.Instance.Two.Monoidal.
Require Import Category.Instance.Proset.
Require Import Category.Instance.Proset.Galois.
Require Import Category.Construction.Enriched.
Require Import Category.Construction.Enriched.Compose.
Require Import Category.Construction.Enriched.Two.
Require Import Stdlib.Classes.RelationClasses.
Require Import Category.Construction.Enriched.Adjunction.

(** #817: check the order of the two transposes before specializing K. *)
Section Composition.
  Context {K : Category} `{M : @Monoidal K} {C D E : Enriched K}.
  Context {F : EnrichedFunctor K C D} {G : EnrichedFunctor K D C}.
  Context {L : EnrichedFunctor K D E} {R : EnrichedFunctor K E D}.

  Example composite_transpose (A : EnrichedAdjunction F G)
      (B : EnrichedAdjunction L R) (x : C) (z : E) :
    to (@eadj _ _ _ _ _ _ (enriched_adjunction_compose A B) x z) ≈
    to (@eadj _ _ _ _ _ _ A x (@efobj _ _ _ _ R z)) ∘
    to (@eadj _ _ _ _ _ _ B (@efobj _ _ _ _ F x) z).
  Proof. reflexivity. Qed.
End Composition.

(** The Sets bridges must retain the chosen transposes. *)
Example underlying_round_trip {C D : @Enriched Sets Sets_Product_Monoidal}
    (F : EnrichedFunctor Sets C D) (G : EnrichedFunctor Sets D C)
    (A : EnrichedAdjunction F G) (x : C) (y : D) :
  let bridge := enriched_adjunction_Sets_underlying_Hom F G in
  @eadj _ _ _ _ F G (snd bridge (fst bridge A)) x y ≈ @eadj _ _ _ _ F G A x y.
Proof. split; intro; reflexivity. Qed.

Section Sets.
  Context {C D : Category} (F : C ⟶ D) (G : D ⟶ C).
  Local Abbreviation EF := (snd (Functor_is_Enriched_over_Set C D) F).
  Local Abbreviation EG := (snd (Functor_is_Enriched_over_Set D C) G).
  Local Abbreviation bridge := (enriched_adjunction_Sets_is_Adjunction_Hom F G).

  Example sets_forward_transpose (A : EnrichedAdjunction EF EG)
      (x : C) (y : D) (f : F x ~> y) :
    to (@hom_adj _ _ F G (fst bridge A)) (x,y) f ≈
    to (@eadj _ _ _ _ EF EG A x y) f.
  Proof. reflexivity. Qed.

  Example sets_reverse_transpose (A : Adjunction_Hom F G)
      (x : C) (y : D) (g : x ~> G y) :
    from (@eadj _ _ _ _ EF EG (snd bridge A) x y) g ≈
    from (@hom_adj _ _ F G A) (x,y) g.
  Proof. reflexivity. Qed.
End Sets.

(** #799's quantale predicate is sufficient without a new hypothesis. *)
Section Quantale.
  Context {V : Type} {R : V → V → Prop} {P : PreOrder R} (Q : Quantale P).
  Local Abbreviation M := (smp_monoidal (@q_monoidal _ _ P Q)).
  Context {C D : @Enriched (Proset P) M}.
  Context (F : @EnrichedFunctor (Proset P) M C D) (G : @EnrichedFunctor (Proset P) M D C).

  Example quantale_hom_equality (S : QuantaleSkeletal Q)
      (A : EnrichedAdjunction F G) (x : C) (y : D) :
    @ehom _ _ C x (@efobj _ _ _ _ G y) = @ehom _ _ D (@efobj _ _ _ _ F x) y :=
    enriched_adjunction_skeletal_eq F G S A x y.
End Quantale.

(** A non-identity Galois connection: constant bottom is left adjoint to
    constant top on false < true, but the reverse adjunction is impossible. *)
Definition two_chain : TwoPreorder.
Proof.
  unshelve refine {| tpre_carrier := bool;
                     tpre_le := fun x y => x = true → y = true |}.
  - intros x h; exact h.
  - intros x y z f g h; exact (f (g h)).
  - intros [] [].
    + left; intro; reflexivity.
    + right; intro h. discriminate (h eq_refl).
    + left; discriminate.
    + left; discriminate.
Defined.

Local Abbreviation chain := (Enriched_of_TwoPreorder two_chain).

Definition constant_chain (b : bool) : EnrichedFunctor _2 chain chain :=
  snd (EnrichedFunctor_Two_monotone two_chain two_chain)
    (@Build_MonotoneMap two_chain two_chain (fun _ => b)
      (fun _ _ _ => tpre_refl two_chain b)).

Definition chain_galois : GaloisConnection (enriched_two_le chain) (enriched_two_le chain).
Proof.
  unshelve refine {| gal_l := fun _ => false; gal_r := fun _ => true |};
    intros [] []; reflexivity.
Defined.

Definition bottom_top_adjunction :
    EnrichedAdjunction (constant_chain false) (constant_chain true) :=
  snd (enriched_adjunction_Bool_is_galois (constant_chain false) (constant_chain true))
    (existT _ chain_galois (fun _ => eq_refl, fun _ => eq_refl)).

Example galois_maps_retained (x : bool) :
  let H := projT1 (fst (enriched_adjunction_Bool_is_galois _ _) bottom_top_adjunction) in
  (gal_l H x = false) ∧ (gal_r H x = true).
Proof. split; reflexivity. Qed.

Example no_top_bottom_adjunction :
  EnrichedAdjunction (constant_chain true) (constant_chain false) → False.
Proof.
  intro A.
  pose (H := fst (enriched_adjunction_thin (constant_chain true)
                    (constant_chain false) (@two_thin)) A false false).
  exact (TwoHom_Y_X_absurd (fst H)).
Qed.

Lemma chain_skeletal : EnrichedPreorderSkeletal chain.
Proof.
  intros [] [] f g; try reflexivity.
  - destruct (TwoHom_Y_X_absurd f).
  - destruct (TwoHom_Y_X_absurd g).
Qed.

Definition twice_bottom_top :=
  enriched_adjunction_compose bottom_top_adjunction bottom_top_adjunction.

Example unique_bottom (F : EnrichedFunctor _2 chain chain)
    (A : EnrichedAdjunction F (EnrichedCompose (constant_chain true) (constant_chain true)))
    (x : bool) : @efobj _ _ _ _ F x = false :=
  projT1 (enriched_left_adjoint_unique (K := _2) (@two_thin) chain_skeletal
            A twice_bottom_top) x.

Example unique_top (G : EnrichedFunctor _2 chain chain)
    (A : EnrichedAdjunction (EnrichedCompose (constant_chain false) (constant_chain false)) G)
    (x : bool) : @efobj _ _ _ _ G x = true :=
  projT1 (enriched_right_adjoint_unique (K := _2) (@two_thin) chain_skeletal
            A twice_bottom_top) x.
