Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Propositional.
Require Import Category.Instance.CMon.
Require Import Category.Instance.Ab.
Require Import Category.Instance.Ab.Free.
Require Import Category.Instance.Ab.Monoidal.
Require Import Category.Structure.Preadditive.
Require Import Category.Structure.AbCategory.
Require Import Category.Construction.Enriched.
Require Import Category.Construction.Enriched.Ab.
Require Import Category.Construction.FreeAb.

Section Words.
Context {C : Category}.
Local Abbreviation J := (FreeAb_inclusion C).

(** Both factors are formal combinations, not merely single generators. *)
Example p540_signed_composition {x y z : C} (h k : y ~> z) (f g : x ~> y) :
  fa_eq (@compose (FreeAbCategory C) x y z
      (fa_plus (fmap[J] h) (fa_neg (fmap[J] k)))
      (fa_plus (fmap[J] f) (fmap[J] g)))
    (fa_plus (fa_plus (fmap[J] (h ∘ f)) (fmap[J] (h ∘ g)))
      (fa_neg (fa_plus (fmap[J] (k ∘ f)) (fmap[J] (k ∘ g))))).
Proof. apply fa_refl. Qed.

Example p540_related_cancel {x y : C} (f g : x ~> y) (H : f ≈ g) :
  fa_eq (fa_plus (fmap[J] f) (fa_neg (fmap[J] g))) fa_zero.
Proof.
  refine (fae_trans (fae_plus (@fae_gen (free_ab_arrows C x y) f g H)
                               (fa_refl _)) _).
  exact (fae_trans (fae_comm _ _) (fae_neg_l _)).
Qed.

(** Even the generating arrow [0] need not be sent to the formal zero:
    in a nonempty Ab-category, the ordinary inclusion is not additive. *)
Example p540_inclusion_not_additive (AC : AbEnriched C) (x : C) :
  @AdditiveFunctor C (FreeAbCategory C) AC (FreeAb_AbEnriched C) J → False.
Proof.
  intro AJ.
  apply (@free_ab_gen_not_zero (free_ab_arrows C x x) ab_int _
    ab_int_one_not_zero (@pzero C (@abenriched_preadditive C AC) x x)).
  exact (@fmap_pzero C (FreeAbCategory C) AC (FreeAb_AbEnriched C) J AJ x x).
Qed.
End Words.

(** Restriction detects equivalence between *any two* additive functors,
    including ones with different maps on objects. *)
Example p540_restriction_detects {C D : Category} (AD : AbEnriched D)
  (LP : LocallyPropositional D) (B B' : FreeAb_bundle C ~{AbCat}~> (D; AD))
  (p : (`1 B) ◯ FreeAb_inclusion C ≈ (`1 B') ◯ FreeAb_inclusion C) : B ≈ B'.
Proof.
  pose (U := FreeAb_universal AD LP ((`1 B) ◯ FreeAb_inclusion C)).
  transitivity (unique_obj U).
  - symmetry; apply (uniqueness U B); reflexivity.
  - exact (uniqueness U B' p).
Qed.

(** Evaluate a formal difference of group homomorphisms at an element. *)
Example p540_pointwise_difference {A B : Ab} (f g : A ~{Ab}~> B)
  (a : carrier (cmon_setoid A)) :
  cmon_map (fmap[FreeAb_extend Ab_AbEnriched Ab_LocallyPropositional Id[Ab]]
    (fa_plus (fmap[FreeAb_inclusion Ab] f) (fa_neg (fmap[FreeAb_inclusion Ab] g)))) a
    ≈ cmon_plus B (cmon_map f a) (ab_neg B (cmon_map g a)).
Proof. reflexivity. Qed.

(** Extract the comparison square from the universal arrow into a tensor-
    enriched target. Its hom groups already supply the proposition mirrors. *)
Example p540_tensor_generator_square {C : Category} (E : @Enriched Ab Ab_Monoidal)
  (F : C ⟶ Category_of_Enriched_Ab E) {x y : C} (f : x ~> y) :
  let U := FreeAb_universal_enriched E F in
  let i := `1 (unique_property U) in
  to (i y) ∘ fmap[F] f
    ≈ fmap[`1 (unique_obj U)] (fmap[FreeAb_inclusion C] f) ∘ to (i x).
Proof. exact (fun_equiv_to_fmap (unique_property (FreeAb_universal_enriched E F)) x y f). Qed.

(** Both size gaps are strict: the source's arrows live below their
    equivalences, and the target's objects live above the source's. *)
Section SplitSizes.
Universes co h p dob.
Constraint h < p.
Constraint co < dob.
Context {C : Category@{co h p}} {D : Category@{dob p p}}
  (AD : AbEnriched D) (LP : LocallyPropositional D) (F : C ⟶ D).

Example p540_split_generator_square {x y : C} (f : x ~> y) :
  let U := FreeAb_universal_on_generators AD LP F in
  let i := `1 (snd (unique_property U)) in
  fmap[F] f ≈ from (i y) ∘[D] fmap[unique_obj U] (fmap[FreeAb_inclusion C] f) ∘[D] to (i x).
Proof.
  exact ((`2 (snd (unique_property (FreeAb_universal_on_generators AD LP F)))) x y f).
Qed.

Example p540_split_competitors (B B' : FreeAbCategory C ⟶ D)
  (AB : @AdditiveFunctor _ D (FreeAb_AbEnriched C) AD B)
  (AB' : @AdditiveFunctor _ D (FreeAb_AbEnriched C) AD B')
  (q : FreeAb_generator_agreement F B) (q' : FreeAb_generator_agreement F B') : B ≈ B'.
Proof using AD C D F LP.
  pose (U := FreeAb_universal_on_generators AD LP F).
  transitivity (unique_obj U).
  - symmetry; exact (uniqueness U B (AB, q)).
  - exact (uniqueness U B' (AB', q')).
Qed.
End SplitSizes.
