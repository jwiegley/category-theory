Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Functor.Bifunctor.
Require Import Category.Construction.Product.
Require Import Category.Structure.Cocartesian.
Require Import Category.Structure.Initial.
Require Import Category.Structure.Terminal.
Require Import Category.Structure.Pushout.
Require Import Category.Structure.Monoidal.
Require Import Category.Structure.Monoidal.Braided.
Require Import Category.Structure.Monoidal.Symmetric.
Require Import Category.Theory.Algebra.Monoid.
Require Import Category.Theory.Algebra.Comonoid.
Require Import Category.Theory.Algebra.Frobenius.
Require Import Category.Theory.Algebra.CommutativeFrobenius.
Require Import Category.Theory.Algebra.SpecialCommutativeFrobenius.
Require Import Category.Structure.Monoidal.Hypergraph.
Require Import Category.Functor.Structure.Monoidal.
Require Import Category.Functor.Structure.Monoidal.Braided.
Require Import Category.Construction.Cospan.Category.
Require Import Category.Construction.Cospan.Bridging.
Require Import Category.Construction.Cospan.Hypergraph.
Require Import Category.Construction.Cospan.Symmetric.
Require Import Category.Construction.Cospan.HypergraphInstance.
Require Import Category.Construction.DecoratedCospan.
Require Import Category.Construction.DecoratedCospan.Category.
Require Import Category.Construction.DecoratedCospan.Symmetric.
Require Import Category.Construction.DecoratedCospan.Monoidal.
Require Import Category.Construction.DecoratedCospan.Braided.

Generalizable All Variables.

(** * Hypergraph structure on [DecoratedCospanCat]

    Reference: Brendan Fong, "Decorated Cospans", arXiv:1502.00872,
    Theorem 3.5 (the decorated-cospan category is symmetric monoidal and
    a hypergraph category); Fong–Spivak, "Hypergraph categories",
    JPAA 223 (2019) = arXiv:1806.08304, Definition 4.1.1 (hypergraph
    category) and Definition 4.1.3 (hypergraph functor).

    Seven Sketches, §6.4.2, Theorem 6.77. Use the coproduct tensor on C
    and a symmetric lax monoidal F, i.e. a braided lax functor between
    symmetric bases (Definition 6.68). Symmetry pays for interchange
    and braid naturality. No further decoration laws are assumed here:
    the four Frobenius generators come from [Cospan_Hypergraph] with
    empty decorations. Tensor and composition preserve emptiness, so
    the plain cospan equations lift, including the eight supply laws. *)

Section DecoratedCospanHypergraph.
Context {C : Category} (HP : HasPushouts C).
Context `{H_Coc : @Cocartesian C} `{H_Ini : @Initial C}.
Context {D : Category} `{SD : @SymmetricMonoidal D} {F : C ⟶ D}.
Context (S : @SymmetricLaxMonoidalFunctor C D Coproduct_SymmetricMonoidal SD F).
Local Abbreviation LM := (@braided_is_lax _ _ _ _ _ S).
Local Abbreviation DC := (DecoratedCospanCat HP LM (empty_decoration LM) decoration_merge).
Local Abbreviation DCMon := (DecoratedCospan_Monoidal HP LM (empty_decoration LM) decoration_merge).
Local Abbreviation DCSMC := (DecoratedCospan_SymmetricMonoidal HP LM (empty_decoration LM) decoration_merge).
Local Abbreviation plain X := (@scfa _ _ (Cospan_Hypergraph HP) X).

Local Ltac lift_empty_law law :=
  lazymatch goal with
  | |- @equiv _ _ ?f ?g =>
    refine (empty_decoration_equiv LM f g law _ _); prove_empty_decoration
  end.

(* Keep the generators transparent but seal each law with [abstract]:
   later fields project through the preceding algebra records. *)
Definition dec_cospan_scfa (X : DC) : @SpecialCommutativeFrobenius DC DCSMC X.
Proof.
  unshelve refine (@Build_SpecialCommutativeFrobenius DC DCSMC X
    (@Build_CommutativeFrobenius DC DCSMC X
      (@Build_Frobenius DC DCSMC X
        (@Build_Monoid DC DCSMC X
          (decorate_empty LM (scfa_mu (plain X)))
          (decorate_empty LM (scfa_eta (plain X))) _ _ _)
        (@Build_Comonoid DC DCSMC X
          (decorate_empty LM (scfa_delta (plain X)))
          (decorate_empty LM (scfa_epsilon (plain X))) _ _ _) _ _) _ _) _).
  - abstract (lift_empty_law (@mu_assoc _ _ _ (plain X))).
  - abstract (lift_empty_law (@mu_unit_left _ _ _ (plain X))).
  - abstract (lift_empty_law (@mu_unit_right _ _ _ (plain X))).
  - abstract (lift_empty_law (@delta_coassoc _ _ _ (plain X))).
  - abstract (lift_empty_law (@delta_counit_left _ _ _ (plain X))).
  - abstract (lift_empty_law (@delta_counit_right _ _ _ (plain X))).
  - abstract (lift_empty_law (@frob_law_left _ _ _ (plain X))).
  - abstract (lift_empty_law (@frob_law_right _ _ _ (plain X))).
  - abstract (lift_empty_law (@mu_commutative _ _ _ (plain X))).
  - abstract (lift_empty_law (@delta_cocommutative _ _ _ (plain X))).
  - abstract (lift_empty_law (@mu_delta_id _ _ _ (plain X))).
Defined.

Class DecCospan_Hypergraph_Coherent : Type := {
  (** Tensor coherence: the SCFA on [X ⨂ Y] agrees with the canonical
      assembled one. *)
  dec_scfa_tensor_mu : forall (X Y : DC),
    @scfa_mu DC DCSMC _ (dec_cospan_scfa (X ⨂ Y)%object)
      ≈ @canonical_tensor_mu DC DCSMC X Y
          (dec_cospan_scfa X) (dec_cospan_scfa Y);

  dec_scfa_tensor_eta : forall (X Y : DC),
    @scfa_eta DC DCSMC _ (dec_cospan_scfa (X ⨂ Y)%object)
      ≈ @canonical_tensor_eta DC DCSMC X Y
          (dec_cospan_scfa X) (dec_cospan_scfa Y);

  dec_scfa_tensor_delta : forall (X Y : DC),
    @scfa_delta DC DCSMC _ (dec_cospan_scfa (X ⨂ Y)%object)
      ≈ @canonical_tensor_delta DC DCSMC X Y
          (dec_cospan_scfa X) (dec_cospan_scfa Y);

  dec_scfa_tensor_epsilon : forall (X Y : DC),
    @scfa_epsilon DC DCSMC _ (dec_cospan_scfa (X ⨂ Y)%object)
      ≈ @canonical_tensor_epsilon DC DCSMC X Y
          (dec_cospan_scfa X) (dec_cospan_scfa Y);

  (** Unit coherence: the SCFA on [I_DC] is the trivial one. *)
  dec_scfa_unit_mu :
    @scfa_mu DC DCSMC _ (dec_cospan_scfa (@I DC DCMon))
      ≈ to (@unit_left DC DCMon (@I DC DCMon));

  dec_scfa_unit_eta :
    @scfa_eta DC DCSMC _ (dec_cospan_scfa (@I DC DCMon))
      ≈ id[(@I DC DCMon)];

  dec_scfa_unit_delta :
    @scfa_delta DC DCSMC _ (dec_cospan_scfa (@I DC DCMon))
      ≈ from (@unit_left DC DCMon (@I DC DCMon));

  dec_scfa_unit_epsilon :
    @scfa_epsilon DC DCSMC _ (dec_cospan_scfa (@I DC DCMon))
      ≈ id[(@I DC DCMon)]
}.

#[export] Instance DecCospan_Hypergraph_Coherent_from_lax :
  DecCospan_Hypergraph_Coherent.
Proof.
  constructor.
  - intros X Y. lift_empty_law (@scfa_tensor_mu _ _ (Cospan_Hypergraph HP) X Y).
  - intros X Y. lift_empty_law (@scfa_tensor_eta _ _ (Cospan_Hypergraph HP) X Y).
  - intros X Y. lift_empty_law (@scfa_tensor_delta _ _ (Cospan_Hypergraph HP) X Y).
  - intros X Y. lift_empty_law (@scfa_tensor_epsilon _ _ (Cospan_Hypergraph HP) X Y).
  - lift_empty_law (@scfa_unit_mu _ _ (Cospan_Hypergraph HP)).
  - lift_empty_law (@scfa_unit_eta _ _ (Cospan_Hypergraph HP)).
  - lift_empty_law (@scfa_unit_delta _ _ (Cospan_Hypergraph HP)).
  - lift_empty_law (@scfa_unit_epsilon _ _ (Cospan_Hypergraph HP)).
Qed.

Definition DecoratedCospan_Hypergraph : @Hypergraph DC DCSMC := {|
  scfa                := dec_cospan_scfa ;
  scfa_tensor_mu      := dec_scfa_tensor_mu ;
  scfa_tensor_eta     := dec_scfa_tensor_eta ;
  scfa_tensor_delta   := dec_scfa_tensor_delta ;
  scfa_tensor_epsilon := dec_scfa_tensor_epsilon ;
  scfa_unit_mu        := dec_scfa_unit_mu ;
  scfa_unit_eta       := dec_scfa_unit_eta ;
  scfa_unit_delta     := dec_scfa_unit_delta ;
  scfa_unit_epsilon   := dec_scfa_unit_epsilon
|}.

End DecoratedCospanHypergraph.

(** ** Seven Sketches, Theorem 6.77 (printed p. 207)

    Take all three colimit choices from the same finite-colimit datum.
    In [Sets] a global element is a setoid map out of the singleton.
    Equivalence classes are represented by the hom-setoids, not a choice
    of representatives. *)

Require Import Category.Structure.Limit.Finite.
Require Import Category.Structure.Monoidal.Internal.Product.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Cartesian.

Section SevenSketches.
Context {C : Category} (FC : @FinitelyCocomplete C).
Local Abbreviation HC := (FinitelyComplete_Cartesian (FinitelyCocomplete_FinitelyComplete_op FC)).
Local Abbreviation HI := (FinitelyCocomplete_Initial FC).
Local Abbreviation HP := (FinitelyCocomplete_HasPushouts FC).
Local Abbreviation SM := (@CC_SymmetricMonoidal Sets Sets_Cartesian Sets_Terminal).
Context {F : C ⟶ Sets}.
Context (S : @SymmetricLaxMonoidalFunctor C Sets (@Coproduct_SymmetricMonoidal C HC HI) SM F).
Local Abbreviation LM := (@braided_is_lax _ _ _ _ _ S).

Definition DecoratedCospan_Hypergraph_Sets :
  @Hypergraph (DecoratedCospanCat HP LM (empty_decoration LM) (@decoration_merge C HC))
    (DecoratedCospan_SymmetricMonoidal HP LM (empty_decoration LM) (@decoration_merge C HC)) :=
  @DecoratedCospan_Hypergraph C HP HC HI Sets SM F S.

End SevenSketches.
