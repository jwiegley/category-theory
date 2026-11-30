Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Construction.Opposite.
Require Import Category.Functor.Opposite.
Require Import Category.Natural.Transformation.Opposite.
Require Import Category.Structure.Cone.
Require Import Category.Structure.Limit.
Require Import Category.Structure.Limit.Preservation.
Require Import Category.Structure.Limit.Comparison.
Require Import Category.Structure.Complete.
Require Import Category.Instance.Fun.
Require Import Category.Instance.Fun.Eval.
Require Import Category.Instance.Fun.Limit.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Cocomplete.

(** * Pointwise colimits in functor categories

    Awodey, Category Theory, §8.6, Proposition 8.8 and Corollary 8.9.
    A colimit of each evaluated diagram suffices: no global choice of
    colimits in the codomain is needed for the pointwise construction.
    Dualizing the diagram lets us use the limit construction, including
    its action on arrows and the naturality of its universal mediator. *)

Section PointwiseColimits.
Context {J P X : Category} (D : J ⟶ [P, X]).

(* Reversing a natural transformation also reverses its source and target.
   Thus the pointwise opposite is indexed by J^op, not by J. *)
Definition pointwise_op_diagram : J^op ⟶ [P^op, X^op].
Proof using D.
  unshelve refine (@Build_Functor (J^op) [P^op, X^op]
    (fun j => @Opposite_Functor P X (D j))
    (fun i j f => @Opposite_Transform P X _ _ (@fmap _ _ D j i f)) _ _ _).
  - intros i j f g H p. exact (@fmap_respects _ _ D j i f g H p).
  - intros i p. exact (@fmap_id _ _ D i p).
  - intros i j k f g p. exact (@fmap_comp _ _ D k j i g f p).
Defined.

Context (L : ∀ p : P, Colimit (Eval p ◯ D)).

(* Evaluation of the opposite diagram has the same objects and maps as
   the opposite of the evaluation. Re-index the cone records, keeping
   both the chosen injections and the chosen mediating arrows. *)
Definition pointwise_dual_limit (p : P) :
  Limit (@Eval (P^op) (X^op) p ◯ pointwise_op_diagram).
Proof using L.
  pose (N := @limit_cone _ _ _ (L p)).
  pose (E := @Eval (P^op) (X^op) p ◯ pointwise_op_diagram).
  refine (@Build_Limit _ _ E
    (@Build_Cone _ _ E vertex_obj[N]
      (@Build_ACone _ _ _ E (cone_leg N) (fun i j f => cone_leg_coh N f))) _).
  intro M.
  exact (@ump_limits _ _ _ (L p)
    (@Build_Cone _ _ ((Eval p ◯ D)^op) vertex_obj[M]
      (@Build_ACone _ _ _ ((Eval p ◯ D)^op) (cone_leg M)
        (fun i j f => cone_leg_coh M f)))).
Defined.

Let T := PointwiseLimitCone pointwise_op_diagram pointwise_dual_limit.

Definition PointwiseColimit : P ⟶ X :=
  @Opposite_Functor (P^op) (X^op) vertex_obj[T].

Definition PointwiseColimitCocone : Cocone D.
Proof using T.
  unshelve refine (@Build_Cone (J^op) ([P, X]^op) (D^op) PointwiseColimit
    (@Build_ACone (J^op) ([P, X]^op) PointwiseColimit (D^op)
      (fun j => @Opposite_Transform (P^op) (X^op) _ _ (cone_leg T j)) _)).
  intros i j f p. exact (cone_leg_coh T f p).
Defined.

(* Any competing cocone becomes a cone on the opposite diagram. *)
Definition pointwise_op_cone (M : Cocone D) : Cone pointwise_op_diagram.
Proof.
  unshelve refine (@Build_Cone (J^op) [P^op, X^op] pointwise_op_diagram (@Opposite_Functor P X vertex_obj[M])
    (@Build_ACone (J^op) [P^op, X^op] _ pointwise_op_diagram
      (fun j => @Opposite_Transform P X _ _ (cocone_inj M j)) _)).
  intros i j f p. exact (@cocone_inj_coherence J [P, X] D M j i f p).
Defined.

Definition PointwiseIsColimitCocone : IsColimitCocone PointwiseColimitCocone.
Proof.
  intro M.
  pose (U := PointwiseIsLimitCone pointwise_op_diagram pointwise_dual_limit
               (pointwise_op_cone M)).
  unshelve refine {| unique_obj :=
    @Opposite_Transform (P^op) (X^op) _ _ (unique_obj U) |}.
  - intros j p. exact (unique_property U j p).
  - intros v Hv p.
    exact (uniqueness U (@Opposite_Transform P X _ _ v) (fun j q => Hv j q) p).
Defined.

Definition Functor_Category_pointwise_colimit : Colimit D :=
  limitcone_limit PointwiseColimitCocone PointwiseIsColimitCocone.

(* The evaluated injections are the original injections. Transfer from
   this chosen cocone to every colimiting cocone by essential uniqueness. *)
Definition Eval_pointwise_IsColimitCocone (p : P) :
  IsColimitCocone (FCocone (Eval p) PointwiseColimitCocone) :=
  colimit_colimitcocone (L p).

Definition Eval_PreservesColimitCocone (p : P) : PreservesColimitCocone D (Eval p) :=
  fun N HN => limitcone_transport
    (ConeIso_sym (FCocone_iso (Eval p) (limitcone_iso HN PointwiseIsColimitCocone)))
    (Eval_pointwise_IsColimitCocone p).

(* In particular, for ANY global colimit, the canonical arrow from the
   chosen colimit at p to the evaluation of the global apex is invertible. *)
Definition Eval_colimit_comparison_iso (p : P) (K : Colimit D) :
  IsIsomorphism (cocone_comparison (Eval p) (@limit_cone _ _ _ K)
                   (colimit_colimitcocone (L p))) :=
  ColimitCocone_comparison_iso (Eval p) _ (colimit_colimitcocone (L p))
    (Eval_PreservesColimitCocone p _ (colimit_colimitcocone K)).

End PointwiseColimits.

Definition Fun_HasColimitsOfShape@{po ph xo xh jo r fo +}
  {J : Category@{jo xh xh}} {P : Category@{po ph ph}} {X : Category@{xo xh xh}}
  (H : ∀ K : J ⟶ X, Colimit@{r jo xh xo} K) :
  ∀ D : J ⟶ [P, X], Colimit@{r jo ph fo} D :=
  fun D => Functor_Category_pointwise_colimit D (fun p => H (Eval p ◯ D)).

Definition Functor_Category_Cocomplete@{po ph xo xh r jo fo +}
  {P : Category@{po ph ph}} {X : Category@{xo xh xh}}
  (H : @Cocomplete@{r jo xh xo} X) : @Cocomplete@{r jo ph fo} ([P, X]) :=
  fun J => Fun_HasColimitsOfShape (H J).

Definition ev_PreservesAllColimits@{po ph xo xh r jo +}
  {P : Category@{po ph ph}} {X : Category@{xo xh xh}}
  (H : @Cocomplete@{r jo xh xo} X) (p : P) : PreservesAllColimits (Eval p) :=
  fun J D => PreservesColimitCocone_PreservesColimit
    (Eval_PreservesColimitCocone D (fun q => H J (Eval q ◯ D)) p).

Definition Presheaf_Cocomplete (C : Category) : @Cocomplete ([C^op, Sets]) :=
  Functor_Category_Cocomplete Sets_Cocomplete.
