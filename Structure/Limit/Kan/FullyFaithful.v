Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Theory.Adjunction.
Require Import Category.Theory.Kan.Extension.
Require Import Category.Adjunction.FullFaithful.
Require Import Category.Adjunction.Natural.Transformation.Universal.
Require Import Category.Construction.Comma.
Require Import Category.Construction.Opposite.
Require Import Category.Construction.Subcategory.
Require Import Category.Functor.Opposite.
Require Import Category.Functor.Diagonal.
Require Import Category.Instance.One.
Require Import Category.Instance.Fun.
Require Import Category.Instance.Fun.Morphisms.
Require Import Category.Structure.Initial.
Require Import Category.Structure.Terminal.
Require Import Category.Structure.Cone.
Require Import Category.Structure.Limit.
Require Import Category.Structure.Limit.Preservation.
Require Import Category.Structure.Limit.Initial.
Require Import Category.Structure.Limit.Kan.Pointwise.
Require Import Category.Structure.Limit.Kan.Existence.

(** * Pointwise Kan extensions along full functors

    Mac Lane X.3 Corollary 3 and Exercise 4. Fullness supplies a lift of
    each comma arrow. The diagram need only identify any two lifts whose
    F-images agree; the lift itself need not be uniquely chosen. *)
(* The limit mediator to the chosen cone inverts the distinguished
   arrow if that arrow recovers every leg and the chosen leg is identity.
   Applying this to an opposite category gives the colimit argument. *)
Local Definition kan_evaluation_iso {J C : Category} {D : J ⟶ C}
  (N Q : Cone D) (HN : IsLimitCone N) (j : J)
  (h : vertex_obj[N] ~{C}~> vertex_obj[Q])
  (Hmono : ∀ u v : vertex_obj[Q] ~{C}~> vertex_obj[Q],
    cone_leg Q j ∘ u ≈ cone_leg Q j ∘ v → u ≈ v)
  (Hfac : ∀ x, cone_leg Q x ∘ h ≈ cone_leg N x) : IsIsomorphism h.
Proof.
  pose (k := unique_obj (HN Q)).
  unshelve refine {| two_sided_inverse := k |}.
  - apply Hmono.
    etransitivity; [ exact (comp_assoc _ _ _) |].
    etransitivity.
    + apply compose_respects; [ exact (Hfac j) | reflexivity ].
    + etransitivity; [ exact (unique_property (HN Q) j) | symmetry; apply id_right ].
  - transitivity (unique_obj (HN N)).
    + symmetry; apply (uniqueness (HN N)); intro x.
      etransitivity; [ exact (comp_assoc _ _ _) |].
      etransitivity; [| exact (Hfac x) ].
      apply compose_respects; [ exact (unique_property (HN Q) x) | reflexivity ].
    + apply (uniqueness (HN N)); intro x; exact (id_right (cone_leg N x)).
Defined.

Section Ulmer.
Context {A B C : Category} (F : A ⟶ B) (X : A ⟶ C).
Context (HF : Functor.Full F).
Definition AsFaithfulAs : Type :=
  ∀ (a b : A) (f g : a ~> b), fmap[F] f ≈ fmap[F] g → fmap[X] f ≈ fmap[X] g.
Context (H : AsFaithfulAs).

#[local] Obligation Tactic := idtac.
Program Definition ulmer_cone (a : A) : Cone (@ran_comma_diagram A B F C X (F a)) :=
  @Build_Cone (=(F a) ↓ F) C _ (X a)
    (@Build_ACone (=(F a) ↓ F) C (X a) _
      (fun x => fmap[X] (@prefmap _ _ F HF a (snd `1 x) (`2 x))) _).
Next Obligation.
  intros a x y z; destruct x as [[t b] f], y as [[t' c] g], z as [[u v] sq];
    destruct t, t'; simpl in *.
  rewrite <- fmap_comp.
  apply H.
  rewrite fmap_comp, !fmap_sur.
  rewrite id_right in sq.
  symmetry; exact sq.
Qed.

Section Canonical.
Context (M : B ⟶ C) (μ : M ◯ F ⟹ X).
Context (P : ∀ b : B, IsLimitCone (@ran_ump_cone A B F C X M μ b)).
Definition ulmer_counit_is_iso (a : A) : IsIsomorphism (transform[μ] a).
Proof using HF H P.
  pose (j := @ran_id_obj A B F a).
  pose (N := @ran_ump_cone A B F C X M μ (F a)).
  assert (E : cone_leg (ulmer_cone a) j ≈ id).
  { change (fmap[X] (@prefmap _ _ F HF a a id) ≈ id).
    transitivity (fmap[X] (id : a ~{A}~> a));
      [ apply H; rewrite fmap_sur, fmap_id; reflexivity | apply fmap_id ]. }
  assert (Hfac : ∀ x, cone_leg (ulmer_cone a) x ∘ transform[μ] a ≈ cone_leg N x).
  { intro x; destruct x as [[t b] f]; destruct t.
    transitivity (transform[μ] b ∘ fmap[M] (fmap[F] (@prefmap _ _ F HF a b f))).
    { exact (@naturality _ _ _ _ μ _ _ (@prefmap _ _ F HF a b f)). }
    apply compose_respects;
      [ reflexivity | exact (@fmap_respects B C M _ _ _ _ (@fmap_sur A B F HF a b f)) ]. }
  refine (kan_evaluation_iso N (ulmer_cone a) (P (F a)) j _ _ Hfac).
  intros u v Euv.
  transitivity (cone_leg (ulmer_cone a) j ∘ u).
  { rewrite E; symmetry; apply id_left. }
  etransitivity; [ exact Euv |]. rewrite E; apply id_left.
Defined.
End Canonical.
Definition ulmer_ran_iso {M : B ⟶ C} (μ : M ◯ F ⟹ X)
  (P : ∀ b, IsLimitCone (@ran_ump_cone A B F C X M μ b)) :
  M ◯ F ≅[[A,C]] X :=
  @IsIsoToIso [A,C] _ _ μ (componentwise_iso μ (ulmer_counit_is_iso M μ P)).
End Ulmer.

Section FullyFaithfulKan.
Context {A B C : Category} (F : A ⟶ B).
Context (HF : Functor.Full F) (HA : Faithful F).

(* The comma identity is initial: fullness chooses the second
   component and faithfulness makes every such component unique. *)
#[local] Obligation Tactic := idtac.
Program Definition ran_id_initial (a : A) : @Initial (=(F a) ↓ F) :=
  {| terminal_obj := @ran_id_obj A B F a;
     one := fun x => ((ttt, @prefmap _ _ F HF a (snd `1 x) (`2 x)); _) |}.
Next Obligation. intros a x; simpl; now rewrite id_right, id_right, fmap_sur. Qed.
Next Obligation.
  intros a [[t b] f] [[u v] e] [[u' v'] e']; destruct t, u, u'; simpl in *.
  split; [ reflexivity | apply (@fmap_inj _ _ F HA) ].
  rewrite !id_right in e, e'. now rewrite <- e, <- e'.
Qed.

(* Dual comma identity. The reversed triangle is still solved by the
   same full hom-map; the calculation of the colimit at this object
   below is the limit argument in the opposite category. *)
Program Definition lan_id_terminal (a : A) : @Terminal (F ↓ =(F a)) :=
  {| terminal_obj := @lan_id_obj A B F a;
     one := fun x => ((@prefmap _ _ F HF (fst `1 x) a (`2 x), ttt); _) |}.
Next Obligation. intros a x; simpl; now rewrite id_left, id_left, fmap_sur. Qed.
Next Obligation.
  intros a [[b t] f] [[v u] e] [[v' u'] e']; destruct t, u, u'; simpl in *.
  split; [ apply (@fmap_inj _ _ F HA) | reflexivity ].
  rewrite !id_left in e, e'. now rewrite e, e'.
Qed.

(* Keep the actual transformation as the forward arrow of the iso. *)
Local Definition iso_replace {D : Category} {x y : D} (f g : x ~{D}~> y)
  (E : f ≈ g) (I : IsIsomorphism f) : IsIsomorphism g.
Proof.
  unshelve refine {| two_sided_inverse := @two_sided_inverse _ _ _ _ I |}.
  - rewrite <- E. exact (@is_right_inverse _ _ _ _ I).
  - rewrite <- E. exact (@is_left_inverse _ _ _ _ I).
Defined.

(* One evaluation argument in both variances. In the left case D is
   the opposite target category, T is the opposite comma diagram,
   and N is the cocone read as a cone. *)
Local Definition kan_limit_identity_iso {J D : Category} (I : @Initial J)
  {T : J ⟶ D} (N : Cone T) (P : IsLimitCone N)
  (h : vertex_obj[N] ~{D}~> T (@initial_obj J I))
  (E : cone_leg N (@initial_obj J I) ≈ h) : IsIsomorphism h :=
  iso_replace _ h E (fst (@limiting_iff_initial_leg_iso J D I T N) P).

Definition fully_faithful_ran_component {X : A ⟶ C} {M : B ⟶ C} (μ : M ◯ F ⟹ X)
  (P : ∀ b, IsLimitCone (@ran_ump_cone A B F C X M μ b)) (a : A) :
  IsIsomorphism (transform[μ] a).
Proof using HF HA.
  pose (N := @ran_ump_cone A B F C X M μ (F a)).
  refine (kan_limit_identity_iso (ran_id_initial a) N (P (F a)) _ _).
  change (transform[μ] a ∘ fmap[M] id ≈ transform[μ] a).
  now rewrite fmap_id, id_right.
Defined.

Definition fully_faithful_lan_component {X : A ⟶ C} {M : B ⟶ C} (η : X ⟹ M ◯ F)
  (P : ∀ b, IsColimitCocone (@lan_ump_cocone A B F C X M η b)) (a : A) :
  IsIsomorphism (transform[η] a).
Proof using HF HA.
  pose (N := @lan_ump_cocone A B F C X M η (F a)).
  refine (iso_of_op (transform[η] a)
    (@kan_limit_identity_iso ((F ↓ =(F a))^op) (C^op)
      (lan_id_terminal a) _ N (P (F a)) _ _)).
  change (fmap[M] id ∘ transform[η] a ≈ transform[η] a).
  now rewrite fmap_id, id_left.
Defined.
Definition fully_faithful_ran_iso {X : A ⟶ C} {M : B ⟶ C} (μ : M ◯ F ⟹ X)
  (P : ∀ b, IsLimitCone (@ran_ump_cone A B F C X M μ b)) :
  M ◯ F ≅[[A,C]] X :=
  @IsIsoToIso [A,C] _ _ μ (componentwise_iso μ (fully_faithful_ran_component μ P)).

Definition fully_faithful_lan_iso {X : A ⟶ C} {M : B ⟶ C} (η : X ⟹ M ◯ F)
  (P : ∀ b, IsColimitCocone (@lan_ump_cocone A B F C X M η b)) :
  X ≅[[A,C]] M ◯ F :=
  @IsIsoToIso [A,C] _ _ η (componentwise_iso η (fully_faithful_lan_component η P)).

Local Abbreviation I := (@Induced A B F C).
Section Right.
Context (R : @RightKan A B F C) (P : PointwiseRightKan F R).
Local Abbreviation U := (@Ran A B F C R).
Local Abbreviation AR := (@ran_adjoint A B F C R).

Definition pointwise_ran_counit_component (X : A ⟶ C) :
  @IsIsomorphism [A,C] _ _ (@Theory.Adjunction.counit _ _ _ _ AR X) :=
  componentwise_iso _ (fully_faithful_ran_component _ (P X)).

Definition pointwise_ran_reflection : I ◯ U ≅[[ [A,C], [A,C] ]] Id :=
  @IsIsoToIso [[A,C], [A,C]] _ _ _
    (componentwise_iso (@Transformation.counit _ _ _ _ (Adjunction_to_Transform (A:=AR)))
       pointwise_ran_counit_component).

Definition pointwise_ran_fully_faithful : (Functor.Full U * Faithful U)%type :=
  snd (@right_adjoint_fully_faithful_iff_counit_iso _ _ _ _ AR) pointwise_ran_counit_component.
End Right.

Section Left.
Context (L : @LeftKan A B F C) (P : PointwiseLeftKan F L).
Local Abbreviation T := (@Lan A B F C L).
Local Abbreviation AL := (@lan_adjoint A B F C L).

Definition pointwise_lan_unit_component (X : A ⟶ C) :
  @IsIsomorphism [A,C] _ _ (@Theory.Adjunction.unit _ _ _ _ AL X) :=
  componentwise_iso _ (fully_faithful_lan_component _ (P X)).

Definition pointwise_lan_coreflection : Id ≅[[ [A,C], [A,C] ]] I ◯ T :=
  @IsIsoToIso [[A,C], [A,C]] _ _ _
    (componentwise_iso (@Transformation.unit _ _ _ _ (Adjunction_to_Transform (A:=AL)))
       pointwise_lan_unit_component).

Definition pointwise_lan_fully_faithful : (Functor.Full T * Faithful T)%type :=
  snd (@left_adjoint_fully_faithful_iff_unit_iso _ _ _ _ AL) pointwise_lan_unit_component.
End Left.
End FullyFaithfulKan.

(** Along a full inclusion, the counit itself is the comparison iso.
    On identifying the restricted extension with the original diagram
    by that comparison, the counit becomes identity up to [≈]. No
    equality of functor records or of their object functions is needed. *)
Section Inclusion.
Context {B C : Category} (S : Subcategory B) (H : Subcategory.Full B S).
Local Abbreviation K := (Incl B S).
Context {X : Sub B S ⟶ C} {M : B ⟶ C} (μ : M ◯ K ⟹ X).
Context (P : ∀ b, IsLimitCone (@ran_ump_cone (Sub B S) B K C X M μ b)).

Definition full_inclusion_ran : M ◯ K ≅[[ Sub B S, C ]] X :=
  fully_faithful_ran_iso K (Full_Implies_Full_Functor B S H) (Incl_Faithful B S) μ P.

Lemma full_inclusion_ran_identity_counit :
  μ ∘[[ Sub B S, C ]] from full_inclusion_ran ≈ @id [Sub B S,C] X.
Proof. exact (iso_to_from full_inclusion_ran). Qed.
End Inclusion.
