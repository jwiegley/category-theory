From Stdlib Require Import Vectors.Fin.

Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Instance.Discrete.
Require Import Category.Structure.Initial.
Require Import Category.Structure.Terminal.
Require Import Category.Structure.Cartesian.
Require Import Category.Structure.Cocartesian.
Require Import Category.Structure.Cone.
Require Import Category.Structure.Limit.Finite.
Require Import Category.Structure.Limit.Preservation.
Require Import Category.Structure.Limit.Coproduct.
Require Import Category.Structure.Equalizer.Fork.
Require Import Category.Structure.Coequalizer.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Preadditive.
Require Import Category.Structure.AbCategory.
Require Import Category.Structure.Additive.
Require Import Category.Structure.Biproduct.Cartesian.
Require Import Category.Structure.Biproduct.Finite.
Require Import Category.Structure.Kernel.
Require Import Category.Structure.Abelian.
Require Import Category.Structure.Abelian.Exact.
Require Import Category.Functor.Structure.Exact.

Section FiniteShapes.
Universes j h co dob.
Constraint j < h, h < co, co < dob.
Context {J : Category@{j h h}} {C : Category@{co h h}} {D : Category@{dob h h}}
  (F : C ⟶ D) (HJ : FiniteCategory J) (K : J ⟶ C).

(* The target test cone need not come from the source. The equations
   name the images of the original legs, with a unique mediator. *)
Example p546_finite_limit_ump {TC : @Terminal C} {TD : @Terminal D}
  {PC : @Cartesian C} {PD : @Cartesian D} (E : HasEqualizers C)
  (L : @LeftExactFunctor C D F TC TD PC PD) (N : Cone K) (U : IsLimitCone N)
  (M : Cone (F ◯ K)) :
  ∃! u : vertex_obj[M] ~{D}~> F (vertex_obj[N]),
    ∀ t : J, fmap[F] (cone_leg N t) ∘[D] u ≈[D] cone_leg M t :=
  fst (left_exact_iff_finite_limits F E) L J HJ K N U M.

Example p546_finite_colimit_ump {IC : @Initial C} {ID : @Initial D}
  {SC : @Cocartesian C} {SD : @Cocartesian D} (Q : HasCoequalizers C)
  (R : @RightExactFunctor C D F IC ID SC SD) (N : Cocone K) (U : IsColimitCocone N)
  (M : Cocone (F ◯ K)) :
  ∃! u : F (vertex_obj[N]) ~{D}~> vertex_obj[M],
    ∀ t : J, u ∘[D] fmap[F] (cocone_inj N t) ≈[D] cocone_inj M t :=
  colimitcocone_ump (fst (right_exact_iff_finite_colimits F Q) R J HJ K N U) M.
End FiniteShapes.

Section AbelianConsumers.
Context {C D : Category} {AC : Abelian C} {AD : Abelian D} (F : C ⟶ D).
Local Abbreviation Lex := (@LeftExactFunctor C D F (@zero_terminal C _) (@zero_terminal D _)
  (@biproduct_Cartesian C _ _) (@biproduct_Cartesian D _ _)).
Local Abbreviation Rex := (@RightExactFunctor C D F (@zero_initial C _) (@zero_initial D _)
  (@biproduct_Cocartesian C _ _) (@biproduct_Cocartesian D _ _)).

Example p546_from_diagrams
  (L : ∀ (J : Category), FiniteCategory J → ∀ K : J ⟶ C, PreservesLimitCone K F)
  (R : ∀ (J : Category), FiniteCategory J → ∀ K : J ⟶ C, PreservesColimitCocone K F) :
  ExactFunctor F := snd (exact_iff_finite_limits_colimits F) (L, R).

Example p546_from_direct_sums (S : PreservesFiniteDirectSums F)
  (K : PreservesKernels F) (Q : PreservesCokernels F) : ExactFunctor F :=
  (snd (left_exact_iff_direct_sums_kernels F) (S, K),
   snd (right_exact_iff_direct_sums_cokernels F) (S, Q)).

(* Apply the finite-sum test to the library's actual fold, not an
   unspecified object isomorphic to it. *)
Local Definition mapped_sum (L : Lex) {n : nat} (X : Fin.t n → C) :
  DirectSumLegs (fun i => F (X i)) (F (finite_biproduct X))
    (fun i => fmap[F] (finite_biproduct_proj X i)) (fun i => fmap[F] (finite_biproduct_inj X i)).
Proof.
  pose (O := @Build_FiniteObjects (DiscreteCat (Fin.t n)) n
    (fun k => k) (fun k => k) (fun k => eq_refl)).
  apply (fst (fst (left_exact_iff_direct_sums_kernels F) L) _ O).
  split; split.
  - apply finite_biproduct_diag.
  - intros i j H. rewrite (finite_biproduct_off X i j H); symmetry; apply pzero_zero_mor.
  - apply finite_biproduct_product.
  - apply finite_biproduct_coproduct.
Defined.

Example p546_sum_cotuple (L : Lex) {n : nat} (X : Fin.t n → C) (z : D)
  (v : ∀ i, F (X i) ~> z) :
  ∃! u : F (finite_biproduct X) ~{D}~> z,
    ∀ i, u ∘[D] fmap[F] (finite_biproduct_inj X i) ≈[D] v i :=
  icoprod_desc (snd (snd (mapped_sum L X))) v.

Example p546_empty_sum (L : Lex) (X : Fin.t 0 → C) (z : D)
  (f g : F (finite_biproduct X) ~{D}~> z) : f ≈[D] g.
Proof.
  pose (U := p546_sum_cotuple L X z (fun i => Fin.case0 (fun k => F (X k) ~{D}~> z) i)).
  transitivity (unique_obj U); [symmetry |]; apply (uniqueness U);
    intro i; inversion i.
Qed.

Example p546_left_sequence_lift (L : Lex) {a b c : C} (i : a ~> b) (p : b ~> c)
  (S : ShortLeftExact i p) {d : D} (h : d ~> F b) (Z : fmap[F] p ∘ h ≈ zero_mor) :
  ∃! u : d ~> F a, fmap[F] i ∘ u ≈ h :=
  kernel_desc (fst (short_left_exact_iff_kernel _ _) (left_exact_preserves_left_sequences F L i p S)) h Z.

Example p546_right_sequence_descent (R : Rex) {a b c : C} (i : a ~> b) (p : b ~> c)
  (S : ShortRightExact i p) {d : D} (h : F b ~> d) (Z : h ∘ fmap[F] i ≈ zero_mor) :
  ∃! u : F c ~> d, u ∘ fmap[F] p ≈ h :=
  cokernel_desc (fst (short_right_exact_iff_cokernel _ _) (right_exact_preserves_right_sequences F R i p S)) h Z.

Example p546_preserved_ses_legs (E : ExactFunctor F) (A : AdditiveFunctor F) {a b c : C}
  (i : a ~> b) (p : b ~> c) (S : ShortExact i p) :
  IsKernel (fmap[F] p) (fmap[F] i) * IsCokernel (fmap[F] i) (fmap[F] p) :=
  snd (snd (fst (short_exact_char _ _) (fst (exact_iff_preserves_SES F A) E _ _ _ i p S))).

(* No epimorphism hypothesis on f and no monomorphism hypothesis on g:
   preservation of short exact pairs must recover these arbitrary legs. *)
Example p546_ses_to_kernel (A : AdditiveFunctor F) (S : PreservesShortExactSequences F)
  {x y k : C} (f : x ~> y) (i : k ~> x) (I : IsKernel f i) {d : D}
  (h : d ~> F x) (Z : fmap[F] f ∘ h ≈ zero_mor) :
  ∃! u : d ~> F k, fmap[F] i ∘ u ≈ h.
Proof.
  pose (E := snd (exact_iff_preserves_SES F A) S).
  exact (kernel_desc (fst (snd (fst (exact_iff_additive_kernels_cokernels F) E)) _ _ _ f i I) h Z).
Qed.

Example p546_ses_to_cokernel (A : AdditiveFunctor F) (S : PreservesShortExactSequences F)
  {x y q : C} (g : x ~> y) (e : y ~> q) (Q : IsCokernel g e) {d : D}
  (h : F y ~> d) (Z : h ∘ fmap[F] g ≈ zero_mor) :
  ∃! u : F q ~> d, u ∘ fmap[F] e ≈ h.
Proof.
  pose (E := snd (exact_iff_preserves_SES F A) S).
  exact (cokernel_desc (snd (snd (fst (exact_iff_additive_kernels_cokernels F) E)) _ _ _ g e Q) h Z).
Qed.

Example p546_exact_pair (E : ExactFunctor F) {a b c : C} (f : a ~> b) (g : b ~> c)
  (H : ExactAt f g) : ExactAt (fmap[F] f) (fmap[F] g) :=
  fst (exact_iff_preserves_sequences F) E _ _ _ f g H.

Example p546_pairs_force_addition (H : PreservesExactSequences F) {a b : C} (f g : a ~> b) :
  fmap[F] (padd f g) ≈ padd (fmap[F] f) (fmap[F] g).
Proof.
  pose (E := snd (exact_iff_preserves_sequences F) H).
  exact (@fmap_padd C D _ _ F (fst (fst (exact_iff_additive_kernels_cokernels F) E)) _ _ f g).
Qed.
End AbelianConsumers.

Example p546_identity {C : Category} {AC : Abelian C} : ExactFunctor (@Id C) :=
  snd (exact_iff_preserves_sequences (@Id C)) (fun _ _ _ _ _ H => H).
