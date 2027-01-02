Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Theory.Adjunction.
Require Import Category.Theory.Monad.
Require Import Category.Construction.Opposite.
Require Import Category.Structure.Terminal.
Require Import Category.Structure.Initial.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Cat.
Require Import Category.Adjunction.Map.
Require Import Category.Adjunction.Compose.
Require Import Category.Monad.Algebra.
Require Import Category.Monad.Eilenberg.Moore.
Require Import Category.Monad.Eilenberg.Moore.Adjunction.
Require Import Category.Monad.Comparison.
Require Import Category.Monad.Morphism.
Require Import Category.Monad.Kleisli.
Require Import Category.Monad.Kleisli.Adjunction.
Require Import Category.Monad.Kleisli.Comparison.
Require Import Category.Monad.Identity.
Require Import Category.Monad.Comparison.Resolution.

Generalizable All Variables.

(** * The category of resolutions of a monad: the Kleisli resolution
      initial, the Eilenberg–Moore resolution terminal *)

(* Book: Mac Lane, "Categories for the Working Mathematician", 2nd ed.,
         Springer GTM 5, 1998, §VI.5 "Free Algebras for a Monad", printed
         p. 148 (PDF p. 157): Theorem 3 — maclane:VI.5:thm3; Exercises 4
         and 5 — maclane:VI.5:ex4, maclane:VI.5:ex5.
   Book: Awodey, "Category Theory", 1st ed. (Carnegie Mellon pre-print,
         September 2005), §10.3, the unnumbered remark on printed p. 277
         (PDF p. 286) — awodey:10.3:remark-kleisli-nonuniqueness.
   Book: Riehl, "Category Theory in Context", §5.2: the category Adj_T,
         printed pp. 192-193 (PDF pp. 212-213) —
         riehl:5.2:construction-adjT; Proposition 5.2.13 and the remark
         after it, printed pp. 193-194 (PDF pp. 213-214) —
         riehl:5.2:prop13.
   nLab: https://ncatlab.org/nlab/show/Kleisli+category
   nLab: https://ncatlab.org/nlab/show/Eilenberg-Moore+category

   WHAT THE BOOKS SAY, read from the page images.  Mac Lane, Theorem 3:
   "Given a monad ⟨T, η, μ⟩ in X, consider the category with objects all
   those adjunctions ⟨F, G, η, ε⟩ : X ⇀ A which define ⟨T, η, μ⟩ in X,
   and with arrows those maps of adjunctions (§IV.7) which are the
   identity on X.  This category has an initial object – the Kleisli
   construction – and a terminal object ⟨F^T, G^T, η, ε^T⟩ : X → X^T
   with the comparison functor X_T --L--> A --K--> X^T."  Exercise 4:
   "In the summary comparison Theorem 3, does the category of all
   adjunctions really exist?"  Exercise 5: "If ⟨F, G, η, ε⟩ : X ⇀ B
   defines the monad ⟨T, η, μ⟩ in X, while a second adjunction
   ⟨L, R, η', ε'⟩ : B ⇀ A defines the identity monad in B (i.e.,
   RL = I_B, η' = 1, and Rε'L = 1), prove that the composite adjunction
   X ⇀ A defines in X the same monad ⟨T, η, μ⟩."  Awodey, p. 277: "There
   may be many different categories D and adjunctions F ⊣ U : D → C, all
   giving the same monad on C.  We have used the Eilenberg-Moore category
   C^T, but there is also something called the "Kleisli category", which
   is in general different from C^T, but also has an adjoint pair to C
   giving rise to the same monad".  Riehl, p. 192: Adj_T has for objects
   "fully-specified adjunctions" inducing (T, η, μ), and a morphism "is a
   functor K : D → D' commuting with both the left and right adjoints,
   i.e., so that KF = F' and U'K = U.  Because the units of F ⊣ U and
   F' ⊣ U' are the same, ... any such functor K defines a strict morphism
   of adjunctions."  Proposition 5.2.13, p. 193: "The Kleisli adjunction
   F_T ⊣ U_T is initial in Adj_T and the Eilenberg–Moore adjunction
   F^T ⊣ U^T is terminal", the mediating functors forced by its proof:
   "JX := FX", "Jf := FX --Ff--> FUFY --ε_{FY}--> FY", "KD := (UD, Uε_D)"
   and K f = U f.  And p. 194: "there is a unique functor from the
   Kleisli category for any monad to the Eilenberg–Moore category that
   commutes with the free and forgetful functors from and to the
   underlying category."

   WHERE THIS FILE SITS.  Monad/Comparison/Resolution.v (#482) is the
   theory of a comparison between two given resolutions, Mac Lane's
   §VI.7; this file builds on it the category of all the resolutions of
   one monad, §VI.5, with the Kleisli and identity-monad material that
   #482 does not need.

   THE READING.  An object, a [Resolution T], is an adjunction
   F ⊣ G : X ⇀ A ([res_cat], [res_left], [res_right], [res_adj]) with
   [res_iso], an isomorphism in Monad/Morphism.v's [Monads X] from the
   monad it induces (Monad/Comparison.v's [Adjunction_Induced_Monad]) to
   T: "define" is data, as #482 reads "defines the same monad".  An
   arrow R ⟶ S ([Res_hom]) is #482's [Comparison] of R to S over the
   identification θ_S⁻¹ θ_R of their monads: a functor M with
   M F_R ≈ F_S and G_S M ≈ G_R, natural isomorphisms, and the coherence
   [cmp_monad], that the identification the two triangles induce is
   θ_S⁻¹ θ_R.  It is Mac Lane's arrow, a map of adjunctions which is the
   identity on X, read at ≈: [Res_map] is #482's [Comparison_map], with
   K := M and L := Id[X] at [eq_refl] ([Res_map_K], [Res_map_L]).  The
   coherence is not Riehl's "no extra compatibility": with her
   equalities it holds of itself; at ≈ it does not, and without it
   neither extreme would be unique.  On the Eilenberg–Moore side #482's
   [K_no_coherent_comparison] has a functor with both triangles that is a
   comparison only over another θ; on the Kleisli side #482's
   [printed_awodey_not_unique] has two functors out of the Kleisli
   category of LZ × (−), each with Φ F_T = F^T on the nose and
   U^T Φ ≅ U_T, that are not ≈.

   THE HOM-SETOID.  Two arrows are ≈ when their functors are, in
   Theory/Functor.v's [Functor_Setoid] ([Res_homset]): the ≈ of
   Instance/Cat.v's [Cat], so that forgetting a resolution to its
   category is a functor [Res_Forget] into [Cat], faithful by conversion
   ([Res_Forget_Faithful]).  Mac Lane compares arrows as functors, and
   the library reads an equation of functors as a natural isomorphism.
   The finer reading, by compatible isomorphisms, is stated beside it and
   not taken as the setoid (NOT DELIVERED): [Kleisli_cmp_unique_cell] and
   #482's [Comparison_unique_pair_cell].

   THE CALCULUS.  #482 builds no identity, composite or transport of
   comparisons; they are here, over any adjunctions.
   [Comparison_transport] moves a comparison along to θ1 ≈ to θ2,
   keeping its functor and triangles ([Comparison_transport_functor],
   [eq_refl]).  [Comparison_id] is Id over the identity of [Monads X],
   with identity triangles.  [Comparison_compose] is M ◯ N over θ1 θ2,
   with triangles α_x := α^P_x ∘ M α^Q_x and β_a := β^Q_a ∘ β^P_{N a},
   its coherence from those of P and Q and the naturality of β^P
   ([Comparison_compose_coherence]).  [Resolutions T] takes for identity
   [Comparison_id] transported along θ⁻¹ θ ≈ id ([Res_id_theta]) and for
   composite [Comparison_compose] transported along
   (θ_U⁻¹ θ_S)(θ_S⁻¹ θ_R) ≈ θ_U⁻¹ θ_R ([Res_compose_theta]).  Their
   functors are Id and M ◯ N at [eq_refl] ([Res_id_functor],
   [Res_compose_functor]), so the category laws are Cat's
   ([fun_equiv_id_left], [fun_equiv_id_right], [fun_equiv_comp_assoc],
   [Compose_respects]).

   THE EILENBERG–MOORE RESOLUTION IS TERMINAL.  [EM_Resolution] is X^T
   with #482's [EM_Monad_iso] (identity components).  [Res_Terminal]
   takes for the arrow from R #482's [EM_terminal], the Lemma's
   comparison through Beck.v's created coequalizers ([monadic_creates]),
   and for its uniqueness #482's [EM_terminal_unique]: any two arrows
   R ⟶ X^T have naturally isomorphic functors, the uniqueness of Res T's
   setoid; that isomorphism is moreover the only natural family
   compatible with the left triangles (#482's
   [Comparison_unique_pair_cell] at [monadic_creates]).

   THE KLEISLI RESOLUTION IS INITIAL.  [Kleisli_Resolution] is X_T with
   [Kleisli_Monad_iso], the analogue of [EM_Monad_iso], identity
   components both ways ([Kleisli_Monad_iso_to],
   [Kleisli_Monad_iso_from], [eq_refl]).  The arrow to R,
   [Kleisli_arrow], follows the recipe of #482's review.  #475's L
   (Monad/Kleisli/Comparison.v's [Kleisli_Comparison]) is a comparison
   ([Kleisli_Comparison_Comparison], over [Kleisli_L_theta], identity
   components; its coherence reads #475's two triangles back, which end
   [Defined]), but out of the Kleisli resolution of the monad R induces,
   not of T.  It is composed ([Comparison_compose]) after
   [Kleisli_change] of θ_R⁻¹: the Kleisli functor [mh_Kleisli] of
   θ_R⁻¹ : T ⇝ G F, f ↦ θ⁻¹_y ∘ f, as a comparison of the two Kleisli
   resolutions; and transported ([Kleisli_arrow_theta]).  Its functor
   sends x to F x and f to the transpose of θ⁻¹_y ∘ f, both at [eq_refl]
   ([Kleisli_arrow_obj], [Kleisli_arrow_map]), and f to
   ε_{F y} ∘ F (θ⁻¹_y ∘ f) at ≈ ([Kleisli_arrow_map_counit]).
   Uniqueness, [Kleisli_cmp_unique]: any two comparisons out of a
   Kleisli resolution over one θ have ≈ functors.  By #482's
   [Comparison_transpose] (Riehl's (ii)) a comparison sends a Kleisli
   arrow f to α_y⁻¹ ∘ ⌈θ_y ∘ f⌉ ∘ α_x ([Kleisli_cmp_fmap], through
   [Kleisli_cmp_from_be], the coherence solved for β⁻¹), so α^Q⁻¹ α^P
   ([Kleisli_cmp_iso]) is natural; it commutes with the left triangles
   ([Kleisli_cmp_iso_left]) and is the only family of arrows that does,
   natural or not, every object of the Kleisli category being F_T x
   ([Kleisli_cmp_unique_cell]).  [Res_Initial] packages the two.

   THEOREM 3 IN ONE CATEGORY, AND K L.  [Resolutions_extremes] is
   [Res_Initial] and [Res_Terminal] in ONE category [Resolutions T],
   bound once by a [let] (two occurrences would be two instances; see
   EXERCISE 4 for where one exists).  #475's [Kleisli_EM], Riehl's K of
   her Lemma 5.2.14, is an arrow from the Kleisli to the Eilenberg–Moore
   resolution with identity triangles ([Kleisli_EM_arrow]), and every
   comparison between the two is ≈ to it ([Kleisli_EM_unique]): Riehl's
   "unique functor from the Kleisli category ... to the Eilenberg–Moore
   category".  Mac Lane's display X_T --L--> A --K--> X^T: through every
   resolution the terminal arrow after the initial one is ≈ [Kleisli_EM]
   ([Resolutions_KL]).

   RIEHL'S J AND K.  At an adjunction F ⊣ G inducing T itself
   ([Adj_Resolution], with [iso_id]): J is #475's L transported
   ([Riehl_J]; its functor is L at [eq_refl], [Riehl_J_functor];
   J X = F X at [eq_refl], [Riehl_J_obj]; J f ≈ ε_{F Y} ∘ F f,
   [Riehl_J_map], refused at [eq_refl] in #475's probe, its R4), and K is
   Monad/Comparison.v's [EM_Comparison] transported ([Riehl_K]; its
   functor at [eq_refl], [Riehl_K_functor]; K D = (U D, U ε_D) on carrier
   and structure map at [eq_refl], [Riehl_K_obj], [Riehl_K_alg];
   K f = U f at [eq_refl], [Riehl_K_map]).  The initial and terminal
   arrows at that resolution are ≈ J and K ([Riehl_J_unique],
   [Riehl_K_unique]) but not convertible to them: the probe refuses the
   first at an arrow and the second at an object, at [eq_refl] (R3, R4).
   K J ≈ [Kleisli_EM] ([Riehl_KJ]); its object equation is, up to
   conversion, #482's R1, refused.

   EXERCISE 5.  "Defines the identity monad" is data, ι, an isomorphism
   in [Monads B] from the monad of L ⊣ R to Monad/Identity.v's
   (Id[B]; [IdMonad] B).  [Compose_Monad_iso]: the composite adjunction,
   Adjunction/Compose.v's [Adjunction_Compose], defines the monad of
   F ⊣ G, an isomorphism in [Monads X] with components G ι_{F x} and
   G ι⁻¹_{F x} at [eq_refl] ([Compose_Monad_iso_to],
   [Compose_Monad_iso_from]; ι's components are [Compose_iota] and
   [Compose_iota_inv], with their objects written R (L b) and b).  Its
   unit law is ι's under G after [Adjunction_Compose_unit]
   ([Compose_Monad_ret]); its multiplication law is ι's
   ([Compose_iota_join]), then the counit's naturality and ι's twice
   ([Compose_iota_natural]), after [Adjunction_Compose_counit]
   ([Compose_Monad_join]).  Its inverse is [mh_inverse]: inverses of the
   components of a morphism of monads form a morphism of monads, and the
   two an isomorphism of [Monads C] ([mh_inverse_iso]); with
   [Monads_iso_to_from] and [Monads_iso_from_to] for the converse, this
   characterizes the isomorphisms of [Monads C] by their components.
   For a resolution S of T, [Res_compose_identity] is the composite as a
   resolution of T.  Mac Lane's "i.e." is ι with identity components,
   where the composite's identification has components G id.  The
   premise is witnessed at Mac Lane's own example of §VI.3, the
   discrete-space adjunction, by Instance/Top/Monadicity.v's
   [disc_id_iso] (the probe's C31).

   EXERCISE 4, THE SIZE OF Res T, measured.  [Resolutions T] is not one
   category but one per universe level of its objects' categories, as
   Instance/Cat.v's [Cat] is:
   - Res T sits strictly above its objects.  [Resolution]'s sort is
     Type@{max(m2,u0+1,u2+1)}, u2 the object level of [res_cat] and u0
     X's hom level, and the block of [Resolutions] puts the object level
     of its categories strictly below its own (u11 < u1).  So no Res T
     has among its objects a resolution whose category is that Res T:
     the probe's R1 is refused by a universe inconsistency, and its
     control C1 accepts the same resolution as an object one level up.
   - Theory/Category.v's [Category] is not cumulative, so a Res T holds
     only resolutions whose categories share one object level.
     Monad/Kleisli.v's [Kleisli] keeps X's object level (its binder), so
     [Kleisli_Resolution] is an object of Res T only at that level;
     Eilenberg–Moore algebras carry arrows of X, so the level of
     [EM_Resolution] is at least X's object and hom levels.  Theorem 3
     holds in one category only there, and only when X's hom level is at
     most its object level: [Resolutions_extremes]
     carries u0 <= u, and at an X declared with
     o < h the probe refuses it (R2) and accepts [Res_Initial] and
     [Res_Terminal] each (C2, C3), in two different instances of Res T.
   - Across levels nothing is lost: [Res_hom] binds its two resolutions
     at independent levels, so the extremal properties hold of every
     resolution at every level as statements about comparisons:
     [Kleisli_arrow] with [Kleisli_cmp_unique], #482's [EM_terminal]
     with [EM_terminal_unique], and [Kleisli_EM_unique],
     [Resolutions_KL], [Riehl_J_unique], [Riehl_K_unique] and [Riehl_KJ]
     are stated that way.
   So the category of all adjunctions defining T exists at each level,
   never as one category of them all, and its two extremes share a
   category exactly when X's hom level is at most its object level.

   STRENGTHS.  Every [Example] holds at [eq_refl], twenty-four, each
   restated in Test/ProbeResolutions476.v; every other statement is at ≈
   (Res T's setoid, natural isomorphisms, or ≈ of arrows).  Refused, in the
   probe: R1 and R2 by universe inconsistencies (EXERCISE 4); R3 and R4 at
   [eq_refl], by conversion (RIEHL'S J AND K), their Leibniz equality
   neither proved nor refuted.

   UNIVERSES.  Where a section names [Monads X] with explicit levels, it
   declares its object and hom levels apart (m1 m2, n1 n2 for [Monads B])
   and writes [Monads@{_ _ m1 m2} X].

   NOT DELIVERED.  The comonad side, the co-Kleisli resolution initial
   and the co-Eilenberg–Moore one terminal (Comonad/Duality.v's claim),
   which duality would give as this file at C^op.  The converse of
   [Res_map]: a map of adjunctions which is the identity on X is an
   arrow only if its induced identification of the monads is the given
   one, and without that #482's counterexamples apply.  The strict
   reading, Leibniz object equations as in Mac Lane and Riehl, as for
   #482.  The finer setoid of compatible isomorphisms with its category
   laws.  Riehl's K at a general identification θ, θ* after
   [EM_Comparison], as an arrow; the terminal arrow is #482's
   [EM_terminal], and K is ≈ to it at [Adj_Resolution] (the cheapest
   variant: Monad/Morphism/Algebra.v's [mh_EM] as a comparison of
   Eilenberg–Moore resolutions, as [Kleisli_change] is of Kleisli ones,
   composed with #482's [EM_Comparison_Comparison]).  A Kleisli category
   at a higher object level, which would put the Kleisli resolution in
   every Res T above X's object level.  An instance at which the Kleisli
   and Eilenberg–Moore categories are not equivalent (Awodey's "in
   general different").  [mh_inverse] belongs beside Monad/Morphism.v's
   [mh_compose]; it is stated here, its only consumer. *)

(* ------------------------------------------------------------------------ *)
(** ** Components of an isomorphism of monads *)

Section MonadsIso.

Universes m1 m2.

Context {X : Category} {N N' : Monads@{_ _ m1 m2} X}.
Context (ι : @Isomorphism (Monads@{_ _ m1 m2} X) N N').

Lemma Monads_iso_to_from (x : X) :
  transform[mh_transform (to ι)] x ∘ transform[mh_transform (from ι)] x
    ≈ id.
Proof. exact (iso_to_from ι x). Qed.

Lemma Monads_iso_from_to (x : X) :
  transform[mh_transform (from ι)] x ∘ transform[mh_transform (to ι)] x
    ≈ id.
Proof. exact (iso_from_to ι x). Qed.

End MonadsIso.

(* ------------------------------------------------------------------------ *)
(** ** The calculus of comparisons: transport, identity, composite *)

Section Transport.

Universes m1 m2.

Context {X : Category}.
Context {A : Category} {F : X ⟶ A} {G : A ⟶ X} (Adj : F ⊣ G).
Context {A' : Category} {F' : X ⟶ A'} {G' : A' ⟶ X} (Adj' : F' ⊣ G').
Context (θ1 θ2 : @Isomorphism (Monads@{_ _ m1 m2} X)
                   (G' ◯ F'; Adjunction_Induced_Monad Adj')
                   (G ◯ F; Adjunction_Induced_Monad Adj)).
Context (E : to θ1 ≈ to θ2).

Definition Comparison_transport (P : Comparison Adj Adj' θ1) :
  Comparison Adj Adj' θ2 :=
  {| cmp_functor := cmp_functor _ _ _ P;
     cmp_left := cmp_left _ _ _ P;
     cmp_right := cmp_right _ _ _ P;
     cmp_monad := fun x => Equivalence_Transitive _ _ _
                             (cmp_monad _ _ _ P x) (E x) |}.

Example Comparison_transport_functor (P : Comparison Adj Adj' θ1) :
  cmp_functor _ _ _ (Comparison_transport P) = cmp_functor _ _ _ P
  := eq_refl.

End Transport.

Section Identity.

Universes m1 m2.

Context {X : Category}.
Context {A : Category} {F : X ⟶ A} {G : A ⟶ X} (Adj : F ⊣ G).

Definition Comparison_id_left : Id[A] ◯ F ≈ F.
Proof.
  exists (fun x => iso_id).
  intros x y f; simpl.
  symmetry.
  transitivity (id ∘ fmap[F] f); [ apply id_right | apply id_left ].
Defined.

Definition Comparison_id_right : G ◯ Id[A] ≈ G.
Proof.
  exists (fun a => iso_id).
  intros a b f; simpl.
  symmetry.
  transitivity (id ∘ fmap[G] f); [ apply id_right | apply id_left ].
Defined.

Lemma Comparison_id_coherence (x : X) :
  fmap[G] (to (`1 Comparison_id_left x))
    ∘ from (`1 Comparison_id_right (F x))
    ≈ transform[mh_transform
                  (to (@iso_id (Monads@{_ _ m1 m2} X)
                         (G ◯ F; Adjunction_Induced_Monad Adj)))] x.
Proof.
  simpl.
  transitivity (fmap[G] (@id A (F x))); [ apply id_right | apply fmap_id ].
Qed.

Definition Comparison_id :
  Comparison Adj Adj
    (@iso_id (Monads@{_ _ m1 m2} X) (G ◯ F; Adjunction_Induced_Monad Adj)) :=
  {| cmp_functor := Id[A];
     cmp_left := Comparison_id_left;
     cmp_right := Comparison_id_right;
     cmp_monad := Comparison_id_coherence |}.

Example Comparison_id_functor : cmp_functor _ _ _ Comparison_id = Id[A]
  := eq_refl.

End Identity.

Section Compose.

Universes m1 m2.

Context {X : Category}.
Context {A : Category} {F : X ⟶ A} {G : A ⟶ X} (Adj : F ⊣ G).
Context {A' : Category} {F' : X ⟶ A'} {G' : A' ⟶ X} (Adj' : F' ⊣ G').
Context {A'' : Category} {F'' : X ⟶ A''} {G'' : A'' ⟶ X} (Adj'' : F'' ⊣ G'').
Context (θ1 : @Isomorphism (Monads@{_ _ m1 m2} X)
                (G' ◯ F'; Adjunction_Induced_Monad Adj')
                (G ◯ F; Adjunction_Induced_Monad Adj)).
Context (θ2 : @Isomorphism (Monads@{_ _ m1 m2} X)
                (G'' ◯ F''; Adjunction_Induced_Monad Adj'')
                (G' ◯ F'; Adjunction_Induced_Monad Adj')).
Context (P : Comparison Adj Adj' θ1) (Q : Comparison Adj' Adj'' θ2).

Local Abbreviation M := (cmp_functor _ _ _ P).
Local Abbreviation N := (cmp_functor _ _ _ Q).
Local Abbreviation alP x := (`1 (cmp_left _ _ _ P) x).
Local Abbreviation beP a := (`1 (cmp_right _ _ _ P) a).
Local Abbreviation alQ x := (`1 (cmp_left _ _ _ Q) x).
Local Abbreviation beQ a := (`1 (cmp_right _ _ _ Q) a).

(* M N F'' x ≅ M F' x ≅ F x *)
Definition Comparison_compose_left_iso (x : X) : M (N (F'' x)) ≅ F x.
Proof.
  unshelve refine (@Build_Isomorphism A (M (N (F'' x))) (F x)
                     (to (alP x) ∘ fmap[M] (to (alQ x)))
                     (fmap[M] (from (alQ x)) ∘ from (alP x)) _ _).
  - rewrite <- !comp_assoc.
    rewrite (comp_assoc (fmap[M] (to (alQ x)))).
    rewrite <- fmap_comp, iso_to_from, fmap_id, id_left.
    apply iso_to_from.
  - rewrite <- !comp_assoc.
    rewrite (comp_assoc (from (alP x))).
    rewrite iso_from_to, id_left.
    rewrite <- fmap_comp, iso_from_to.
    apply fmap_id.
Defined.

Definition Comparison_compose_left : (M ◯ N) ◯ F'' ≈ F.
Proof.
  exists Comparison_compose_left_iso.
  intros x y f; simpl.
  pose proof (`2 (cmp_left _ _ _ Q) x y f) as HQ; simpl in HQ.
  pose proof (`2 (cmp_left _ _ _ P) x y f) as HP; simpl in HP.
  rewrite HQ.
  rewrite !fmap_comp.
  rewrite HP.
  rewrite !comp_assoc.
  reflexivity.
Defined.

(* G M N a ≅ G' N a ≅ G'' a *)
Definition Comparison_compose_right_iso (a : A'') : G (M (N a)) ≅ G'' a.
Proof.
  unshelve refine (@Build_Isomorphism X (G (M (N a))) (G'' a)
                     (to (beQ a) ∘ to (beP (N a)))
                     (from (beP (N a)) ∘ from (beQ a)) _ _).
  - rewrite <- !comp_assoc.
    rewrite (comp_assoc (to (beP (N a)))).
    rewrite iso_to_from, id_left.
    apply iso_to_from.
  - rewrite <- !comp_assoc.
    rewrite (comp_assoc (from (beQ a))).
    rewrite iso_from_to, id_left.
    apply iso_from_to.
Defined.

Definition Comparison_compose_right : G ◯ (M ◯ N) ≈ G''.
Proof.
  exists Comparison_compose_right_iso.
  intros a b f; simpl.
  pose proof (`2 (cmp_right _ _ _ P) _ _ (fmap[N] f)) as HP; simpl in HP.
  pose proof (`2 (cmp_right _ _ _ Q) a b f) as HQ; simpl in HQ.
  rewrite HP, HQ.
  rewrite !comp_assoc.
  reflexivity.
Defined.

Lemma Comparison_compose_coherence (x : X) :
  fmap[G] (to (`1 Comparison_compose_left x))
    ∘ from (`1 Comparison_compose_right (F'' x))
    ≈ transform[mh_transform (to (iso_compose θ1 θ2))] x.
Proof.
  simpl.
  pose proof (`2 (cmp_right _ _ _ P) _ _ (to (alQ x))) as HP; simpl in HP.
  transitivity ((fmap[G] (to (alP x)) ∘ from (beP (F' x)))
                  ∘ (fmap[G'] (to (alQ x)) ∘ from (beQ (F'' x)))).
  - rewrite fmap_comp.
    rewrite HP.
    rewrite <- !comp_assoc.
    apply compose_respects; [ reflexivity | ].
    apply compose_respects; [ reflexivity | ].
    apply compose_respects; [ reflexivity | ].
    rewrite comp_assoc, iso_to_from, id_left.
    reflexivity.
  - apply compose_respects;
      [ exact (cmp_monad _ _ _ P x) | exact (cmp_monad _ _ _ Q x) ].
Qed.

Definition Comparison_compose : Comparison Adj Adj'' (iso_compose θ1 θ2) :=
  {| cmp_functor := M ◯ N;
     cmp_left := Comparison_compose_left;
     cmp_right := Comparison_compose_right;
     cmp_monad := Comparison_compose_coherence |}.

Example Comparison_compose_functor :
  cmp_functor _ _ _ Comparison_compose = M ◯ N := eq_refl.

End Compose.

(* ------------------------------------------------------------------------ *)
(** ** The Kleisli functor of a morphism of monads *)

Section KleisliFunctor.

Context {X : Category} {T T' : X ⟶ X} {M : @Monad X T} {M' : @Monad X T'}.
Context (θ : MonadHom M M').

Local Abbreviation th x := (transform[mh_transform θ] x).

Lemma mh_Kleisli_comp {x y z : X} (f : y ~> T z) (g : x ~> T y) :
  th z ∘ (join ∘ fmap[T] f ∘ g)
    ≈ (join ∘ fmap[T'] (th z ∘ f)) ∘ (th y ∘ g).
Proof.
  rewrite !comp_assoc.
  rewrite (mh_join_nat θ z).
  rewrite fmap_comp.
  rewrite <- !comp_assoc.
  apply compose_respects; [ reflexivity | ].
  apply compose_respects; [ reflexivity | ].
  rewrite !comp_assoc.
  apply compose_respects; [ | reflexivity ].
  symmetry. apply (naturality (mh_transform θ)).
Qed.

Definition mh_Kleisli : @Kleisli X T M ⟶ @Kleisli X T' M'.
Proof using θ.
  unshelve refine
    (@Build_Functor (@Kleisli X T M) (@Kleisli X T' M')
       (fun x => x) (fun x y f => th y ∘ f) _ _ _).
  - intros x y f g E; simpl.
    apply compose_respects; [ reflexivity | exact E ].
  - intros x; simpl. apply (mh_ret θ).
  - intros x y z f g; simpl. apply mh_Kleisli_comp.
Defined.

Example mh_Kleisli_obj (x : X) : fobj[mh_Kleisli] x = x := eq_refl.

Example mh_Kleisli_map (x y : X) (f : x ~{@Kleisli X T M}~> y) :
  fmap[mh_Kleisli] f = th y ∘ f := eq_refl.

End KleisliFunctor.

(* ------------------------------------------------------------------------ *)
(** ** The Kleisli resolution defines T *)

Section KleisliMonad.

Universes m1 m2.

Context {X : Category} (T : X ⟶ X) `{H : @Monad X T}.

Local Abbreviation TK := (Adjunction_Induced_Monad (@Kleisli_Adjunction X T H)).

Definition Kleisli_Monad_to : MonadHom TK H.
Proof.
  unshelve refine
    {| mh_transform :=
         Build_Transform' (F:=@Kleisli_Forget X T H ◯ @Kleisli_Free X T H)
           (G:=T) (fun x => id) _ |}.
  - intros x y f; simpl.
    rewrite id_left, id_right.
    rewrite fmap_comp, comp_assoc, join_fmap_ret, id_left.
    reflexivity.
  - intros x; simpl. apply id_left.
  - intros x; simpl.
    rewrite id_left, fmap_id, id_right.
    rewrite id_left, id_right, join_fmap_ret, id_right.
    reflexivity.
Defined.

Definition Kleisli_Monad_from : MonadHom H TK.
Proof.
  unshelve refine
    {| mh_transform :=
         Build_Transform' (F:=T)
           (G:=@Kleisli_Forget X T H ◯ @Kleisli_Free X T H) (fun x => id) _ |}.
  - intros x y f; simpl.
    rewrite id_left, id_right.
    rewrite fmap_comp, comp_assoc, join_fmap_ret, id_left.
    reflexivity.
  - intros x; simpl. apply id_left.
  - intros x; simpl.
    repeat (rewrite fmap_id || rewrite id_left || rewrite id_right).
    reflexivity.
Defined.

Definition Kleisli_Monad_iso :
  @Isomorphism (Monads@{_ _ m1 m2} X)
    (@Kleisli_Forget X T H ◯ @Kleisli_Free X T H; TK) (T; H).
Proof.
  unshelve refine (@Build_Isomorphism (Monads@{_ _ m1 m2} X)
                     (@Kleisli_Forget X T H ◯ @Kleisli_Free X T H; TK) (T; H)
                     Kleisli_Monad_to Kleisli_Monad_from _ _).
  - intros x; simpl. apply id_left.
  - intros x; simpl. apply id_left.
Defined.

Example Kleisli_Monad_iso_to (x : X) :
  transform[mh_transform (to Kleisli_Monad_iso)] x = id := eq_refl.

Example Kleisli_Monad_iso_from (x : X) :
  transform[mh_transform (from Kleisli_Monad_iso)] x = id := eq_refl.

End KleisliMonad.

(* ------------------------------------------------------------------------ *)
(** ** Changing the monad of a Kleisli resolution along an isomorphism *)

Section KleisliChange.

Universes m1 m2.

Context {X : Category} {T T' : X ⟶ X} {M : @Monad X T} {M' : @Monad X T'}.
Context (ι : @Isomorphism (Monads@{_ _ m1 m2} X) (T; M) (T'; M')).

Local Abbreviation th x := (transform[mh_transform (to ι)] x).
Local Abbreviation ps x := (transform[mh_transform (from ι)] x).

Definition Kleisli_change_left :
  mh_Kleisli (to ι) ◯ @Kleisli_Free X T M ≈ @Kleisli_Free X T' M'.
Proof.
  exists (fun x => iso_id).
  intros x y f.
  transitivity (fmap[@Kleisli_Free X T' M'] f).
  - simpl.
    rewrite comp_assoc, (mh_ret (to ι)).
    reflexivity.
  - symmetry.
    transitivity (@id (@Kleisli X T' M') y ∘ fmap[@Kleisli_Free X T' M'] f).
    + apply (@id_right (@Kleisli X T' M')).
    + apply (@id_left (@Kleisli X T' M')).
Defined.

Definition Kleisli_change_right_iso (x : X) :
  fobj[@Kleisli_Forget X T' M' ◯ mh_Kleisli (to ι)] x
    ≅ fobj[@Kleisli_Forget X T M] x :=
  @Build_Isomorphism X (T' x) (T x) (ps x) (th x)
    (Monads_iso_from_to ι x) (Monads_iso_to_from ι x).

Definition Kleisli_change_right :
  @Kleisli_Forget X T' M' ◯ mh_Kleisli (to ι) ≈ @Kleisli_Forget X T M.
Proof.
  exists Kleisli_change_right_iso.
  intros x y f; simpl.
  symmetry.
  rewrite comp_assoc_sym.
  rewrite (mh_Kleisli_comp (to ι) f (ps x)).
  rewrite (Monads_iso_to_from ι x).
  apply id_right.
Defined.

Lemma Kleisli_change_coherence (x : X) :
  fmap[@Kleisli_Forget X T' M'] (to (`1 Kleisli_change_left x))
    ∘ from (`1 Kleisli_change_right (@Kleisli_Free X T M x))
    ≈ transform[mh_transform
                  (to (iso_compose (iso_sym (Kleisli_Monad_iso T' (H:=M')))
                         (iso_compose ι (Kleisli_Monad_iso T (H:=M)))))] x.
Proof.
  simpl.
  rewrite join_fmap_ret, id_left, id_left, id_right.
  reflexivity.
Qed.

Definition Kleisli_change :
  Comparison (@Kleisli_Adjunction X T' M') (@Kleisli_Adjunction X T M)
    (iso_compose (iso_sym (Kleisli_Monad_iso T' (H:=M')))
       (iso_compose ι (Kleisli_Monad_iso T (H:=M)))) :=
  {| cmp_functor := mh_Kleisli (to ι);
     cmp_left := Kleisli_change_left;
     cmp_right := Kleisli_change_right;
     cmp_monad := Kleisli_change_coherence |}.

End KleisliChange.

(* ------------------------------------------------------------------------ *)
(** ** #475's L as a comparison *)

Section KleisliL.

Universes m1 m2.

Context {X A : Category} {F : X ⟶ A} {G : A ⟶ X} (Adj : F ⊣ G).

Local Abbreviation T := (Adjunction_Induced_Monad Adj).

Definition Kleisli_L_theta :
  @Isomorphism (Monads@{_ _ m1 m2} X)
    (@Kleisli_Forget X (G ◯ F) T ◯ @Kleisli_Free X (G ◯ F) T;
     Adjunction_Induced_Monad (@Kleisli_Adjunction X (G ◯ F) T))
    (G ◯ F; T) :=
  Kleisli_Monad_iso (G ◯ F) (H:=T).

Lemma Kleisli_Comparison_coherence (x : X) :
  fmap[G] (to (`1 (Kleisli_Comparison_Free Adj) x))
    ∘ from (`1 (Kleisli_Comparison_Forget Adj) (@Kleisli_Free X (G ◯ F) T x))
    ≈ transform[mh_transform (to Kleisli_L_theta)] x.
Proof.
  simpl.
  transitivity (fmap[G] (@id A (F x))); [ apply id_right | apply fmap_id ].
Qed.

Definition Kleisli_Comparison_Comparison :
  Comparison Adj (@Kleisli_Adjunction X (G ◯ F) T) Kleisli_L_theta :=
  {| cmp_functor := Kleisli_Comparison Adj;
     cmp_left := Kleisli_Comparison_Free Adj;
     cmp_right := Kleisli_Comparison_Forget Adj;
     cmp_monad := Kleisli_Comparison_coherence |}.

End KleisliL.

(* ------------------------------------------------------------------------ *)
(** ** Comparisons out of a Kleisli resolution are unique *)

Section KleisliUnique.

Universes m1 m2.

Context {X : Category} (T : X ⟶ X) `{H : @Monad X T}.
Context {A : Category} {F : X ⟶ A} {G : A ⟶ X} (Adj : F ⊣ G).
Context (θ : @Isomorphism (Monads@{_ _ m1 m2} X)
               (@Kleisli_Forget X T H ◯ @Kleisli_Free X T H;
                Adjunction_Induced_Monad (@Kleisli_Adjunction X T H))
               (G ◯ F; Adjunction_Induced_Monad Adj)).

Local Abbreviation KlAdj := (@Kleisli_Adjunction X T H).
Local Abbreviation th x := (transform[mh_transform (to θ)] x).

Section OneComparison.

Context (P : Comparison Adj KlAdj θ).

Local Abbreviation M := (cmp_functor _ _ _ P).
Local Abbreviation al x := (`1 (cmp_left _ _ _ P) x).
Local Abbreviation be a := (`1 (cmp_right _ _ _ P) a).

(* The coherence, solved for β⁻¹: β⁻¹ is G α⁻¹ θ. *)
Lemma Kleisli_cmp_from_be (x : X) : from (be x) ≈ fmap[G] (from (al x)) ∘ th x.
Proof.
  rewrite <- (cmp_monad _ _ _ P x).
  rewrite comp_assoc, <- fmap_comp, iso_from_to, fmap_id, id_left.
  reflexivity.
Qed.

(* Riehl's (ii) at a Kleisli arrow f: M f is the transpose of θ f, read
   through α. *)
Lemma Kleisli_cmp_fmap (x y : X) (f : x ~{@Kleisli X T H}~> y) :
  fmap[M] f ≈ from (al y) ∘ from (@adj _ _ _ _ Adj x (F y)) (th y ∘ f)
                ∘ to (al x).
Proof.
  pose proof (Comparison_transpose Adj KlAdj θ P x y f) as Ht.
  change (fmap[M] f ∘ from (al x)
            ≈ from (@adj _ _ _ _ Adj x (M y)) (from (be y) ∘ f)) in Ht.
  transitivity (fmap[M] f ∘ from (al x) ∘ to (al x)).
  { rewrite <- comp_assoc, iso_from_to, id_right. reflexivity. }
  rewrite Ht.
  apply compose_respects; [ | reflexivity ].
  transitivity (from (@adj _ _ _ _ Adj x (M y))
                  (fmap[G] (from (al y)) ∘ (th y ∘ f))).
  { apply from_adj_respects.
    rewrite (Kleisli_cmp_from_be y).
    apply comp_assoc_sym. }
  apply (@from_adj_nat_r _ _ _ _ Adj).
Qed.

End OneComparison.

Definition Kleisli_cmp_iso (P Q : Comparison Adj KlAdj θ) (x : X) :
  cmp_functor _ _ _ P x ≅ cmp_functor _ _ _ Q x :=
  iso_compose (iso_sym (`1 (cmp_left _ _ _ Q) x)) (`1 (cmp_left _ _ _ P) x).

Theorem Kleisli_cmp_unique (P Q : Comparison Adj KlAdj θ) :
  cmp_functor _ _ _ P ≈ cmp_functor _ _ _ Q.
Proof.
  exists (Kleisli_cmp_iso P Q).
  intros x y f; simpl.
  rewrite (Kleisli_cmp_fmap P x y f), (Kleisli_cmp_fmap Q x y f).
  rewrite <- !comp_assoc.
  apply compose_respects; [ reflexivity | ].
  rewrite (comp_assoc (to (`1 (cmp_left _ _ _ Q) y))), iso_to_from, id_left.
  apply compose_respects; [ reflexivity | ].
  rewrite (comp_assoc (to (`1 (cmp_left _ _ _ Q) x))), iso_to_from, id_left.
  reflexivity.
Qed.

(* The isomorphism commutes with the left triangles ... *)
Lemma Kleisli_cmp_iso_left (P Q : Comparison Adj KlAdj θ) (x : X) :
  to (`1 (cmp_left _ _ _ Q) x) ∘ to (Kleisli_cmp_iso P Q x)
    ≈ to (`1 (cmp_left _ _ _ P) x).
Proof.
  simpl.
  rewrite comp_assoc, iso_to_from, id_left.
  reflexivity.
Qed.

(* ... and is the only family of arrows that does: every object of the
   Kleisli category is free, so naturality is not needed. *)
Theorem Kleisli_cmp_unique_cell (P Q : Comparison Adj KlAdj θ)
  (k : ∀ x : X, cmp_functor _ _ _ P x ~> cmp_functor _ _ _ Q x)
  (Hl : ∀ x : X, to (`1 (cmp_left _ _ _ Q) x) ∘ k x
                   ≈ to (`1 (cmp_left _ _ _ P) x))
  (x : X) : k x ≈ to (Kleisli_cmp_iso P Q x).
Proof.
  simpl.
  rewrite <- (Hl x).
  rewrite comp_assoc, iso_from_to, id_left.
  reflexivity.
Qed.

End KleisliUnique.

(* ------------------------------------------------------------------------ *)
(** ** The category of resolutions of T *)

Section Resolutions.

Universes m1 m2.

Context {X : Category} (T : X ⟶ X) `{H : @Monad X T}.

(* An adjunction defining T: Mac Lane's object, with "defines" read as
   data, an isomorphism of its monad with T in [Monads X]. *)
Record Resolution : Type := {
  res_cat : Category;
  res_left : X ⟶ res_cat;
  res_right : res_cat ⟶ X;
  res_adj : res_left ⊣ res_right;
  res_iso : @Isomorphism (Monads@{_ _ m1 m2} X)
              (res_right ◯ res_left; Adjunction_Induced_Monad res_adj) (T; H)
}.

(* An arrow R ~> S is a comparison of R to S over the identification of
   their monads that the two isomorphisms with T induce. *)
Definition Res_hom (R S : Resolution) : Type :=
  Comparison (res_adj S) (res_adj R)
    (iso_compose (iso_sym (res_iso S)) (res_iso R)).

(* Two arrows are ≈ when their functors are, as in [Cat]. *)
Definition Res_homset (R S : Resolution) : Setoid (Res_hom R S).
Proof.
  unshelve refine {| equiv := fun P Q : Res_hom R S =>
                     @equiv _ (@Functor_Setoid _ _)
                       (cmp_functor _ _ _ P) (cmp_functor _ _ _ Q) |}.
  constructor.
  - intros P. reflexivity.
  - intros P Q E. symmetry. exact E.
  - intros P Q U E1 E2. transitivity (cmp_functor _ _ _ Q); assumption.
Defined.

Lemma Res_id_theta (R : Resolution) :
  to (@iso_id (Monads@{_ _ m1 m2} X)
        (res_right R ◯ res_left R; Adjunction_Induced_Monad (res_adj R)))
    ≈ to (iso_compose (iso_sym (res_iso R)) (res_iso R)).
Proof.
  intros x; simpl.
  symmetry. exact (Monads_iso_from_to (res_iso R) x).
Qed.

Definition Res_id (R : Resolution) : Res_hom R R :=
  Comparison_transport (res_adj R) (res_adj R) _ _ (Res_id_theta R)
    (Comparison_id (res_adj R)).

Lemma Res_compose_theta (R S U : Resolution) :
  to (iso_compose (iso_compose (iso_sym (res_iso U)) (res_iso S))
                  (iso_compose (iso_sym (res_iso S)) (res_iso R)))
    ≈ to (iso_compose (iso_sym (res_iso U)) (res_iso R)).
Proof.
  intros x; simpl.
  rewrite <- !comp_assoc.
  apply compose_respects; [ reflexivity | ].
  rewrite comp_assoc, (Monads_iso_to_from (res_iso S) x), id_left.
  reflexivity.
Qed.

Definition Res_compose {R S U : Resolution}
  (P : Res_hom S U) (Q : Res_hom R S) : Res_hom R U :=
  Comparison_transport (res_adj U) (res_adj R) _ _ (Res_compose_theta R S U)
    (Comparison_compose (res_adj U) (res_adj S) (res_adj R) _ _ P Q).

(* Mac Lane's category of the adjunctions defining T, written Res T in
   issue #476 and Adj_T by Riehl. *)
Definition Resolutions : Category.
Proof using H.
  unshelve refine {| obj := Resolution;
                     hom := Res_hom;
                     homset := Res_homset;
                     id := Res_id;
                     compose := @Res_compose |}.
  - intros R S U P P' EP Q Q' EQ.
    exact (Compose_respects _ _ EP _ _ EQ).
  - intros R S P. exact (fun_equiv_id_left _).
  - intros R S P. exact (fun_equiv_id_right _).
  - intros R S U V P Q W. exact (fun_equiv_comp_assoc _ _ _).
  - intros R S U V P Q W. symmetry. exact (fun_equiv_comp_assoc _ _ _).
Defined.

Example Res_id_functor (R : Resolution) :
  cmp_functor _ _ _ (@id Resolutions R) = Id[res_cat R] := eq_refl.

Example Res_compose_functor {R S U : Resolution}
  (P : S ~{Resolutions}~> U) (Q : R ~{Resolutions}~> S) :
  cmp_functor _ _ _ (P ∘[Resolutions] Q)
    = cmp_functor _ _ _ P ◯ cmp_functor _ _ _ Q := eq_refl.

(* Mac Lane's arrows are "maps of adjunctions (§IV.7) which are the
   identity on X": #482's [Comparison_map]. *)
Definition Res_map {R S : Resolution} (P : Res_hom R S) :
  WeakMapOfAdjunctions (res_adj R) (res_adj S) :=
  Comparison_map (res_adj S) (res_adj R) _ P.

Example Res_map_K {R S : Resolution} (P : Res_hom R S) :
  wsq_K (wmap_squares _ _ (Res_map P)) = cmp_functor _ _ _ P := eq_refl.

Example Res_map_L {R S : Resolution} (P : Res_hom R S) :
  wsq_L (wmap_squares _ _ (Res_map P)) = Id[X] := eq_refl.

(* Forgetting a resolution to its category, and a comparison to its
   functor, is faithful by conversion. *)
Definition Res_Forget : Resolutions ⟶ Cat.
Proof using H.
  unshelve refine (@Build_Functor Resolutions Cat
                     (fun R => res_cat R) (fun R S P => cmp_functor _ _ _ P)
                     _ _ _).
  - intros R S P Q E. exact E.
  - intros R. reflexivity.
  - intros R S U P Q. reflexivity.
Defined.

Definition Res_Forget_Faithful : Faithful Res_Forget.
Proof using H. constructor. intros R S P Q E. exact E. Defined.

(* ------------------------------------------------------------------------ *)
(** *** The Eilenberg–Moore resolution is terminal *)

Definition EM_Resolution : Resolution :=
  {| res_cat := EilenbergMoore T;
     res_left := EM_Free T;
     res_right := EM_Forget T;
     res_adj := EM_Adjunction T;
     res_iso := EM_Monad_iso T |}.

Definition Res_Terminal : @Terminal Resolutions :=
  @Build_Terminal Resolutions EM_Resolution
    (fun R => EM_terminal T (res_adj R) (res_iso R))
    (fun R P Q => EM_terminal_unique T (res_adj R) (res_iso R) P Q).

(* ------------------------------------------------------------------------ *)
(** *** The Kleisli resolution is initial *)

Definition Kleisli_Resolution : Resolution :=
  {| res_cat := @Kleisli X T H;
     res_left := @Kleisli_Free X T H;
     res_right := @Kleisli_Forget X T H;
     res_adj := @Kleisli_Adjunction X T H;
     res_iso := Kleisli_Monad_iso T |}.

Lemma Kleisli_arrow_theta (R : Resolution) :
  to (iso_compose (Kleisli_L_theta (res_adj R))
        (iso_compose (iso_sym (Kleisli_L_theta (res_adj R)))
           (iso_compose (iso_sym (res_iso R)) (Kleisli_Monad_iso T))))
    ≈ to (iso_compose (iso_sym (res_iso R)) (Kleisli_Monad_iso T)).
Proof.
  intros x; simpl.
  rewrite !id_left.
  reflexivity.
Qed.

(* L after the Kleisli functor of θ⁻¹ : T ⇝ G F, Riehl's J at R. *)
Definition Kleisli_arrow (R : Resolution) : Res_hom Kleisli_Resolution R :=
  Comparison_transport (res_adj R) (@Kleisli_Adjunction X T H) _ _
    (Kleisli_arrow_theta R)
    (Comparison_compose (res_adj R)
       (@Kleisli_Adjunction X _ (Adjunction_Induced_Monad (res_adj R)))
       (@Kleisli_Adjunction X T H) _ _
       (Kleisli_Comparison_Comparison (res_adj R))
       (Kleisli_change (iso_sym (res_iso R)))).

Definition Res_Initial : @Initial Resolutions :=
  @Build_Terminal (Resolutions^op) Kleisli_Resolution
    (fun R => Kleisli_arrow R)
    (fun R P Q => Kleisli_cmp_unique T (res_adj R) _ P Q).

Example Kleisli_arrow_obj (R : Resolution) (x : X) :
  fobj[cmp_functor _ _ _ (Kleisli_arrow R)] x = res_left R x := eq_refl.

Example Kleisli_arrow_map (R : Resolution) (x y : X)
  (f : x ~{@Kleisli X T H}~> y) :
  fmap[cmp_functor _ _ _ (Kleisli_arrow R)] f
    = from (@adj _ _ _ _ (res_adj R) x (res_left R y))
        (transform[mh_transform (from (res_iso R))] y ∘ f) := eq_refl.

Lemma Kleisli_arrow_map_counit (R : Resolution) (x y : X)
  (f : x ~{@Kleisli X T H}~> y) :
  fmap[cmp_functor _ _ _ (Kleisli_arrow R)] f
    ≈ @counit _ _ _ _ (res_adj R) (res_left R y)
        ∘ fmap[res_left R] (transform[mh_transform (from (res_iso R))] y ∘ f).
Proof. exact (from_adj_counit (H:=res_adj R) _). Qed.

(* ------------------------------------------------------------------------ *)
(** *** #475's Kleisli_EM is the arrow from the initial to the terminal *)

Definition Kleisli_EM_left :
  @Kleisli_EM X T H ◯ @Kleisli_Free X T H ≈ EM_Free T.
Proof.
  exists (fun x => iso_id).
  intros x y f; simpl.
  rewrite id_left, id_right.
  rewrite fmap_comp, comp_assoc, join_fmap_ret, id_left.
  reflexivity.
Defined.

Definition Kleisli_EM_right :
  EM_Forget T ◯ @Kleisli_EM X T H ≈ @Kleisli_Forget X T H.
Proof.
  exists (fun x => iso_id).
  intros x y f; simpl.
  rewrite id_left, id_right.
  reflexivity.
Defined.

Lemma Kleisli_EM_coherence (x : X) :
  fmap[EM_Forget T] (to (`1 Kleisli_EM_left x))
    ∘ from (`1 Kleisli_EM_right (@Kleisli_Free X T H x))
    ≈ transform[mh_transform
                  (to (iso_compose (iso_sym (res_iso EM_Resolution))
                         (res_iso Kleisli_Resolution)))] x.
Proof. simpl. reflexivity. Qed.

Definition Kleisli_EM_arrow : Res_hom Kleisli_Resolution EM_Resolution :=
  {| cmp_functor := @Kleisli_EM X T H;
     cmp_left := Kleisli_EM_left;
     cmp_right := Kleisli_EM_right;
     cmp_monad := Kleisli_EM_coherence |}.

(* Riehl, after Proposition 5.2.13: the only comparison from the Kleisli
   resolution to the Eilenberg–Moore one is K = [Kleisli_EM]. *)
Theorem Kleisli_EM_unique (P : Res_hom Kleisli_Resolution EM_Resolution) :
  cmp_functor _ _ _ P ≈ @Kleisli_EM X T H.
Proof.
  exact (EM_terminal_unique T (@Kleisli_Adjunction X T H) (Kleisli_Monad_iso T)
           P Kleisli_EM_arrow).
Qed.

(* Mac Lane's display X_T --L--> A --K--> X^T: through any resolution R
   the two mediating comparisons compose to [Kleisli_EM]. *)
Theorem Resolutions_KL (R : Resolution) :
  cmp_functor _ _ _
    (@Res_compose Kleisli_Resolution R EM_Resolution
       (EM_terminal T (res_adj R) (res_iso R)) (Kleisli_arrow R))
    ≈ @Kleisli_EM X T H.
Proof. apply Kleisli_EM_unique. Qed.

(* Theorem 3 in ONE category: [RT] is bound once. *)
Definition Resolutions_extremes :
  let RT := Resolutions in @Initial RT * @Terminal RT :=
  (Res_Initial, Res_Terminal).

End Resolutions.


(* ------------------------------------------------------------------------ *)
(** ** Riehl's mediating functors J and K, at an adjunction whose monad is T *)

Section Riehl.

Universes m1 m2.

Context {X A : Category} {F : X ⟶ A} {G : A ⟶ X} (Adj : F ⊣ G).

Local Abbreviation T := (Adjunction_Induced_Monad Adj).

(* F ⊣ G as a resolution of the monad it induces, identified by iso_id. *)
Definition Adj_Resolution : Resolution (G ◯ F) (H:=T) :=
  {| res_cat := A;
     res_left := F;
     res_right := G;
     res_adj := Adj;
     res_iso := @iso_id (Monads@{_ _ m1 m2} X) (G ◯ F; T) |}.

Lemma Riehl_J_theta :
  to (Kleisli_L_theta Adj)
    ≈ to (iso_compose (iso_sym (res_iso _ Adj_Resolution))
            (res_iso _ (Kleisli_Resolution (G ◯ F) (H:=T)))).
Proof. intros x; simpl. symmetry. apply id_left. Qed.

(* J X = F X and J f = ε_{F Y} ∘ F f: #475's L. *)
Definition Riehl_J :
  Res_hom (G ◯ F) (H:=T) (Kleisli_Resolution (G ◯ F) (H:=T)) Adj_Resolution :=
  Comparison_transport Adj (@Kleisli_Adjunction X (G ◯ F) T) _ _ Riehl_J_theta
    (Kleisli_Comparison_Comparison Adj).

Example Riehl_J_functor : cmp_functor _ _ _ Riehl_J = Kleisli_Comparison Adj
  := eq_refl.

Example Riehl_J_obj (x : X) : fobj[cmp_functor _ _ _ Riehl_J] x = F x
  := eq_refl.

Lemma Riehl_J_map (x y : X) (f : x ~{@Kleisli X (G ◯ F) T}~> y) :
  fmap[cmp_functor _ _ _ Riehl_J] f ≈ @counit _ _ _ _ Adj (F y) ∘ fmap[F] f.
Proof. exact (Kleisli_Comparison_map_counit Adj x y f). Qed.

Lemma Riehl_K_theta :
  to (EM_Comparison_theta Adj)
    ≈ to (iso_compose (iso_sym (res_iso _ (EM_Resolution (G ◯ F) (H:=T))))
            (res_iso _ Adj_Resolution)).
Proof. intros x; simpl. symmetry. apply id_left. Qed.

(* K D = (U D, U ε_D) and K f = U f: Monad/Comparison.v's EM_Comparison. *)
Definition Riehl_K :
  Res_hom (G ◯ F) (H:=T) Adj_Resolution (EM_Resolution (G ◯ F) (H:=T)) :=
  Comparison_transport (@EM_Adjunction X (G ◯ F) T) Adj _ _ Riehl_K_theta
    (EM_Comparison_Comparison Adj).

Example Riehl_K_functor : cmp_functor _ _ _ Riehl_K = EM_Comparison Adj
  := eq_refl.

Example Riehl_K_obj (a : A) :
  `1 (fobj[cmp_functor _ _ _ Riehl_K] a) = G a := eq_refl.

Example Riehl_K_alg (a : A) :
  t_alg[`2 (fobj[cmp_functor _ _ _ Riehl_K] a)]
    = fmap[G] (@counit _ _ _ _ Adj a) := eq_refl.

Example Riehl_K_map (a b : A) (f : a ~> b) :
  t_alg_hom[fmap[cmp_functor _ _ _ Riehl_K] f] = fmap[G] f := eq_refl.

(* The arrows of Theorem 3 at this resolution are J and K. *)
Theorem Riehl_J_unique :
  cmp_functor _ _ _ (Kleisli_arrow (G ◯ F) (H:=T) Adj_Resolution)
    ≈ Kleisli_Comparison Adj.
Proof. exact (Kleisli_cmp_unique (G ◯ F) Adj _ _ Riehl_J). Qed.

Theorem Riehl_K_unique :
  cmp_functor _ _ _ (EM_terminal (G ◯ F) (H:=T) Adj (res_iso _ Adj_Resolution))
    ≈ EM_Comparison Adj.
Proof. exact (EM_terminal_unique (G ◯ F) Adj _ _ Riehl_K). Qed.

(* K L is the canonical embedding of the Kleisli category in the
   Eilenberg–Moore category. *)
Theorem Riehl_KJ :
  EM_Comparison Adj ◯ Kleisli_Comparison Adj ≈ @Kleisli_EM X (G ◯ F) T.
Proof.
  exact (Kleisli_EM_unique (G ◯ F) (Res_compose _ Riehl_K Riehl_J)).
Qed.

End Riehl.

(* ------------------------------------------------------------------------ *)
(** ** A morphism of monads with invertible components is an isomorphism *)

Section MonadHomInverse.

Universes m1 m2.

Context {C : Category} {T T' : C ⟶ C} {M : @Monad C T} {M' : @Monad C T'}.
Context (θ : MonadHom M M') (ψ : ∀ x : C, T' x ~> T x).
Context (Hl : ∀ x : C, transform[mh_transform θ] x ∘ ψ x ≈ id).
Context (Hr : ∀ x : C, ψ x ∘ transform[mh_transform θ] x ≈ id).

Local Abbreviation th x := (transform[mh_transform θ] x).

Lemma mh_inverse_natural {x y : C} (f : x ~> y) :
  fmap[T] f ∘ ψ x ≈ ψ y ∘ fmap[T'] f.
Proof using Hl Hr.
  transitivity (ψ y ∘ th y ∘ fmap[T] f ∘ ψ x).
  { rewrite (Hr y), id_left. reflexivity. }
  rewrite <- (comp_assoc (ψ y)).
  rewrite <- (naturality (mh_transform θ) _ _ f).
  rewrite <- !comp_assoc, (Hl x), id_right.
  reflexivity.
Qed.

Definition mh_inverse : MonadHom M' M.
Proof using Hl Hr.
  unshelve refine {| mh_transform := Build_Transform' (F:=T') (G:=T) ψ _ |}.
  - intros x y f. exact (mh_inverse_natural f).
  - intros x; simpl.
    rewrite <- (mh_ret θ (x:=x)).
    rewrite comp_assoc, (Hr x), id_left.
    reflexivity.
  - intros x; simpl.
    rewrite <- (mh_inverse_natural (ψ x)).
    transitivity (ψ x ∘ (@join C T' M' x ∘ (th (T' x) ∘ fmap[T] (th x)))
                    ∘ (fmap[T] (ψ x) ∘ ψ (T' x))).
    + rewrite <- !comp_assoc.
      apply compose_respects; [ reflexivity | ].
      symmetry.
      rewrite (comp_assoc (fmap[T] (th x))), <- fmap_comp, (Hl x).
      rewrite fmap_id, id_left, (Hl (T' x)).
      apply id_right.
    + apply compose_respects; [ | reflexivity ].
      rewrite <- (mh_join θ (x:=x)).
      rewrite comp_assoc, (Hr x), id_left.
      reflexivity.
Defined.

Definition mh_inverse_iso :
  @Isomorphism (Monads@{_ _ m1 m2} C) (T; M) (T'; M').
Proof using Hl Hr.
  unshelve refine (@Build_Isomorphism (Monads@{_ _ m1 m2} C) (T; M) (T'; M')
                     θ mh_inverse _ _).
  - intros x; simpl. exact (Hl x).
  - intros x; simpl. exact (Hr x).
Defined.

Example mh_inverse_iso_to : to mh_inverse_iso = θ := eq_refl.

Example mh_inverse_iso_from (x : C) :
  transform[mh_transform (from mh_inverse_iso)] x = ψ x := eq_refl.

End MonadHomInverse.

(* ------------------------------------------------------------------------ *)
(** ** Exercise 5: composing with an adjunction defining the identity monad *)

Section Exercise5.

Universes n1 n2.

Context {B : Category}.
Context {A : Category} {L : B ⟶ A} {R : A ⟶ B} (Adj2 : L ⊣ R).
Context (ι : @Isomorphism (Monads@{_ _ n1 n2} B)
               (R ◯ L; Adjunction_Induced_Monad Adj2) (Id[B]; IdMonad B)).

(* ι's components, with their objects written R (L b) and b. *)
Definition Compose_iota (b : B) : R (L b) ~> b :=
  transform[mh_transform (to ι)] b.

Definition Compose_iota_inv (b : B) : b ~> R (L b) :=
  transform[mh_transform (from ι)] b.

Local Abbreviation io b := (Compose_iota b).
Local Abbreviation io' b := (Compose_iota_inv b).

(* ι's multiplication law, μ' = R ε' L against the identity's id. *)
Lemma Compose_iota_join (b : B) :
  io b ∘ fmap[R] (@counit _ _ _ _ Adj2 (L b))
    ≈ io b ∘ fmap[R] (fmap[L] (io b)).
Proof.
  etransitivity; [ exact (mh_join (to ι) (x:=b)) | ].
  apply id_left.
Qed.

Lemma Compose_iota_natural {b c : B} (h : b ~> c) :
  io c ∘ fmap[R] (fmap[L] h) ≈ h ∘ io b.
Proof. symmetry. exact (naturality (mh_transform (to ι)) _ _ h). Qed.

Section WithFirst.

Universes m1 m2.

Context {X : Category} {F : X ⟶ B} {G : B ⟶ X} (Adj1 : F ⊣ G).

Lemma Compose_Monad_natural {x y : X} (f : x ~> y) :
  fmap[G ◯ F] f ∘ fmap[G] (io (F x))
    ≈ fmap[G] (io (F y)) ∘ fmap[(G ◯ R) ◯ (L ◯ F)] f.
Proof.
  simpl.
  rewrite <- !fmap_comp.
  apply fmap_respects.
  symmetry. apply Compose_iota_natural.
Qed.

Lemma Compose_Monad_ret (x : X) :
  fmap[G] (io (F x)) ∘ @unit _ _ _ _ (Adjunction_Compose Adj1 Adj2) x
    ≈ @unit _ _ _ _ Adj1 x.
Proof.
  rewrite (Adjunction_Compose_unit Adj1 Adj2).
  rewrite comp_assoc, <- fmap_comp.
  transitivity (fmap[G] (@id B (F x)) ∘ @unit _ _ _ _ Adj1 x).
  - apply compose_respects; [ | reflexivity ].
    apply fmap_respects.
    exact (mh_ret (to ι) (x:=F x)).
  - rewrite fmap_id. apply id_left.
Qed.

Lemma Compose_Monad_join (x : X) :
  fmap[G] (io (F x))
    ∘ fmap[G] (fmap[R] (@counit _ _ _ _ (Adjunction_Compose Adj1 Adj2)
                          (L (F x))))
    ≈ fmap[G] (@counit _ _ _ _ Adj1 (F x))
        ∘ (fmap[G] (io (F (G (F x))))
             ∘ fmap[G] (fmap[R] (fmap[L] (fmap[F] (fmap[G] (io (F x))))))).
Proof.
  rewrite (Adjunction_Compose_counit Adj1 Adj2).
  rewrite <- !fmap_comp.
  apply fmap_respects.
  transitivity (io (F x) ∘ fmap[R] (fmap[L] (io (F x)
                  ∘ @counit _ _ _ _ Adj1 (R (L (F x)))))).
  { rewrite (@fmap_comp _ _ R), comp_assoc, (Compose_iota_join (F x)).
    rewrite <- comp_assoc.
    apply compose_respects; [ reflexivity | ].
    rewrite <- fmap_comp.
    apply fmap_respects.
    change (fmap[L] (io (F x)) ∘ fmap[L] (@counit _ _ _ _ Adj1 (R (L (F x))))
              ≈ fmap[L] (io (F x) ∘ @counit _ _ _ _ Adj1 (R (L (F x))))).
    symmetry. apply fmap_comp. }
  transitivity (io (F x) ∘ fmap[R] (fmap[L] (@counit _ _ _ _ Adj1 (F x)
                  ∘ fmap[F] (fmap[G] (io (F x)))))).
  { apply compose_respects; [ reflexivity | ].
    apply fmap_respects. apply fmap_respects.
    symmetry. apply (adj_counit_natural Adj1). }
  etransitivity; [ apply Compose_iota_natural | ].
  etransitivity; [ apply comp_assoc_sym | ].
  apply compose_respects; [ reflexivity | ].
  symmetry. apply Compose_iota_natural.
Qed.

Definition Compose_Monad_to :
  MonadHom (Adjunction_Induced_Monad (Adjunction_Compose Adj1 Adj2))
    (Adjunction_Induced_Monad Adj1).
Proof using ι.
  unshelve refine
    {| mh_transform :=
         Build_Transform' (F:=(G ◯ R) ◯ (L ◯ F)) (G:=G ◯ F)
           (fun x => fmap[G] (io (F x))) _ |}.
  - intros x y f. apply Compose_Monad_natural.
  - intros x. apply Compose_Monad_ret.
  - intros x. apply Compose_Monad_join.
Defined.

Lemma Compose_Monad_to_from (x : X) :
  fmap[G] (io (F x)) ∘ fmap[G] (io' (F x)) ≈ id.
Proof.
  rewrite <- fmap_comp, (Monads_iso_to_from ι (F x)).
  apply fmap_id.
Qed.

Lemma Compose_Monad_from_to (x : X) :
  fmap[G] (io' (F x)) ∘ fmap[G] (io (F x)) ≈ id.
Proof.
  rewrite <- fmap_comp, (Monads_iso_from_to ι (F x)).
  apply fmap_id.
Qed.

(* "the composite adjunction X ⇀ A defines in X the same monad" *)
Definition Compose_Monad_iso :
  @Isomorphism (Monads@{_ _ m1 m2} X)
    ((G ◯ R) ◯ (L ◯ F);
     Adjunction_Induced_Monad (Adjunction_Compose Adj1 Adj2))
    (G ◯ F; Adjunction_Induced_Monad Adj1) :=
  mh_inverse_iso Compose_Monad_to (fun x => fmap[G] (io' (F x)))
    Compose_Monad_to_from Compose_Monad_from_to.

Example Compose_Monad_iso_to (x : X) :
  transform[mh_transform (to Compose_Monad_iso)] x = fmap[G] (io (F x))
  := eq_refl.

Example Compose_Monad_iso_from (x : X) :
  transform[mh_transform (from Compose_Monad_iso)] x = fmap[G] (io' (F x))
  := eq_refl.

End WithFirst.

End Exercise5.

(* Exercise 5 for a resolution of T: the composite is again one. *)

Section Exercise5Res.

Universes n1 n2.

Context {X : Category} (T : X ⟶ X) `{H : @Monad X T}.
Context (S : Resolution T).
Context {A : Category} {L : res_cat T S ⟶ A} {R : A ⟶ res_cat T S}
  (Adj2 : L ⊣ R).
Context (ι : @Isomorphism (Monads@{_ _ n1 n2} (res_cat T S))
               (R ◯ L; Adjunction_Induced_Monad Adj2)
               (Id[res_cat T S]; IdMonad (res_cat T S))).

Definition Res_compose_identity : Resolution T :=
  {| res_cat := A;
     res_left := L ◯ res_left T S;
     res_right := res_right T S ◯ R;
     res_adj := Adjunction_Compose (res_adj T S) Adj2;
     res_iso := iso_compose (res_iso T S)
                  (Compose_Monad_iso Adj2 ι (res_adj T S)) |}.

Example Res_compose_identity_cat : res_cat T Res_compose_identity = A
  := eq_refl.

End Exercise5Res.
