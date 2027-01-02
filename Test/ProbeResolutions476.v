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
Require Import Category.Monad.Resolution.

Generalizable All Variables.

(** * Probe for issue #476: the boundaries of Monad/Resolution.v *)

(* The import list is the target's, in its order, followed by the
   target.  The last section adds, after every command above it,
   Instance/Top/Monadicity.v's imports and that module, so nothing above
   it is elaborated under them.

   REFUTATIONS.  Five lines open with the refutation keyword: the
   instrument, NAME-ABSENCE, a [Check] of a name that does not exist,
   which shows that the keyword is live; two UNIVERSE refusals, R1 and
   R2; and two CONVERSION boundaries, R3 and R4, each a statement that is
   well typed and refused at [eq_refl].  Each refutation, stripped of its
   keyword in a copy of this whole file, stops inside the stripped
   command (five of five, measured): the instrument with "The reference
   p476_absent_name was not found in the current environment", R1 and R2
   with a message whose parenthetical reads "universe inconsistency:
   Cannot enforce", and R3 and R4 with "cannot unify".

   R1  Exercise 4: a resolution whose category is Res T itself, as an
       object of that same Res T ([RT] bound once), refused: Res T's
       objects live strictly above their categories.  C1 accepts the
       same resolution as an object of [Resolutions T] at a fresh level.
   R2  Exercise 4: the two extremes in one Res T,
       [Resolutions_extremes], at an X whose object level is declared
       strictly below its hom level, refused at the argument T ("Cannot
       enforce h = ..."): the Kleisli category keeps X's object level and
       the Eilenberg–Moore algebras carry its arrows.  C2 and C3 accept
       [Res_Initial] and [Res_Terminal] there, each alone; C4 accepts the
       pair at an X declared without that constraint.
   R3  The initial arrow at an adjunction F ⊣ G inducing T itself,
       against #475's L, on an arrow at [eq_refl]: the first sends f to
       the transpose of id ∘ f (C5), L to that of f.  They are ≈
       ([Riehl_J_unique]).
   R4  The terminal arrow at that adjunction against [EM_Comparison], on
       an object at [eq_refl]: they agree on carriers (C6) and are ≈
       ([Riehl_K_unique]).
   R3 and R4 measure conversion: the Leibniz equalities are neither
   proved nor refuted.

   CONTROLS.  C1 to C6 above; C7 to C30, the target's twenty-four
   [Example]s restated, so that a lost transparency breaks this file (a
   renamed [Example] is caught by the assumption gate instead); and C31,
   Exercise 5's premise at Mac Lane's own example of §VI.3:
   Instance/Top/Monadicity.v's [disc_id_iso] identifies the monad of the
   discrete-space adjunction with the identity monad on [Sets], and
   [Compose_Monad_iso] applies at it. *)

(* ------------------------------------------------------------------------ *)
(** ** The instrument *)

Fail Check p476_absent_name.

(* ------------------------------------------------------------------------ *)
(** ** Exercise 4: no Res T has a resolution through itself *)

(* R1: a resolution whose category is Res T, as an object of that same
   Res T ([RT] is bound once). *)
Fail Definition R1 {X : Category} (T : X ⟶ X) `{H : @Monad X T}
  (RT := Resolutions T) (F0 : X ⟶ RT) (G0 : RT ⟶ X) (Adj0 : F0 ⊣ G0)
  (θ0 : @Isomorphism (Monads X)
          (G0 ◯ F0; Adjunction_Induced_Monad Adj0) (T; H)) :
  obj[RT] := Build_Resolution T RT F0 G0 Adj0 θ0.

(* C1: the same resolution, as an object of Res T one level up. *)
Definition C1 {X : Category} (T : X ⟶ X) `{H : @Monad X T}
  (RT := Resolutions T) (F0 : X ⟶ RT) (G0 : RT ⟶ X) (Adj0 : F0 ⊣ G0)
  (θ0 : @Isomorphism (Monads X)
          (G0 ◯ F0; Adjunction_Induced_Monad Adj0) (T; H)) :
  obj[Resolutions T] := Build_Resolution T RT F0 G0 Adj0 θ0.

(* ------------------------------------------------------------------------ *)
(** ** Exercise 4: both extremes in one Res T need hom level <= object *)

Section TwoLevels.

Universes o h.
Constraint o < h.

Context (X : Category@{o h h}) (T : X ⟶ X) `{H : @Monad X T}.

(* C2, C3: each extreme alone, at an X whose hom level is above its
   object level. *)
Definition C2 := Res_Initial T.

Definition C3 := Res_Terminal T.

(* R2: both in one category. *)
Fail Definition R2 := Resolutions_extremes T.

End TwoLevels.

(* C4: both in one category, at an X with no such declaration. *)
Definition C4 {X : Category} (T : X ⟶ X) `{H : @Monad X T} :=
  Resolutions_extremes T.

(* ------------------------------------------------------------------------ *)
(** ** Riehl's J and K: the extremal arrows are ≈ to them, not convertible *)

Section RiehlProbe.

Context {X A : Category} {F : X ⟶ A} {G : A ⟶ X} (Adj : F ⊣ G).

Local Abbreviation T := (Adjunction_Induced_Monad Adj).

(* C5: the initial arrow at F ⊣ G sends f to the transpose of id ∘ f. *)
Example C5 (x y : X) (f : x ~{@Kleisli X (G ◯ F) T}~> y) :
  fmap[cmp_functor _ _ _ (Kleisli_arrow (G ◯ F) (Adj_Resolution Adj))] f
    = from (@adj _ _ _ _ Adj x (F y)) (@id X (G (F y)) ∘[X] f) := eq_refl.

(* R3: and not L's arrow, the transpose of f. *)
Fail Example R3 (x y : X) (f : x ~{@Kleisli X (G ◯ F) T}~> y) :
  fmap[cmp_functor _ _ _ (Kleisli_arrow (G ◯ F) (Adj_Resolution Adj))] f
    = fmap[Kleisli_Comparison Adj] f := eq_refl.

(* C6: the terminal arrow at F ⊣ G agrees with K on carriers. *)
Example C6 (a : A) :
  `1 (fobj[cmp_functor _ _ _
             (EM_terminal (G ◯ F) Adj (res_iso _ (Adj_Resolution Adj)))] a)
    = `1 (fobj[EM_Comparison Adj] a) := eq_refl.

(* R4: and not on objects. *)
Fail Example R4 (a : A) :
  fobj[cmp_functor _ _ _
         (EM_terminal (G ◯ F) Adj (res_iso _ (Adj_Resolution Adj)))] a
    = fobj[EM_Comparison Adj] a := eq_refl.

End RiehlProbe.

(* ------------------------------------------------------------------------ *)
(** ** Restatements of the target's [Example]s *)

Section CalculusRestate.

Context {X : Category}.
Context {A : Category} {F : X ⟶ A} {G : A ⟶ X} (Adj : F ⊣ G).
Context {A' : Category} {F' : X ⟶ A'} {G' : A' ⟶ X} (Adj' : F' ⊣ G').
Context {A'' : Category} {F'' : X ⟶ A''} {G'' : A'' ⟶ X} (Adj'' : F'' ⊣ G'').
Context (θ1 θ2 : @Isomorphism (Monads X)
                   (G' ◯ F'; Adjunction_Induced_Monad Adj')
                   (G ◯ F; Adjunction_Induced_Monad Adj)).
Context (θ3 : @Isomorphism (Monads X)
                (G'' ◯ F''; Adjunction_Induced_Monad Adj'')
                (G' ◯ F'; Adjunction_Induced_Monad Adj')).
Context (E : to θ1 ≈ to θ2).
Context (P : Comparison Adj Adj' θ1) (Q : Comparison Adj' Adj'' θ3).

Example C7 :
  cmp_functor _ _ _ (Comparison_transport Adj Adj' θ1 θ2 E P)
    = cmp_functor _ _ _ P := eq_refl.

Example C8 : cmp_functor _ _ _ (Comparison_id Adj) = Id[A] := eq_refl.

Example C9 :
  cmp_functor _ _ _ (Comparison_compose Adj Adj' Adj'' θ1 θ3 P Q)
    = cmp_functor _ _ _ P ◯ cmp_functor _ _ _ Q := eq_refl.

End CalculusRestate.

Section KleisliRestate.

Context {X : Category} {T T' : X ⟶ X} {M : @Monad X T} {M' : @Monad X T'}.
Context (θ : MonadHom M M').

Example C10 (x : X) : fobj[mh_Kleisli θ] x = x := eq_refl.

Example C11 (x y : X) (f : x ~{@Kleisli X T M}~> y) :
  fmap[mh_Kleisli θ] f = transform[mh_transform θ] y ∘[X] f := eq_refl.

Example C12 (x : X) :
  transform[mh_transform (to (Kleisli_Monad_iso T (H:=M)))] x = id
  := eq_refl.

Example C13 (x : X) :
  transform[mh_transform (from (Kleisli_Monad_iso T (H:=M)))] x = id
  := eq_refl.

End KleisliRestate.

Section ResRestate.

Context {X : Category} (T : X ⟶ X) `{H : @Monad X T}.

Example C14 (R : Resolutions T) :
  cmp_functor _ _ _ (@id (Resolutions T) R) = Id[res_cat T R] := eq_refl.

Example C15 (R S U : Resolutions T)
  (P : S ~{Resolutions T}~> U) (Q : R ~{Resolutions T}~> S) :
  cmp_functor _ _ _ (P ∘[Resolutions T] Q)
    = cmp_functor _ _ _ P ◯ cmp_functor _ _ _ Q := eq_refl.

Example C16 (R S : Resolution T) (P : Res_hom T R S) :
  wsq_K (wmap_squares _ _ (Res_map T P)) = cmp_functor _ _ _ P := eq_refl.

Example C17 (R S : Resolution T) (P : Res_hom T R S) :
  wsq_L (wmap_squares _ _ (Res_map T P)) = Id[X] := eq_refl.

Example C18 (R : Resolution T) (x : X) :
  fobj[cmp_functor _ _ _ (Kleisli_arrow T R)] x = res_left T R x := eq_refl.

Example C19 (R : Resolution T) (x y : X) (f : x ~{@Kleisli X T H}~> y) :
  fmap[cmp_functor _ _ _ (Kleisli_arrow T R)] f
    = from (@adj _ _ _ _ (res_adj T R) x (res_left T R y))
        (transform[mh_transform (from (res_iso T R))] y ∘[X] f) := eq_refl.

End ResRestate.

Section RiehlRestate.

Context {X A : Category} {F : X ⟶ A} {G : A ⟶ X} (Adj : F ⊣ G).

Example C20 : cmp_functor _ _ _ (Riehl_J Adj) = Kleisli_Comparison Adj
  := eq_refl.

Example C21 (x : X) : fobj[cmp_functor _ _ _ (Riehl_J Adj)] x = F x
  := eq_refl.

Example C22 : cmp_functor _ _ _ (Riehl_K Adj) = EM_Comparison Adj
  := eq_refl.

Example C23 (a : A) : `1 (fobj[cmp_functor _ _ _ (Riehl_K Adj)] a) = G a
  := eq_refl.

Example C24 (a : A) :
  t_alg[`2 (fobj[cmp_functor _ _ _ (Riehl_K Adj)] a)]
    = fmap[G] (@counit _ _ _ _ Adj a) := eq_refl.

Example C25 (a b : A) (f : a ~> b) :
  t_alg_hom[fmap[cmp_functor _ _ _ (Riehl_K Adj)] f] = fmap[G] f
  := eq_refl.

End RiehlRestate.

Section InverseRestate.

Context {C : Category} {T T' : C ⟶ C} {M : @Monad C T} {M' : @Monad C T'}.
Context (θ : MonadHom M M') (ψ : ∀ x : C, T' x ~> T x).
Context (Hl : ∀ x : C, transform[mh_transform θ] x ∘ ψ x ≈ id).
Context (Hr : ∀ x : C, ψ x ∘ transform[mh_transform θ] x ≈ id).

Example C26 : to (mh_inverse_iso θ ψ Hl Hr) = θ := eq_refl.

Example C27 (x : C) :
  transform[mh_transform (from (mh_inverse_iso θ ψ Hl Hr))] x = ψ x
  := eq_refl.

End InverseRestate.

Section Exercise5Restate.

Context {B : Category}.
Context {A : Category} {L : B ⟶ A} {R : A ⟶ B} (Adj2 : L ⊣ R).
Context (ι : @Isomorphism (Monads B)
               (R ◯ L; Adjunction_Induced_Monad Adj2) (Id[B]; IdMonad B)).
Context {X : Category} {F : X ⟶ B} {G : B ⟶ X} (Adj1 : F ⊣ G).

Example C28 (x : X) :
  transform[mh_transform (to (Compose_Monad_iso Adj2 ι Adj1))] x
    = fmap[G] (Compose_iota Adj2 ι (F x)) := eq_refl.

Example C29 (x : X) :
  transform[mh_transform (from (Compose_Monad_iso Adj2 ι Adj1))] x
    = fmap[G] (Compose_iota_inv Adj2 ι (F x)) := eq_refl.

End Exercise5Restate.

Section Exercise5ResRestate.

Context {X : Category} (T : X ⟶ X) `{H : @Monad X T} (S : Resolution T).
Context {A : Category} {L : res_cat T S ⟶ A} {R : A ⟶ res_cat T S}
  (Adj2 : L ⊣ R).
Context (ι : @Isomorphism (Monads (res_cat T S))
               (R ◯ L; Adjunction_Induced_Monad Adj2)
               (Id[res_cat T S]; IdMonad (res_cat T S))).

Example C30 : res_cat T (Res_compose_identity T S Adj2 ι) = A := eq_refl.

End Exercise5ResRestate.

(* ------------------------------------------------------------------------ *)
(** ** Exercise 5's premise at Mac Lane's example of §VI.3 *)

(* Instance/Top/Monadicity.v's import list, then that module; nothing
   above is elaborated under these imports. *)
Require Import Category.Theory.Equivalence.
Require Import Category.Theory.Equivalence.FullFaithful.
Require Import Category.Structure.Limit.Preservation.
Require Import Category.Monad.Morphism.Algebra.
Require Import Category.Monad.Monadicity.BeckObjects.
Require Import Category.Instance.Top.Prop.
Require Import Category.Instance.Top.Complete.
Require Import Category.Instance.Top.Cocomplete.
Require Import Category.Instance.Top.Monadicity.

(* C31: the discrete-space adjunction defines the identity monad on Sets
   ([disc_id_iso]), so composing with it keeps the monad of F ⊣ G, here
   Id ⊣ Id on Sets. *)
Definition C31 := Compose_Monad_iso PDisc_PForget disc_id_iso Adjunction_Id.
