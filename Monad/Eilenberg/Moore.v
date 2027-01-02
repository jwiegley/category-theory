Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Monad.
Require Import Category.Monad.Algebra.

Generalizable All Variables.

(** * The Eilenberg–Moore category of a monad. *)

(* nLab: https://ncatlab.org/nlab/show/Eilenberg-Moore+category
   Wikipedia: https://en.wikipedia.org/wiki/Monad_(category_theory)

   The Eilenberg–Moore category C^T of a monad (M, ret, join) = (T, η, μ) on C
   is the category of T-algebras and their homomorphisms (see Monad/Algebra.v).
   An object is a pair (a, ν) of a carrier a : C together with an action
   ν : T a ~> a (t_alg) satisfying the unit law ν ∘ η_a ≈ id and the
   associativity/action law ν ∘ T(ν) ≈ ν ∘ μ_a (t_id and t_action). A morphism
   (a, ν^a) ~> (b, ν^b) is an underlying C-morphism f : a ~> b that intertwines
   the actions, f ∘ ν^a ≈ ν^b ∘ T(f) (t_alg_hom_commutes).

   Identities and composition are inherited from C on the underlying carriers:
   id is id_a (which trivially commutes), and the composite of two algebra
   homomorphisms is again one — the obligation below pastes their two commuting
   squares, using fmap_comp for T(g ∘ f) and t_alg_hom_commutes twice.
   Equivalence of morphisms is equivalence of the underlying C-maps.

   The forgetful functor U^T : C^T → C, (a, ν) ↦ a, has the free-algebra
   functor F^T : C → C^T, x ↦ (T x, μ_x), as left adjoint, and the monad
   U^T ∘ F^T arising from F^T ⊣ U^T is exactly T; that adjunction is
   constructed in Monad/Eilenberg/Moore/Adjunction.v ([EM_Free] ⊣ [EM_Forget]
   as [EM_Adjunction], recovering T via [EM_Monad_agrees]). This is the
   terminal such resolution of T; the Kleisli category (see Monad/Kleisli.v,
   whose own resolution lives in Monad/Kleisli/Adjunction.v) is the initial
   one, sitting inside C^T as the full subcategory of free algebras.

   CORRECTION (#475).  "Sitting inside C^T" was asserted with no functor
   C_T ⟶ C^T in the tree; it is Monad/Kleisli/Comparison.v's [Kleisli_EM],
   full and faithful onto the free algebras.  The terminality and the
   initiality asserted here are Mac Lane's Theorem VI.5.3, which issue #476
   tracks.

   CORRECTION (#476).  When this was written nothing in the tree backed
   that terminality or that initiality.  They are Monad/Resolution.v's
   [Res_Terminal] and [Res_Initial], in its category [Resolutions T] of
   the adjunctions defining T, whose arrows are comparisons with their
   coherence compared up to natural isomorphism; the two extremes are
   objects of one such category only where C's hom level is at most its
   object level (that file's EXERCISE 4). *)

(* The monad instance is bound by name so that [TAlgebra]'s instance argument
   can be given explicitly in [obj]: were it left to Program, the elaborator
   would seal that argument behind a Qed-opaque obligation constant, and
   algebras built against the ambient instance [H] — such as the free algebras
   (T a, μ_a) of Moore/Adjunction.v — would not be recognized as objects of
   this category. *)

Section EMProofs.
Local Obligation Tactic := idtac.
Program Definition EilenbergMoore `(T : C ⟶ C) `{H : @Monad C T} : Category := {|
  obj     := ∃ a : C, @TAlgebra C T H a;
  hom     := fun x y => TAlgebraHom T ``x ``y (projT2 x) (projT2 y);
  homset  := fun _ _ => {| equiv := fun f g => t_alg_hom[f] ≈ t_alg_hom[g] |};
  id      := fun _ => {| t_alg_hom := id |};
  compose := fun _ _ _ f g => {| t_alg_hom := t_alg_hom[f] ∘ t_alg_hom[g] |}
|}.
Next Obligation. intros; equivalence. Qed.
Next Obligation.
  intros. etransitivity; [apply id_left |]. symmetry.
  etransitivity; [apply compose_respects; [reflexivity | apply fmap_id] | apply id_right].
Qed.
Next Obligation.
  intros. etransitivity; [apply comp_assoc_sym |].
  etransitivity; [apply compose_respects; [reflexivity | apply t_alg_hom_commutes] |].
  etransitivity; [apply comp_assoc |].
  etransitivity; [apply compose_respects; [apply t_alg_hom_commutes | reflexivity] |].
  etransitivity; [apply comp_assoc_sym |]. apply compose_respects; [reflexivity | symmetry; apply fmap_comp].
Qed.
Next Obligation. intros; repeat intro; apply compose_respects; assumption. Qed.
Next Obligation. intros; apply id_left. Qed.
Next Obligation. intros; apply id_right. Qed.
Next Obligation. intros; apply comp_assoc. Qed.
Next Obligation. intros; apply comp_assoc_sym. Qed.
End EMProofs.
