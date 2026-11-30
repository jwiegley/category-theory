Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Construction.Opposite.
Require Import Category.Structure.Cone.
Require Import Category.Structure.Limit.
Require Import Category.Structure.Limit.Preservation.
Require Import Category.Instance.Fun.
Require Import Category.Instance.Fun.Eval.
Require Import Category.Instance.Fun.Colimit.
Require Import Category.Instance.Sets.

Section Pointwise.
Context {J P X : Category} (D : J ⟶ [P, X]) (L : ∀ p : P, Colimit (Eval p ◯ D)).

Let K := Functor_Category_pointwise_colimit D L.

(* The construction must use the supplied colimits, not just some
   isomorphic cocone. Its apex computes and its injections agree. *)
Example p715_apex (p : P) :
  fobj[colimit_apex K] p = colimit_apex (L p) := eq_refl.

Example p715_injection (p : P) (j : J) :
  transform[colimit_inj (colimit_is_acolimit K) j] p
    ≈ colimit_inj (colimit_is_acolimit (L p)) j.
Proof. reflexivity. Qed.

(* The action on an arbitrary arrow is the induced map of colimits. *)
Example p715_arrow {p q : P} (f : p ~{P}~> q) (j : J) :
  fmap[colimit_apex K] f ∘ colimit_inj (colimit_is_acolimit (L p)) j
    ≈ colimit_inj (colimit_is_acolimit (L q)) j ∘ fmap[D j] f.
Proof. exact (naturality[colimit_inj (colimit_is_acolimit K) j] p q f). Qed.

(* Evaluate the global mediator into any competing cocone, not just
   the identity on the chosen one. It solves the pointwise problem. *)
Example p715_mediator (M : Cocone D) (p : P) :
  transform[colimit_med (colimit_is_acolimit K) M] p
    ≈ colimit_med (colimit_is_acolimit (L p)) (FCocone (Eval p) M).
Proof.
  symmetry.
  exact (colimit_med_unique (colimit_is_acolimit (L p)) (FCocone (Eval p) M)
    (transform[colimit_med (colimit_is_acolimit K) M] p)
    (fun j => colimit_med_commutes (colimit_is_acolimit K) M j p)).
Qed.

End Pointwise.

(* The shape's object universe may be strictly smaller than the carrier
   universe in Sets. Applying the presheaf corollary must keep them apart. *)
Section PresheafSizes.

Universe shape carrier objs.
Constraint shape < carrier.

Context (C : Category@{carrier carrier carrier}) (J : Category@{shape carrier carrier}).
Context (D : J ⟶ [C^op, Sets@{carrier objs}]).

Example p715_smaller_shape : Colimit D := Presheaf_Cocomplete C J D.

End PresheafSizes.
