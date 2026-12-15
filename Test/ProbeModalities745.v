Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Monad.
Require Import Category.Theory.Isomorphism.
Require Import Category.Construction.Opposite.
Require Import Category.Comonad.Core.
Require Import Category.Comonad.Coalgebra.
Require Import Category.Monad.Algebra.
Require Import Category.Instance.Cat.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Powerset.
Require Import Category.Instance.Sets.Powerset.Universal.
Require Import Category.Instance.Powerset.
Require Import Category.Instance.Powerset.BooleanAlgebra.
Require Import Category.Instance.Proset.Monad.
Require Import Category.Instance.Proset.Monad.Interior.
Require Import Category.Instance.Top.Prop.
Require Import Category.Instance.Top.Interior.
Require Import Category.Instance.Top.Opens.
Require Import Category.Instance.Top.Opens.Adjunction.
Require Import Category.Instance.Top.Kuratowski.
Require Import Category.Instance.Top.Modalities.
Require Import Category.Instance.Top.Modalities.Asymmetry.

(** Awodey §10.4 and Exercise 10.6.8 (#745). These tests read inclusions
    at points: equality of parallel arrows in a thin category would not
    distinguish a union from an intersection or an open from its complement. *)
Section Membership.
Context (X : PTop).
Local Abbreviation PX := (Subsets (pt_carrier X)).
Local Abbreviation W := (interior_functor (pinterior_op X)).
Local Abbreviation T := (closure_functor (pclosure_op X)).

Example p745_interior_finite (A B : PX) (x : X) :
  pinterior X subset_top x /\
  (pinterior X (subset_meet A B) x <-> pinterior X A x /\ pinterior X B x).
Proof.
  split; [exact (proj2 (pinterior_top X x) (proj2 (@subset_top_at (pt_carrier X) x) I))|].
  transitivity (subset_meet (pinterior X A) (pinterior X B) x);
    [apply pinterior_meet|apply subset_meet_at].
Qed.

Example p745_closure_empty (x : X) : ~ pclosure X subset_bot x :=
  fun hx => proj1 (@subset_bot_at (pt_carrier X) x) (proj1 (pclosure_bot X x) hx).

Example p745_closure_union (em : ∀ P : Prop, P \/ ~ P) (A B : PX) (x : X) :
  pclosure X (subset_join A B) x <-> pclosure X A x \/ pclosure X B x.
Proof.
  transitivity (subset_join (pclosure X A) (pclosure X B) x);
    [apply (pclosure_join X em)|apply subset_join_at].
Qed.

Example p745_monotone (A B : PX) (i : subset_le A B) (x : X) :
  (pinterior X A x → pinterior X B x) /\ (pclosure X A x → pclosure X B x) :=
  conj (fmap[W] i x) (fmap[T] i x).

Example p745_interior_structure (A : PX) (x : X) :
  (pinterior X A x → A x) /\ (pinterior X (pinterior X A) x <-> pinterior X A x) :=
  conj (@extract _ _ (pinterior_comonad X) A x)
       (conj (interior_counit X (pinterior X A) x) (@duplicate _ _ (pinterior_comonad X) A x)).

Example p745_closure_structure (A : PX) (x : X) :
  (A x → pclosure X A x) /\ (pclosure X (pclosure X A) x <-> pclosure X A x) :=
  conj (@ret _ _ (pclosure_monad X) A x)
       (conj (@join _ _ (pclosure_monad X) A x) (proj2 (pclosure_twice X A x))).

Example p745_open_obj (U : POpens X) : PInteriorCoalgebras X :=
  let (_, of_open) := pint_coalgebra_iff_open X (`1 U) in (`1 U; of_open (`2 U)).
Example p745_open_carrier (U : PInteriorCoalgebras X) : POpen X (`1 U) :=
  let (is_open, _) := pint_coalgebra_iff_open X (`1 U) in is_open (`2 U).
Example p745_closed_obj (A : PX) (closed : PClosedSub X A) : PClosureAlgebras X :=
  (A; pcl_talgebra_of_closed X A closed).
Example p745_closed_carrier (em : ∀ P : Prop, P \/ ~ P) (C : PClosureAlgebras X) :
  POpen X (fun x => ~ `1 C x) := pcl_closed_of_talgebra em X _ (`2 C).
End Membership.

Section Comparison.
Context (X : PTop) (em : ∀ P : Prop, P \/ ~ P).
Local Abbreviation Coalg := (PInteriorCoalgebras X).
Local Abbreviation Alg := (PClosureAlgebras X).
Local Abbreviation e := (interior_closure_iso X em).

Example p745_to_members (U : Coalg) (x : X) : `1 ((to e) U) x <-> ~ `1 U x := iff_refl _.
Example p745_from_members (C : Alg) (x : X) : `1 ((from e) C) x <-> ~ `1 C x := iff_refl _.

Example p745_to_inclusion {U V : Coalg} (i : U ~{Coalg}~> V) (x : X) :
  ~ `1 V x → ~ `1 U x := t_alg_hom[fmap[to e] i] x.
Example p745_from_inclusion {C D : Alg} (i : C ~{Alg}~> D) (x : X) :
  ~ `1 D x → ~ `1 C x := w_coalg_hom[@fmap (Alg^op) Coalg (from e) D C i] x.

Example p745_coalg_roundtrip (U : Coalg) (x : X) : ~ ~ `1 U x <-> `1 U x :=
  conj (w_coalg_hom[to (`1 (iso_from_to e) U)] x) (w_coalg_hom[from (`1 (iso_from_to e) U)] x).
Example p745_alg_roundtrip (C : Alg) (x : X) : ~ ~ `1 C x <-> `1 C x :=
  conj (t_alg_hom[from (`1 (iso_to_from e) C)] x) (t_alg_hom[to (`1 (iso_to_from e) C)] x).
End Comparison.

(** The whole-space law needs no projection from a packaged open. *)
Section AboveProjections.
Universe o.
Constraint Projections.u0 < o.
Context (X : PTop@{o}).
Check (pinterior_top X).
End AboveProjections.

(** Closure-algebra helpers need only the three universes of [PClosureAlgebras]. *)
Section ClosureHelperSizes.
Universes o h a.
Check @pcl_hom@{o h a}.
Check @particular_closed_point@{o h a}.
Check @particular_separate@{o h a}.
End ClosureHelperSizes.

(** The classifier must work above the universe of [fst] and [snd]
    whenever both structured categories do. *)
Section CoalgebraSizes.
Universes o h a k.
Constraint projections.u1 < h.
Check @PInteriorCoalgebras@{o h a k}.
Check @PClosureAlgebras@{o h a}.
Check @pint_complement_obj@{o h a k}.
Check @pcl_complement_obj@{o h a k}.
Check @pint_complement@{o h a k}.
Check @pcl_complement@{o h a k}.
Check @particular_open_zero@{o h a k}.
Check @particular_open_empty@{o h a k}.
End CoalgebraSizes.

Example p745_small_homs@{o a k + | Set < o +} (X : PTop@{o}) (em : ∀ P : Prop, P \/ ~ P) :
  PInteriorCoalgebras@{o Set a k} X ≅[Cat] (PClosureAlgebras@{o Set a} X)^op :=
  interior_closure_iso X em.

Example p745_small_space@{u + | Set < u +} (X : PTop@{Set}) (em : ∀ P : Prop, P \/ ~ P)
  (U : PInteriorCoalgebras (opens_space_lift@{Set u} X)) (x : X) :
  `1 ((to (interior_closure_iso (opens_space_lift@{Set u} X) em)) U) x <-> ~ `1 U x :=
  iff_refl _.

(** Unlike {0}, the singleton {1} contains no nonempty open. *)
Example p745_missing_interior (x : Fin.t 3) :
  ~ pinterior ParticularPoint3
      (@Powerset_Prop_singleton_pred powerset_fin3 (Fin.FS Fin.F1)) x.
Proof.
  intro hx. pose (S := @Powerset_Prop_singleton_pred powerset_fin3 (Fin.FS Fin.F1)).
  pose proof (pint_open ParticularPoint3 S x hx) as h0.
  pose proof (proj1 (particular_singleton_at (Fin.FS Fin.F1) Fin.F1)
                    (pint_defl ParticularPoint3 S Fin.F1 h0)) as bad.
  discriminate bad.
Qed.

Example p745_variance :
  (PInteriorCoalgebras ParticularPoint3 ≅[Cat] PClosureAlgebras ParticularPoint3) → False :=
  particular_no_covariant_iso.
