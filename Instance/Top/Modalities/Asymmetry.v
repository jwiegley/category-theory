Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Equivalence.
Require Import Category.Theory.Equivalence.FullFaithful.
Require Import Category.Monad.Algebra.
Require Import Category.Comonad.Coalgebra.
Require Import Category.Instance.Cat.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Powerset.
Require Import Category.Instance.Sets.Powerset.Universal.
Require Import Category.Instance.Powerset.
Require Import Category.Instance.Powerset.BooleanAlgebra.
Require Import Category.Instance.Top.Prop.
Require Import Category.Instance.Top.Interior.
Require Import Category.Instance.Top.Modalities.

(** * The variance of the comparison is necessary

    On three points give 0 the particular-point topology: every open
    containing any point contains 0. The open singleton {0} is therefore
    below every inhabited open, whereas the closed singletons {1}, {2}
    are disjoint. A covariant equivalence would have to preserve this
    distinction. We use the actual algebra and coalgebra arrows; the
    contradiction does not require deciding arbitrary predicates. *)

Definition ParticularPoint3@{o} : PTop@{o}.
Proof.
  refine {| pt_carrier := powerset_fin3@{o};
            POpen := fun U => ∀ x, U x → U Fin.F1 |}.
  - intros U V e h x v. exact (proj1 (e _) (h x (proj2 (e x) v))).
  - intros U _ x y e. change (x = y :> Fin.t 3) in e. destruct e. exact (fun u => u).
  - intros F h x [U [inF u]]. exists U. exact (conj inF (h U inF x u)).
  - intros; exact I.
  - intros U V hu hv x [u v]. exact (conj (hu x u) (hv x v)).
Defined.

Lemma particular_singleton_at@{o} (u x : Fin.t 3) :
  @Powerset_Prop_singleton_pred powerset_fin3@{o} u x <-> u = x.
Proof.
  split; [intro s; exact (s (u = x) (fun e => e))|apply Powerset_squash_intro].
Qed.

Section ThreePoints.
Universes o h a.
Local Abbreviation X := ParticularPoint3@{o}.
Local Abbreviation Alg := (PClosureAlgebras@{o h a} X).
Local Abbreviation zero := (Fin.F1 : Fin.t 3).
Local Abbreviation one := (Fin.FS Fin.F1 : Fin.t 3).
Local Abbreviation two := (Fin.FS (Fin.FS Fin.F1) : Fin.t 3).
Local Abbreviation singleton := (@Powerset_Prop_singleton_pred powerset_fin3@{o}).

(** Every point other than 0 is closed: its complement contains 0. *)
Definition particular_closed_point (u : Fin.t 3) (nz : u <> zero) : Alg.
Proof.
  refine (singleton u; pcl_talgebra_of_closed X _ _).
  intros x _ s. exact (nz (proj1 (particular_singleton_at u zero) s)).
Defined.

Lemma particular_separate (u v : Fin.t 3) (hu : u <> zero) (hv : v <> zero)
  (ne : u <> v) : (particular_closed_point u hu ~{Alg}~> particular_closed_point v hv) → False.
Proof.
  intro f. apply ne. symmetry. apply (proj1 (particular_singleton_at v u)).
  apply (t_alg_hom[f] u). apply particular_singleton_at; reflexivity.
Qed.

Universe k.
Local Abbreviation Coalg := (PInteriorCoalgebras@{o h a k} X).

Definition particular_open_zero : Coalg :=
  let (_, of_open) := pint_coalgebra_iff_open@{o h h} X (singleton zero) in
  (singleton zero; of_open (fun _ _ => proj2 (particular_singleton_at zero zero) eq_refl)).

Definition particular_open_empty : Coalg :=
  let empty := @subset_bot@{o h h} (pt_carrier X) in
  let (_, of_open) := pint_coalgebra_iff_open@{o h h} X empty in
  (empty; of_open
    (fun x b => False_ind _ (proj1 (@subset_bot_at@{o h h} (pt_carrier X) x) b))).

(** If U does not lie below V, it cannot omit 0: that would make it
    empty. Keeping this doubly negated avoids an appeal to excluded middle. *)
Lemma particular_noninclusion (U V : Coalg) (n : (U ~{Coalg}~> V) → False) :
  ~ ~ (`1 U zero).
Proof.
  intro z. apply n. apply (pint_hom X). intros x hx. exfalso. apply z.
  destruct (pint_coalgebra_iff_open@{o h h} X (`1 U)) as [is_open _].
  exact (is_open (`2 U) x hx).
Qed.

Lemma particular_least (U : Coalg) (z : `1 U zero) : particular_open_zero ~{Coalg}~> U.
Proof.
  apply (pint_hom X). intros x hx.
  exact (proj1 (proper_morphism (`1 U) zero x (proj1 (particular_singleton_at zero x) hx)) z).
Qed.

Theorem particular_no_covariant_iso : (Coalg ≅[Cat] Alg) → False.
Proof.
  intro e. pose (F := to e). pose (G := from e).
  assert (h1 : one <> zero) by discriminate.
  assert (h2 : two <> zero) by discriminate.
  assert (ne : one <> two) by discriminate.
  pose (C := particular_closed_point one h1).
  pose (D := particular_closed_point two h2).
  (* Fullness of G transfers the two missing inclusions back to opens. *)
  assert (zC : ~ ~ (`1 (G C) zero)).
  { apply (particular_noninclusion (G C) (G D)). intro f.
    apply (particular_separate one two h1 h2 ne).
    exact (equivalence_prefmap (Cat_Iso_to_Equivalence (iso_sym e)) f). }
  assert (zD : ~ ~ (`1 (G D) zero)).
  { apply (particular_noninclusion (G D) (G C)). intro f.
    apply (particular_separate two one h2 h1 (fun h => ne (eq_sym h))).
    exact (equivalence_prefmap (Cat_Iso_to_Equivalence (iso_sym e)) f). }
  apply zC; intro c. apply zD; intro d.
  pose (K := particular_open_zero).
  pose (i := to (`1 (iso_to_from e) C) ∘ fmap[F] (particular_least (G C) c)).
  pose (j := to (`1 (iso_to_from e) D) ∘ fmap[F] (particular_least (G D) d)).
  (* F K lies in both disjoint singletons, so lies below F(empty).
     Fullness of F would put {0} below the empty open. *)
  assert (empty : F K ~{Alg}~> F particular_open_empty).
  { apply (pcl_hom X). intros x hx. exfalso. apply ne.
    exact (eq_trans (proj1 (particular_singleton_at one x) (t_alg_hom[i] x hx))
             (eq_sym (proj1 (particular_singleton_at two x) (t_alg_hom[j] x hx)))). }
  pose (impossible := equivalence_prefmap (Cat_Iso_to_Equivalence e) empty).
  apply (proj1 (@subset_bot_at (pt_carrier X) zero)).
  exact (w_coalg_hom[impossible] zero (proj2 (particular_singleton_at zero zero) eq_refl)).
Qed.
End ThreePoints.
