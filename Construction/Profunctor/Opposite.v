Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Theory.Adjunction.
Require Import Category.Adjunction.Opposite.
Require Import Category.Functor.Bifunctor.
Require Import Category.Functor.Opposite.
Require Import Category.Functor.Hom.
Require Import Category.Functor.Construction.Product.
Require Import Category.Construction.Product.
Require Import Category.Construction.Opposite.
Require Import Category.Structure.Coend.
Require Import Category.Instance.Fun.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Coend.
Require Import Category.Theory.Profunctor.
Require Import Category.Theory.Profunctor.Adjunction.
Require Import Category.Construction.Profunctor.Compose.

Generalizable All Variables.

(** * The opposite of a profunctor *)

(* nLab: https://ncatlab.org/nlab/show/profunctor
   Mathlib: CategoryTheory/Profunctor/Basic.lean, [Profunctor.op]

   A profunctor P : C ⇸ D is a functor C^op ∏ D ⟶ Sets.  Exchanging its two
   arguments gives a functor (D^op)^op ∏ C^op ⟶ Sets, that is, a profunctor
   D^op ⇸ C^op with P^op(d, c) = P(c, d).  It has no notation, because a
   profunctor is a functor and [F^op] already means [Opposite_Functor]. *)

#[local] Obligation Tactic := idtac.

Definition Prof_op {C D : Category} (P : C ⇸ D) : D^op ⇸ C^op :=
  P ◯ @Swap D (C^op).

Example Prof_op_fobj {C D : Category} (P : C ⇸ D) (d : D) (c : C) :
  fobj[Prof_op P] (d, c) = fobj[P] (c, d) := eq_refl.

Example Prof_op_fmap {C D : Category} (P : C ⇸ D) {d d' : D} {c c' : C}
  (g : d ~{D}~> d') (f : c ~{C^op}~> c') :
  @fmap _ _ (Prof_op P) (d, c) (d', c') (g, f)
    = @fmap _ _ P (c, d) (c', d') (f, g) := eq_refl.

(** ** The action on transformations *)

Definition Prof_op_map {C D : Category} {P Q : C ⇸ D} (α : P ⟹ Q) :
  Prof_op P ⟹ Prof_op Q := α ⊲ (@Swap D (C^op)).

#[export] Instance Prof_op_map_Proper {C D : Category} (P Q : C ⇸ D) :
  Proper (equiv ==> equiv) (@Prof_op_map C D P Q).
Proof. intros α β E x; exact (E (snd x, fst x)). Qed.

Program Definition Prof_op_Functor (C D : Category) :
  [C^op ∏ D, Sets] ⟶ [(D^op)^op ∏ C^op, Sets] := {|
  fobj := @Prof_op C D;
  fmap := @Prof_op_map C D
|}.
Next Obligation. intros C D P x a; reflexivity. Qed.
Next Obligation. intros C D P Q R α β x a; reflexivity. Qed.

Definition Prof_op_iso {C D : Category} {P Q : C ⇸ D} (i : P ≅[Fun] Q) :
  Prof_op P ≅[Fun] Prof_op Q := fobj_iso (Prof_op_Functor C D) P Q i.

#[export] Instance Prof_op_iso_Proper {C D : Category} {P Q : C ⇸ D} :
  Proper (equiv ==> equiv) (@Prof_op_iso C D P Q).
Proof.
  intros i j [Hto Hfrom]; split; intro x.
  - exact (Hto (snd x, fst x)).
  - exact (Hfrom (snd x, fst x)).
Qed.

#[export] Instance Prof_op_Proper {C D : Category} :
  Proper (@equiv _ (Prof_Setoid C D) ==> @equiv _ (Prof_Setoid (D^op) (C^op)))
         (@Prof_op C D).
Proof. intros P Q E; exact (iso_equiv (Prof_op_iso (equiv_iso E))). Defined.

(** ** Involution *)

(* The object map of [Prof_op (Prof_op P)] sends x to P (fst x, snd x), which
   is P x once x is a pair.  The components are identities at each pair. *)
Definition Prof_op_invol {C D : Category} (P : C ⇸ D) :
  Prof_op (Prof_op P) ≅[Fun] P.
Proof.
  apply equiv_iso.
  exists (fun x : C^op ∏ D =>
            match x return fobj[Prof_op (Prof_op P)] x ≅[Sets] fobj[P] x with
            | (c, d) => iso_id
            end).
  intros [c d] [c' d'] [f g] a; reflexivity.
Defined.

(** ** The identity profunctor *)

Example Prof_op_Id_CoHom_Alt (C : Category) :
  Prof_op (Id_Profunctor C) = CoHom_Alt C := eq_refl.

Definition Prof_op_Id (C : Category) :
  Prof_op (Id_Profunctor C) ≅[Fun] Id_Profunctor (C^op).
Proof.
  apply equiv_iso.
  exists (fun x => @iso_id Sets (fobj[Id_Profunctor (C^op)] x)).
  intros x y f a; simpl; symmetry; apply comp_assoc.
Defined.

Definition CoHom_Id (C : Category) :
  (CoHom C : C^op ⇸ C^op) ≅[Fun] Id_Profunctor (C^op).
Proof.
  apply equiv_iso.
  exists (fun x => @iso_id Sets (fobj[Id_Profunctor (C^op)] x)).
  intros x y f a; reflexivity.
Defined.

(** ** Representable profunctors *)

Definition Prof_op_Repr_left {C D : Category} (F : C ⟶ D) :
  Prof_op (Repr_left F) ≅[Fun] Repr_right (F^op).
Proof.
  apply equiv_iso.
  exists (fun x => @iso_id Sets (fobj[Repr_right (F^op)] x)).
  intros x y f a; simpl; symmetry; apply comp_assoc.
Defined.

Definition Prof_op_Repr_right {C D : Category} (F : C ⟶ D) :
  Prof_op (Repr_right F) ≅[Fun] Repr_left (F^op).
Proof.
  apply equiv_iso.
  exists (fun x => @iso_id Sets (fobj[Repr_left (F^op)] x)).
  intros x y f a; simpl; symmetry; apply comp_assoc.
Defined.

(** ** Composition *)

(* [coend_ump] is opaque, so the action of [prof_compose P Q] on a summand is
   a lemma rather than a conversion. *)
Lemma prof_compose_fmap_ci {C D E : Category} (P : C ⇸ D) (Q : D ⇸ E)
  {x y : C^op ∏ E} (f : x ~> y) (d : D)
  (pq : prof_integrand P Q (fst x) (snd x) (d, d)) :
  coend_eq (prof_integrand P Q (fst y) (snd y))
    (fmap[prof_compose P Q] f (ci (prof_integrand P Q (fst x) (snd x)) d pq))
    (ci (prof_integrand P Q (fst y) (snd y)) d
       (prof_theta_map P Q (fst x) (fst y) (snd x) (snd y)
          (fst f) (snd f) (d, d) pq)).
Proof.
  exact (prof_compose_map_inj P Q (fst x) (fst y) (snd x) (snd y)
           (fst f) (snd f) d pq).
Qed.

(* The action of [prof_compose] on a pair of transformations, needed to state
   that the comparison below is natural in both profunctors. *)
Section ComposeMap.

Context {C D E : Category}.
Context {P P' : C ⇸ D} {Q Q' : D ⇸ E}.
Context (α : P ⟹ P') (β : Q ⟹ Q').

Program Definition prof_compose2_leg (c : C) (e : E) (d : D) :
  SetoidMorphism (prof_integrand P Q c e (d, d))
                 (coend_apex_setoid (prof_integrand P' Q' c e)) := {|
  morphism := fun pq =>
    ci (prof_integrand P' Q' c e) d
       (transform[α] (c, d) (fst pq), transform[β] (d, e) (snd pq))
|}.
Next Obligation.
  intros c e d [p q] [p' q'] [Hp Hq]; simpl in *.
  apply ce_point; split; simpl; apply proper_morphism; assumption.
Qed.

Lemma prof_compose2_cowedge (c : C) (e : E) :
  Cowedge_cond (prof_integrand P Q c e) _ (prof_compose2_leg c e).
Proof.
  intros x y f [p q].
  refine (ce_trans _ _ _ _ _ (ce_trans _ _ _ _
            (ce_glue (prof_integrand P' Q' c e) x y f
               (transform[α] (c, x) p, transform[β] (y, e) q)) _)).
  - apply ce_point; split; simpl; symmetry.
    + exact (@naturality _ _ _ _ α (c, x) (c, x) (id, id) p).
    + exact (@naturality _ _ _ _ β (y, e) (x, e) (op f, id) q).
  - apply ce_point; split; simpl.
    + exact (@naturality _ _ _ _ α (c, x) (c, y) (id, f) p).
    + exact (@naturality _ _ _ _ β (y, e) (y, e) (id, id) q).
Qed.

Definition prof_compose2 : prof_compose P Q ⟹ prof_compose P' Q'.
Proof using α β.
  refine (Build_Transform'
            (F:=prof_compose P Q) (G:=prof_compose P' Q')
            (fun x => coend_mediator (prof_integrand P Q (fst x) (snd x))
                        (prof_compose2_leg (fst x) (snd x))
                        (prof_compose2_cowedge (fst x) (snd x))) _).
  intros [c e] [c' e'] [f g] [d [p q]].
  refine (ce_trans _ _ _ _
            (prof_compose_fmap_ci P' Q' (x:=(c, e)) (y:=(c', e')) (f, g) d
               (transform[α] (c, d) p, transform[β] (d, e) q)) _).
  refine (ce_trans _ _ _ _ _ (ce_sym _ _ _
            (proper_morphism
               (coend_mediator (prof_integrand P Q c' e')
                  (prof_compose2_leg c' e') (prof_compose2_cowedge c' e')) _ _
               (prof_compose_fmap_ci P Q (x:=(c, e)) (y:=(c', e')) (f, g) d
                  (p, q))))).
  apply ce_point; split; simpl.
  - exact (@naturality _ _ _ _ α (c, d) (c', d) (f, id) p).
  - exact (@naturality _ _ _ _ β (d, e) (d, e') (id, g) q).
Defined.

End ComposeMap.

#[export] Instance prof_compose2_Proper {C D E : Category}
  {P P' : C ⇸ D} {Q Q' : D ⇸ E} :
  Proper (equiv ==> equiv ==> equiv) (@prof_compose2 C D E P P' Q Q').
Proof.
  intros α α' Hα β β' Hβ [c e] [d [p q]].
  refine (ce_point (prof_integrand P' Q' c e) d (_, _) (_, _) _).
  split; [ exact (Hα (c, d) p) | exact (Hβ (d, e) q) ].
Qed.

#[export] Instance prof_compose2_leg_Proper {C D E : Category}
  {P P' : C ⇸ D} {Q Q' : D ⇸ E} (c : C) (e : E) (d : D) :
  Proper (equiv ==> equiv ==> equiv)
    (fun (α : P ⟹ P') (β : Q ⟹ Q') => prof_compose2_leg α β c e d).
Proof.
  intros α α' Hα β β' Hβ [p q].
  refine (ce_point (prof_integrand P' Q' c e) d (_, _) (_, _) _).
  split; [ exact (Hα (c, d) p) | exact (Hβ (d, e) q) ].
Qed.

(* The two coends have the same summands with the factors exchanged, and an
   arrow of D glues them in opposite directions. *)
Section Compose.

Context {C D E : Category}.
Context (P : C ⇸ D) (Q : D ⇸ E).

Abbreviation II c e := (prof_integrand P Q c e).
Abbreviation JJ c e := (prof_integrand (Prof_op Q) (Prof_op P) e c).

Program Definition prof_op_compose_to_leg (c : C) (e : E) (d : D) :
  SetoidMorphism (II c e (d, d)) (coend_apex_setoid (JJ c e)) := {|
  morphism := fun pq => ci (JJ c e) d (snd pq, fst pq)
|}.
Next Obligation.
  intros c e d x y [Hp Hq]; apply ce_point; split; assumption.
Qed.

Program Definition prof_op_compose_from_leg (c : C) (e : E) (d : D) :
  SetoidMorphism (JJ c e (d, d)) (coend_apex_setoid (II c e)) := {|
  morphism := fun qp => ci (II c e) d (snd qp, fst qp)
|}.
Next Obligation.
  intros c e d x y [Hq Hp]; apply ce_point; split; assumption.
Qed.

Lemma prof_op_compose_to_cowedge (c : C) (e : E) :
  Cowedge_cond (II c e) _ (prof_op_compose_to_leg c e).
Proof.
  intros x y f [p q].
  exact (ce_sym _ _ _ (ce_glue (JJ c e) y x f (q, p))).
Qed.

Lemma prof_op_compose_from_cowedge (c : C) (e : E) :
  Cowedge_cond (JJ c e) _ (prof_op_compose_from_leg c e).
Proof.
  intros x y f [q p].
  exact (ce_sym _ _ _ (ce_glue (II c e) y x f (p, q))).
Qed.

Program Definition prof_op_compose_at (c : C) (e : E) :
  coend_apex_setoid (II c e) ≅[Sets] coend_apex_setoid (JJ c e) := {|
  to   := coend_mediator (II c e) (prof_op_compose_to_leg c e)
            (prof_op_compose_to_cowedge c e);
  from := coend_mediator (JJ c e) (prof_op_compose_from_leg c e)
            (prof_op_compose_from_cowedge c e)
|}.
Next Obligation.
  intros c e [d [q p]]; apply ce_point; split; reflexivity.
Qed.
Next Obligation.
  intros c e [d [p q]]; apply ce_point; split; reflexivity.
Qed.

Definition Prof_op_compose :
  Prof_op (prof_compose P Q) ≅[Fun] prof_compose (Prof_op Q) (Prof_op P).
Proof.
  apply equiv_iso.
  exists (fun x => prof_op_compose_at (snd x) (fst x)).
  intros x y f [d [p q]].
  refine (ce_trans _ _ _ _
            (prof_compose_fmap_ci P Q (x:=(snd x, fst x)) (y:=(snd y, fst y))
               (snd f, fst f) d (p, q)) _).
  refine (ce_trans _ _ _ _ _ (ce_sym _ _ _
            (proper_morphism (from (prof_op_compose_at (snd y) (fst y))) _ _
               (prof_compose_fmap_ci (Prof_op Q) (Prof_op P) f d (q, p))))).
  apply ce_point; split; reflexivity.
Defined.

End Compose.

Theorem Prof_op_compose_natural {C D E : Category}
  {P P' : C ⇸ D} {Q Q' : D ⇸ E} (α : P ⟹ P') (β : Q ⟹ Q') :
  to (Prof_op_compose P' Q') ∙ Prof_op_map (prof_compose2 α β)
    ≈ prof_compose2 (Prof_op_map β) (Prof_op_map α) ∙ to (Prof_op_compose P Q).
Proof.
  intros x [d [p q]].
  refine (ce_point (prof_integrand (Prof_op Q') (Prof_op P') (fst x) (snd x))
            d (_, _) (_, _) _).
  split; reflexivity.
Qed.

(** ** Adjunctions *)

Section Adjunction.

Context {C D : Category} {F : D ⟶ C} {U : C ⟶ D}.

Definition Prof_op_repr_iso (i : Repr_left F ≅[Fun] Repr_right U) :
  Repr_left (U^op) ≅[Fun] Repr_right (F^op) :=
  iso_compose (Prof_op_Repr_left F)
    (iso_compose (iso_sym (Prof_op_iso i)) (iso_sym (Prof_op_Repr_right U))).

#[export] Instance Prof_op_repr_iso_Proper :
  Proper (equiv ==> equiv) Prof_op_repr_iso.
Proof.
  intros i j [Hto Hfrom]; split; intros x a.
  - exact (Hfrom (snd x, fst x) a).
  - exact (Hto (snd x, fst x) a).
Qed.

(* The opposite of the isomorphism of representables of F ⊣ U is, read
   backwards, the one of U^op ⊣ F^op. *)
Theorem Prof_op_adjunction (A : F ⊣ U) :
  Prof_op_repr_iso (adjunction_to_repr_iso A)
    ≈ adjunction_to_repr_iso (Opposite_Adjunction F U A).
Proof.
  split; intros x a; reflexivity.
Qed.

Definition Prof_op_repr_adjunction
  (i : Repr_left F ≅[Fun] Repr_right U) : U^op ⊣ F^op :=
  repr_iso_to_adjunction (Prof_op_repr_iso i).

End Adjunction.
