(** Mac Lane IV.5: use the hom isomorphisms on inclusions, not equations
    of parallel arrows (which would say nothing in [Subsets]). *)
Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Adjunction.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Powerset.
Require Import Category.Instance.Sets.Powerset.Universal.
Require Import Category.Instance.Powerset.
Require Import Category.Instance.Powerset.BooleanAlgebra.
Require Import Category.Instance.Powerset.Quantifier.
Require Import Category.Instance.Powerset.Boolean.

Section Inclusions.
Context {X : SetoidObject}.
Local Abbreviation S := (carrier (Powerset_Prop_obj X)).
Context (P Q R : S).

Example p383_into_intersection (f : subset_le R P) (g : subset_le R Q) :
  subset_le R (subset_meet P Q) :=
  to (@adj _ _ _ _ (@powerset_meet_adjunction X) R (P,Q)) (f,g).

Example p383_from_intersection (h : subset_le R (subset_meet P Q)) :
  subset_le R P * subset_le R Q :=
  from (@adj _ _ _ _ (@powerset_meet_adjunction X) R (P,Q)) h.

Example p383_from_union (h : subset_le (subset_join P Q) R) :
  subset_le P R * subset_le Q R :=
  to (@adj _ _ _ _ (@powerset_join_adjunction X) (P,Q) R) h.

Example p383_copair (f : subset_le P R) (g : subset_le Q R) :
  subset_le (subset_join P Q) R :=
  from (@adj _ _ _ _ (@powerset_join_adjunction X) (P,Q) R) (f,g).

Example p383_relative (h : subset_le (subset_meet Q P) R)
  (x y : carrier X) (e : x ≈ y) (py : P y) (qx : Q x) : R x :=
  to (@adj _ _ _ _ (powerset_relative_adjunction Q) P R) h y py (existT Q x qx) e.

Example p383_relative_uncurry (h : subset_le P (powerset_implies Q R))
  (x : carrier X) (qx : Q x) (px : P x) : R x :=
  from (@adj _ _ _ _ (powerset_relative_adjunction Q) P R) h x
    (proj2 (subset_meet_at Q P x) (conj qx px)).

Example p383_material_residuation (em : ∀ A : Prop, A \/ ~ A) :
  subset_le (subset_meet Q P) R <-> subset_le P (subset_join (subset_complement Q) R).
Proof.
  pose (iso := @adj _ _ _ _ (powerset_implication_adjunction Q (fun x => em (Q x))) P R).
  split; intro h; [exact (to iso h)|exact (from iso h)].
Qed.
End Inclusions.

Section ThreePoints.
(** A decision for the singleton {0}, with no decision on arbitrary Props. *)
Local Abbreviation Q := powerset_sub0.
Local Abbreviation Z := (@subset_bot powerset_fin3).
Local Definition decide_zero (x : Fin.t 3) : Q x \/ ~ Q x.
Proof. destruct (Fin.eq_dec x Fin.F1); [left|right]; assumption. Defined.
Local Abbreviation A := (powerset_implication_adjunction Q decide_zero).

(** At 1 the complement contributes even when the moving operand is empty. *)
Example p383_material_outside : powerset_union_complement Q Z (Fin.FS Fin.F1).
Proof.
  refine (to (@adj _ _ _ _ A (subset_complement Q) Z) _ (Fin.FS Fin.F1) _).
  - intros x hx. apply subset_meet_at in hx as [qx nqx]. contradiction.
  - intros h; discriminate h.
Qed.

(** At 0 it cannot contribute. An inclusion of {0} into ¬{0} ∪ ∅
    would transpose back to an inclusion of {0} ∩ {0} into ∅. *)
Example p383_material_not_at_zero : ~ powerset_union_complement Q Z Fin.F1.
Proof.
  intro hx. apply (proj1 (@subset_bot_at powerset_fin3 Fin.F1)).
  refine (from (@adj _ _ _ _ A Q Z) _ Fin.F1 (proj2 (subset_meet_at Q Q Fin.F1) _)).
  - intros x e; change (x = Fin.F1) in e. subst x; exact hx.
  - exact (conj eq_refl eq_refl).
Qed.

(** The moving operand, not its complement, contributes at 0. *)
Example p383_material_inside : powerset_union_complement Q powerset_sub01 Fin.F1.
Proof.
  refine (to (@adj _ _ _ _ A Q powerset_sub01) _ Fin.F1 eq_refl).
  intros x hx. left; exact (subset_meet_l Q Q x hx).
Qed.
(** Conversely, uncurrying {0,1} ⊆ ¬{0} ∪ {0} gives an inclusion
    defined on a nonempty intersection. Apply it to its common point. *)
Example p383_material_uncurry_inside : Q Fin.F1.
Proof.
  refine (from (@adj _ _ _ _ A powerset_sub01 Q) _ Fin.F1
    (proj2 (subset_meet_at Q powerset_sub01 Fin.F1)
      (conj eq_refl (or_introl eq_refl)))).
  intros x _. apply (proj2 (subset_join_at (subset_complement Q) Q x)).
  destruct (decide_zero x); [right|left]; assumption.
Qed.
End ThreePoints.

(** Read the connectives through both legs of the given equivalence in
    Cat, starting with arbitrary propositions, not just True and False. *)
Example p383_one_point (P Q : Prop) :
  let E := to subsets_one_Props in let K := from subsets_one_Props in
  (E (powerset_intersection (K P,K Q)) <-> P /\ Q) /\
  (E (powerset_union (K P,K Q)) <-> P \/ Q) /\
  (E (powerset_implies (K P) (K Q)) <-> (P -> Q)) :=
  powerset_one_connectives (Props_to_subsets_one P) (Props_to_subsets_one Q).

(** Even on one point, asserting the material adjunction for EVERY
    subset yields propositional excluded middle. *)
Example p383_all_material_em
  (all : ∀ Q : carrier (Powerset_Prop_obj quant_one),
    powerset_intersect_with Q ⊣ powerset_union_complement Q) (P : Prop) : P \/ ~ P :=
  powerset_implication_decides (Props_to_subsets_one P) (all _) ttt.
