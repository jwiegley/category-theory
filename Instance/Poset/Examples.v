Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Skeleton.
Require Import Category.Construction.Opposite.
Require Import Category.Structure.Cone.
Require Import Category.Structure.Limit.
Require Import Category.Structure.Limit.Preservation.
Require Import Category.Structure.Limit.Coproduct.
Require Import Category.Structure.Limit.Unique.Compat.
Require Import Category.Instance.Discrete.
Require Import Category.Instance.Proset.
Require Import Category.Instance.Proset.Order.
Require Import Category.Instance.Proset.Limit.
Require Import Stdlib.Classes.RelationClasses.

(** * Seven Sketches §1.3.1, Examples 1.83 and 1.84 (printed p. 24)

    A pair can have no upper bound at all, or have two distinct greatest
    lower bounds. Both diagrams are indexed by [bool]; their ambient
    preorders, not their index categories, differ. *)

Module DiscreteThree.
  Inductive point := p | q | r.
  Definition order := discrete_PreOrder point.
  Definition pq := pair_family p q.

  Lemma no_upper_bound (x : point) : IsUpperBound (discrete_rel point) pq x → False.
  Proof.
    intro H. pose proof (H true) as E. pose proof (H false) as F.
    change (p = x) in E. change (q = x) in F. congruence.
  Qed.
End DiscreteThree.

Section NoJoin.
  Import DiscreteThree.

  Theorem discrete3_no_join (x : point) (inj : ∀ i, pq i ~{Proset order}~> x) :
    IsIndexedCoproduct (C:=Proset order) pq x inj → False.
  Proof. intros _. exact (no_upper_bound x inj). Qed.

  Theorem discrete3_no_colimit :
    Colimit (DiscreteCat_Functor (C:=Proset order) pq) → False.
  Proof.
    intro L. apply (no_upper_bound vertex_obj[L]).
    exact (fun i => limit_leg (limit_is_alimit L) i).
  Qed.
End NoJoin.

Module Four.
  Inductive point := a | b | c | d.

  (** Each of [c] and [d] lies below every point. The two maximal
      points [a] and [b] lie only below themselves. *)
  Definition le (x y : point) : Prop :=
    match x with a | b => x = y | c | d => True end.

  Definition order : PreOrder le.
  Proof.
    split.
    - intros []; simpl; auto.
    - intros [] y z H K; simpl in *; subst; auto.
  Defined.

  Definition ab := pair_family a b.
  Definition diagram := DiscreteCat_Functor (C:=Proset order) ab.

  Lemma greatest (x : point) (H : IsLowerBound le ab x) (y : point) : le x y.
  Proof.
    pose proof (H true) as Ha. pose proof (H false) as Hb.
    destruct x; simpl in *; try discriminate; exact I.
  Qed.

  Definition c_meet : IsGLB le ab c := (fun _ => I, fun x H => greatest x H c).
  Definition d_meet : IsGLB le ab d := (fun _ => I, fun x H => greatest x H d).

  Definition c_limit : IsALimit diagram c := Proset_IsALimit order diagram c c_meet.
  Definition d_limit : IsALimit diagram d := Proset_IsALimit order diagram d d_meet.

  (** [limit_unique_up_to_transport_iso] is precisely
      [univ_property_unique_up_to_unique_iso] at [LimitIsUniversalProperty].
      It lives in the opposite category, so turn the isomorphism back. *)
  Definition meet_iso : c ≅[Proset order] d :=
    Isomorphism_Opposite
      (unique_obj (limit_unique_up_to_transport_iso diagram c d c_limit d_limit)).

  Lemma distinct : c ≠ d.
  Proof. discriminate. Qed.

  Lemma not_skeletal : Skeletal (Proset order) → False.
  Proof. intro S. exact (distinct (S c d meet_iso)). Qed.
End Four.

Section MultipleMeets.
  Import Four.
  Definition two_distinct_meets :
    (c ≠ d) * IsALimit diagram c * IsALimit diagram d * (c ≅[Proset order] d) :=
    (distinct, c_limit, d_limit, meet_iso).
End MultipleMeets.
