Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Discrete.
Require Import Category.Structure.Lattice.
Require Import Category.Structure.Lattice.Order.
Require Import Category.Structure.Lattice.Complete.
Require Import Category.Structure.Limit.
Require Import Category.Structure.Limit.Coproduct.
Require Import Category.Structure.Limit.Preservation.
Require Import Category.Structure.Limit.Unique.
Require Import Category.Structure.Cartesian.Closed.Adjunction.
Require Import Category.Structure.HeytingAlgebra.
Require Import Category.Structure.HeytingAlgebra.Category.
Require Import Category.Adjunction.Continuity.

(** * Frames and complete Heyting algebras

    Awodey, Category Theory, §6.3, Proposition 6.9 (pp. 137–138).
    A frame is the point-free counterpart of a topology: it takes finite
    intersections and arbitrary unions as operations on opens, without
    specifying a set of points. The law below is infinitary; the index
    may be empty and need not be finite or decidable.

    A setoid lattice's [lattice_le] carries evidence in [Type]. Its chosen
    joins are exactly the indexed coproducts of its [LatticeCategory],
    whose arrows retain that evidence. In contrast, [Proset] requires a
    [Prop]-valued relation. No inequality is truncated in either direction
    of the criterion. For the converse the join index must contain the
    comprehension: both the carrier and its order witnesses. *)
Definition LatticeJoins (L : SetoidLattice) :=
  HasIndexedCoproducts (LatticeCategory L).

Section Joins.
Context {L : SetoidLattice}.
Local Infix "≤" := (lattice_le L) (at level 70).

(** Supply only the order-theoretic data. Equations between parallel
    arrows, including uniqueness of the mediator, follow from thinness. *)
Definition lattice_joins_of_sup (sup : ∀ I : Type, (I → carrier L) → carrier L)
  (upper : ∀ I (f : I → carrier L) i, f i ≤ sup I f)
  (least : ∀ I (f : I → carrier L) x, (∀ i, f i ≤ x) → sup I f ≤ x) :
  LatticeJoins L.
Proof.
  refine (@Build_HasIndexedCoproducts (LatticeCategory L) sup upper _).
  intros I f. apply Build_IsIndexedCoproduct. intros x legs.
  unshelve econstructor.
  - exact (least I f x legs).
  - intros; exact Logic.I.
  - intros; exact Logic.I.
Defined.

Context (J : LatticeJoins L).

Definition lattice_sup {I : Type} (f : I → carrier L) : carrier L :=
  @indexed_coproduct (LatticeCategory L) J I f.

Definition lattice_sup_upper {I : Type} (f : I → carrier L) (i : I) :
  f i ≤ lattice_sup f := @indexed_coproduct_inj (LatticeCategory L) J I f i.

Definition lattice_sup_least {I : Type} (f : I → carrier L) (x : carrier L)
  (h : ∀ i, f i ≤ x) : lattice_sup f ≤ x :=
  unique_obj (icoprod_desc (@indexed_coproduct_ump (LatticeCategory L) J I f) h).

Lemma lattice_sup_respects {I : Type} (f g : I → carrier L) :
  (∀ i, f i ≈ g i) → lattice_sup f ≈ lattice_sup g.
Proof.
  intro h. apply lattice_le_antisym; apply lattice_sup_least; intro i.
  - eapply lattice_le_trans; [apply lattice_le_of_equiv, h|apply lattice_sup_upper].
  - eapply lattice_le_trans; [apply lattice_le_of_equiv; symmetry; apply h|apply lattice_sup_upper].
Qed.

Definition lattice_inf {I : Type} (f : I → carrier L) : carrier L :=
  lattice_sup (lower_bounds (lattice_le L) f).

Lemma lattice_inf_spec {I : Type} (f : I → carrier L) :
  (∀ i, lattice_inf f ≤ f i) * (∀ x, (∀ i, x ≤ f i) → x ≤ lattice_inf f).
Proof.
  apply (join_lower_bounds_spec (lattice_le L) f);
    [apply lattice_sup_upper|apply lattice_sup_least].
Qed.

(** In this thin category every upper bound is a cocone. Thus the join of
    the objects of a diagram has the colimit universal property, including
    when the diagram is a composite rather than a bare discrete functor. *)
Definition lattice_sup_colimit {D : Category} (d : D ⟶ LatticeCategory L) :
  Colimit d.
Proof using J L.
  unshelve econstructor.
  - unshelve econstructor.
    + exact (lattice_sup (fun i : D => d i)).
    + unshelve econstructor.
      * exact (lattice_sup_upper (fun i : D => d i)).
      * intros; exact Logic.I.
  - intro N. unshelve econstructor.
    + exact (lattice_sup_least (fun i : D => d i) _ (cocone_inj N)).
    + intros; exact Logic.I.
    + intros; exact Logic.I.
Defined.
End Joins.

Record Frame (L : SetoidLattice) := {
  frame_joins : LatticeJoins L;
  frame_distrib : ∀ {I : Type} (a : carrier L) (f : I → carrier L),
    sl_meet L a (lattice_sup frame_joins f) ≈
    lattice_sup frame_joins (fun i => sl_meet L a (f i))
}.
Arguments frame_joins {L} _.
Arguments frame_distrib {L} _ {I} _ _.

(** Meeting on the right is the left adjoint of the currying adjunction.
    Its image of a colimit and the chosen join are colimits of the same
    diagram, hence isomorphic, i.e. equivalent in the lattice. *)
Lemma hey_sup_meet (H : HeytingAlgebra) (J : LatticeJoins H) {I : Type}
  (f : I → carrier H) (a : carrier H) :
  sl_meet H (lattice_sup J f) a ≈ lattice_sup J (fun i => sl_meet H (f i) a).
Proof.
  pose (d := @DiscreteCat_Functor I (LatticeCategory H) f).
  pose (p := @Prod_Functor (LatticeCategory H) (Lattice_Cartesian H) a).
  pose (adj := @Curry_Adjunction (LatticeCategory H) (Lattice_Cartesian H)
                 (HeytingAlgebra_BiCCC H) a).
  apply (snd (lattice_object_equiv_iso H _ _)).
  exact (colimit_unique_iso (lapc_is_acolimit adj (lattice_sup_colimit J d))
           (colimit_is_acolimit (lattice_sup_colimit J (p ◯ d)))).
Qed.

Definition frame_of_complete_heyting (H : HeytingAlgebra) (J : LatticeJoins H) :
  Frame H.
Proof.
  refine {| frame_joins := J |}. intros I a f.
  rewrite (sl_meet_comm H a), (hey_sup_meet H J f a).
  apply lattice_sup_respects. intro i. apply sl_meet_comm.
Defined.

Section Implication.
Context {L : SetoidLattice} (F : Frame L).
Local Infix "≤" := (lattice_le L) (at level 70).
Local Infix "⊓" := (sl_meet L) (at level 40).

Definition frame_implication (a b : carrier L) : carrier L :=
  lattice_sup (frame_joins F) (comprehension (fun x => x ⊓ a ≤ b)).

Lemma frame_implication_eval (a b : carrier L) : frame_implication a b ⊓ a ≤ b.
Proof.
  pose (f := comprehension (fun x => x ⊓ a ≤ b)).
  change (lattice_sup (frame_joins F) f ⊓ a ≤ b).
  eapply lattice_le_trans.
  - apply lattice_le_of_equiv. etransitivity.
    + apply sl_meet_comm.
    + exact (frame_distrib F a f).
  - apply lattice_sup_least. intros [x h].
    exact (lattice_le_trans L _ _ _ (lattice_le_of_equiv L _ _ (sl_meet_comm L a x)) h).
Qed.

Lemma frame_transposition (x a b : carrier L) :
  x ⊓ a ≤ b ↔ x ≤ frame_implication a b.
Proof.
  split; intro h.
  - exact (lattice_sup_upper (frame_joins F) _ (x; h)).
  - eapply lattice_le_trans; [|exact (frame_implication_eval a b)].
    exact (fmap[@Prod_Functor (LatticeCategory L) (Lattice_Cartesian L) a] h).
Qed.

Definition complete_heyting_of_frame : HeytingAlgebra :=
  {| hey_lattice := L; hey_impl := frame_implication;
     hey_transposition := frame_transposition |}.
End Implication.

(** The two implications act on the same bounded lattice. The join index
    [i] must contain the admissible factors, but need not dominate [q]. *)
Lemma hey_frame_implication@{o p q i s t +} (H : HeytingAlgebra@{o p q})
  (J : LatticeJoins@{s i t o p q} H) (a b : carrier H) :
  hey_impl (complete_heyting_of_frame (frame_of_complete_heyting H J)) a b ≈ hey_impl H a b.
Proof.
  pose (K := complete_heyting_of_frame (frame_of_complete_heyting H J)).
  apply (lattice_le_antisym H).
  - apply (hey_curry H). exact (hey_eval K a b).
  - apply (hey_curry K). exact (hey_eval H a b).
Qed.
