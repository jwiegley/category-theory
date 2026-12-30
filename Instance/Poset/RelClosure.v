(** * The free preorder on a relation

    Fong and Spivak, Seven Sketches §1.4.5 (pp. 35–36) and §5.2.3
    (Example 5.19 and Exercises 5.20–5.21, pp. 153–154).  The level shift:
    the objects of [PosOn S] are themselves preorders on S, not points
    of S. Both here and in [RelOn S] the arrows are inclusions. This
    supplies the hom-order left out of Instance/Rel.v only for a fixed
    endohom Rel(S,S), not a local order on the entire category.

    This is the thin, fixed-vertex analogue of [FreeForgetfulAdjunction]
    in Construction/Free/Quiver.v, not its direct specialization. There
    the vertices can vary and paths are proof-relevant arrows. Here we
    keep only reachability: [multi] gives Type-valued paths, [inhabited]
    forgets which path, as required by the Prop-valued [Proset]. *)

Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Adjunction.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Proset.
Require Import Category.Instance.Proset.Galois.
Require Import Category.Instance.Proset.Monotone.
Require Import Category.Instance.Lambda.Multi.
From Stdlib Require Import Classes.Equivalence Relations.Relation_Definitions.

Definition PreorderOn (S : Type) := { R : relation S | PreOrder R }.

Definition U {S : Type} (P : PreorderOn S) : relation S := proj1_sig P.

Definition preorder_inclusion {S : Type} (P Q : PreorderOn S) : Prop :=
  subrelation (U P) (U Q).

Lemma relation_inclusion_preorder (S : Type) : PreOrder (@subrelation S).
Proof.
  constructor.
  - intros R x y h; exact h.
  - intros R T V f g x y h; exact (g x y (f x y h)).
Qed.

Lemma preorder_inclusion_preorder (S : Type) : PreOrder (@preorder_inclusion S).
Proof.
  destruct (relation_inclusion_preorder S) as [refl trans].
  constructor.
  - intro P; exact (refl (U P)).
  - intros P Q T; exact (trans (U P) (U Q) (U T)).
Qed.

Definition RelOn (S : Type) : Category := Proset (relation_inclusion_preorder S).
Definition PosOn (S : Type) : Category := Proset (preorder_inclusion_preorder S).

Lemma U_monotone {S : Type} (P Q : PreorderOn S) :
  preorder_inclusion P Q → subrelation (U P) (U Q).
Proof. exact (fun h => h). Qed.

Definition reachable {S : Type} (R : relation S) : relation S :=
  fun x y => inhabited (multi R x y).

Lemma reachable_preorder {S : Type} (R : relation S) : PreOrder (reachable R).
Proof.
  constructor.
  - intro x; exact (inhabits (multi_refl R x)).
  - intros x y z [p] [q]; exact (inhabits (multi_trans R x y z p q)).
Qed.

Definition Cl {S : Type} (R : relation S) : PreorderOn S :=
  exist _ (reachable R) (reachable_preorder R).

Lemma Cl_monotone {S : Type} (R T : relation S) :
  subrelation R T → preorder_inclusion (Cl R) (Cl T).
Proof.
  intros incl x y [p]; exact (inhabits (multi_monotone incl x y p)).
Qed.

Lemma closure_underlying_iff {S : Type} (R : relation S) (P : PreorderOn S) :
  preorder_inclusion (Cl R) P <-> subrelation R (U P).
Proof.
  split.
  - intros incl x y step; exact (incl x y (inhabits (multi_R R x y step))).
  - intros incl x y [p].
    assert (order : CRelationClasses.PreOrder (U P)).
    { destruct (proj2_sig P) as [refl trans]; constructor; assumption. }
    exact (multi_least_preorder order incl x y p).
Qed.

Definition closure_underlying_galois (S : Type) :
  GaloisConnection (@subrelation S) (@preorder_inclusion S) := {|
  gal_l := Cl;
  gal_r := U;
  gal_mono_l := Cl_monotone;
  gal_mono_r := U_monotone;
  gal_to := fun R P => proj1 (closure_underlying_iff R P);
  gal_from := fun R P => proj2 (closure_underlying_iff R P)
|}.

Definition closure_functor (S : Type) : RelOn S ⟶ PosOn S :=
  GaloisFunctor_l (relation_inclusion_preorder S) (preorder_inclusion_preorder S)
    (closure_underlying_galois S).

Definition underlying_functor (S : Type) : PosOn S ⟶ RelOn S :=
  GaloisFunctor_r (relation_inclusion_preorder S) (preorder_inclusion_preorder S)
    (closure_underlying_galois S).

Definition closure_underlying_adjunction (S : Type) :
  closure_functor S ⊣ underlying_functor S :=
  GaloisAdjunction (relation_inclusion_preorder S) (preorder_inclusion_preorder S)
    (closure_underlying_galois S).

(** ** Maps out and maps in

    [MonotoneFun] requires only the two relations. With R as source
    relation its elements are generator-respecting functions; with
    [reachable R] they are monotone maps. In both sets we compare the
    underlying functions pointwise, not the preservation proofs. *)
Definition relation_maps {P Q : Type} (R : relation P) (T : relation Q) : Sets.
Proof.
  refine {| carrier := @MonotoneFun P R Q T;
            is_setoid :=
              {| Setoid.equiv := fun f g => ∀ x, mono_map f x = mono_map g x |} |}.
  constructor.
  - intros f x; reflexivity.
  - intros f g e x; symmetry; apply e.
  - intros f g h e d x; transitivity (g x); [apply e | apply d].
Defined.

Section FreePreorder.
Context {P Q : Type} (R : relation P) (T : relation Q) (order : PreOrder T).

(* Exercise 5.20. Pull T back along f to apply the fixed-carrier result. *)
Lemma free_preorder_maps_out (f : P → Q) :
  (∀ x y, R x y → T (f x) (f y)) <->
  (∀ x y, reachable R x y → T (f x) (f y)).
Proof using order.
  assert (pulled : PreOrder (fun x y => T (f x) (f y))).
  { destruct order as [refl trans]; constructor.
    - intro x; apply refl.
    - intros x y z; exact (trans (f x) (f y) (f z)). }
  symmetry; exact (closure_underlying_iff R (exist _ _ pulled)).
Qed.

Definition free_preorder_map_iso :
  relation_maps R T ≅[Sets] relation_maps (reachable R) T.
Proof using order.
  unshelve refine (@Build_Isomorphism Sets (relation_maps R T)
    (relation_maps (reachable R) T) _ _ _ _).
  - refine {| morphism := fun f =>
        {| mono_map := mono_map f;
           mono_pres := proj1 (free_preorder_maps_out f) (mono_pres f) |} |}.
    intros f g e; exact e.
  - refine {| morphism := fun g =>
        {| mono_map := mono_map g;
           mono_pres := proj2 (free_preorder_maps_out g) (mono_pres g) |} |}.
    intros f g e; exact e.
  - intros g x; reflexivity.
  - intros f x; reflexivity.
Defined.

(* Exercise 5.21(1) asks a question, not for a counterexample. Contrary
   to the issue addendum, the answer is yes, even without [order]. *)
Lemma free_preorder_maps_in (g : Q → P) :
  (∀ a b, T a b → R (g a) (g b)) →
  (∀ a b, T a b → reachable R (g a) (g b)).
Proof.
  intros pres a b h; exact (inhabits (multi_R R _ _ (pres a b h))).
Qed.

Corollary no_maps_in_counterexample :
  ~ (exists g : Q → P, (∀ a b, T a b → R (g a) (g b)) /\
                         ~ (∀ a b, T a b → reachable R (g a) (g b))).
Proof. intros [g [pres bad]]; exact (bad (free_preorder_maps_in g pres)). Qed.

End FreePreorder.

(** ** Exercise 1.124: Hasse diagram of Rel({1,2})

    A vertex is two rows of two bits, in the order false, true. The
    sixteen vertices represent all decidable relations, up to pointwise
    iff. Exhaustion of arbitrary Prop-valued relations would imply
    excluded middle (consider a constant relation). The cover test,
    however, excludes even undecidable strict intermediates. *)
From Stdlib Require Import Lists.List Bool.Bool.

Module TwoRelations.
Import ListNotations.

Definition mask := ((bool * bool) * (bool * bool))%type.
Definition pairs := list_prod [false; true] [false; true].
Definition vertices : list mask := list_prod pairs pairs.

Lemma all_pairs (x y : bool) : In (x,y) pairs.
Proof. destruct x, y; simpl; auto. Qed.

Lemma all_vertices (m : mask) : In m vertices.
Proof. destruct m as [[a b] [c d]]; apply in_prod; apply all_pairs. Qed.

Definition bit (m : mask) (x y : bool) : bool :=
  let row := if x then snd m else fst m in
  if y then snd row else fst row.

Definition decode (m : mask) : relation bool := fun x y => bit m x y = true.

Lemma decode_injective (m n : mask) :
  (∀ x y, decode m x y <-> decode n x y) → m = n.
Proof.
  intro H.
  assert (bits : ∀ x y, bit m x y = bit n x y).
  { intros x y; specialize (H x y); unfold decode in H.
    destruct (bit m x y), (bit n x y); intuition discriminate. }
  destruct m as [[a b] [c d]], n as [[e f] [g h]].
  f_equal; f_equal; [exact (bits false false) | exact (bits false true)
                    | exact (bits true false) | exact (bits true true)].
Qed.

Lemma decode_complete (R : relation bool) (dec : ∀ x y, R x y \/ ~ R x y) :
  exists m, In m vertices /\ (∀ x y, R x y <-> decode m x y).
Proof.
  assert (entry : ∀ x y, exists b : bool, R x y <-> b = true).
  { intros x y; destruct (dec x y); [exists true | exists false]; intuition discriminate. }
  destruct (entry false false) as [a A], (entry false true) as [b B],
           (entry true false) as [c C], (entry true true) as [d D].
  exists ((a,b),(c,d)); split; [apply all_vertices |].
  intros [] []; assumption.
Qed.

Definition included (m n : mask) : bool :=
  forallb (fun p => implb (bit m (fst p) (snd p)) (bit n (fst p) (snd p))) pairs.

Lemma included_spec (m n : mask) :
  included m n = true <-> subrelation (decode m) (decode n).
Proof.
  unfold included; rewrite forallb_forall; split.
  - intros H x y; apply implb_true_iff; exact (H (x,y) (all_pairs x y)).
  - intros H [x y] _; apply implb_true_iff; exact (H x y).
Qed.

Definition strict (R T : relation bool) := subrelation R T /\ ~ subrelation T R.
Definition covers (R T : relation bool) :=
  strict R T /\ ~ (exists V, strict R V /\ strict V T).

Definition strictb (m n : mask) := included m n && negb (included n m).
Definition coverb (m n : mask) := strictb m n &&
  negb (existsb (fun k => strictb m k && strictb k n) vertices).

Lemma strictb_spec (m n : mask) :
  strictb m n = true <-> strict (decode m) (decode n).
Proof.
  unfold strictb, strict.
  rewrite andb_true_iff, negb_true_iff, <- not_true_iff_false, !included_spec.
  reflexivity.
Qed.

(* A negative statement about all four entries follows if it holds for
   every decision of those entries: finite double negation needs no axiom. *)
Lemma double_negated_decidability (V : relation bool) : ~ ~ (∀ x y, V x y \/ ~ V x y).
Proof.
  assert (dec : ∀ P : Prop, ~ ~ (P \/ ~ P)) by tauto.
  intro H.
  apply (dec (V false false)); intro A; apply (dec (V false true)); intro B.
  apply (dec (V true false)); intro C; apply (dec (V true true)); intro D.
  apply H; intros [] []; assumption.
Qed.

Lemma coverb_spec (m n : mask) :
  coverb m n = true <-> covers (decode m) (decode n).
Proof.
  unfold coverb, covers.
  rewrite andb_true_iff, strictb_spec, negb_true_iff, <- not_true_iff_false,
          existsb_exists.
  split; intros [lt none]; split; try exact lt.
  - intros [V [[a b] [c d]]]; apply (double_negated_decidability V); intro dec.
    destruct (decode_complete V dec) as [k [member E]].
    apply none; exists k; split; [exact member |].
    rewrite andb_true_iff, !strictb_spec.
    split; split.
    + intros x y h; apply E; exact (a x y h).
    + intros back; apply b; intros x y h; apply back; now apply E.
    + intros x y h; apply c; now apply E.
    + intros back; apply d; intros x y h; apply E; now apply back.
  - intros [k [_ mid]]; apply none; exists (decode k).
    now rewrite andb_true_iff, !strictb_spec in mid.
Qed.

Definition inclusions :=
  filter (fun p => included (fst p) (snd p)) (list_prod vertices vertices).
Definition hasse :=
  filter (fun p => coverb (fst p) (snd p)) (list_prod vertices vertices).

Theorem inclusions_spec (m n : mask) :
  In (m,n) inclusions <-> subrelation (decode m) (decode n).
Proof.
  unfold inclusions; rewrite filter_In, <- included_spec.
  split; [apply proj2 | intro h; split; [apply in_prod; apply all_vertices | exact h]].
Qed.

Theorem hasse_spec (m n : mask) : In (m,n) hasse <-> covers (decode m) (decode n).
Proof.
  unfold hasse; rewrite filter_In, <- coverb_spec.
  split; [apply proj2 | intro h; split; [apply in_prod; apply all_vertices | exact h]].
Qed.

Example diagram_size :
  (length vertices, length inclusions, length hasse) = (16,81,32)%nat.
Proof. vm_compute; reflexivity. Qed.

(* Removing duplicates computes back to each displayed list. *)
Definition mask_eq_dec (x y : mask) : {x = y} + {x <> y}.
Proof. repeat decide equality. Defined.

Definition edge_eq_dec (x y : mask * mask) : {x = y} + {x <> y}.
Proof. decide equality; apply mask_eq_dec. Defined.

Lemma nodup_vertices : NoDup vertices.
Proof. exact (NoDup_nodup mask_eq_dec vertices). Qed.

Lemma nodup_inclusions : NoDup inclusions.
Proof. exact (NoDup_nodup edge_eq_dec inclusions). Qed.

Lemma nodup_hasse : NoDup hasse.
Proof. exact (NoDup_nodup edge_eq_dec hasse). Qed.

End TwoRelations.

(** ** Exercise 1.125: the chain 1 ≤ 2 ≤ 3

    Q has just the two forward steps, Q' the two backward steps. The
    closure checks use paths directly, not the Galois connection. *)
Module ThreeRelations.

Inductive point := one | two | three.

Definition chain_le (x y : point) : Prop :=
  match x, y with
  | one, _ | _, three | two, two => True
  | _, _ => False
  end.

Lemma chain_preorder : PreOrder chain_le.
Proof.
  constructor.
  - intros []; exact I.
  - intros [] [] []; simpl; tauto.
Qed.

Definition chain : PreorderOn point := exist _ chain_le chain_preorder.

Definition Q (x y : point) : Prop :=
  match x, y with
  | one, two | two, three => True
  | _, _ => False
  end.

Definition Q' (x y : point) := Q y x.

Example Q_included : subrelation Q (U chain).
Proof. intros [] []; simpl; tauto. Qed.

Example Q'_not_included : ~ subrelation Q' (U chain).
Proof. intro h; exact (h two one I). Qed.

Example Cl_Q_below : preorder_inclusion (Cl Q) chain.
Proof.
  intros x z [p]; induction p as [x | x y z step _ tail].
  - exact (@PreOrder_Reflexive _ _ chain_preorder x).
  - exact (@PreOrder_Transitive _ _ chain_preorder x y z (Q_included x y step) tail).
Qed.

Example Cl_Q'_not_below : ~ preorder_inclusion (Cl Q') chain.
Proof. intro h; exact (h two one (inhabits (multi_R Q' two one I))). Qed.

(* Exercise 5.21(2). The identity into the free preorder is monotone,
   but 1 ≤ 3 is witnessed by a two-step path, not by a generator. *)
Definition g (x : point) := x.

Example maps_in_converse_counterexample :
  (∀ a b, U chain a b → reachable Q (g a) (g b)) /\
  ~ (∀ a b, U chain a b → Q (g a) (g b)).
Proof.
  split.
  - intros [] [] h; try contradiction; constructor;
      first [apply multi_refl | apply multi_R; exact I |
             exact (multi_step Q one two three I (multi_R Q two three I))].
  - intro pres; exact (pres one three I).
Qed.

End ThreeRelations.
