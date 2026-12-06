Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Structure.Complete.
Require Import Category.Instance.Proset.
Require Export Category.Instance.Proset.Limit.
Require Import Stdlib.Classes.RelationClasses.
Require Import Stdlib.Relations.Relation_Definitions.

(** * Meets from joins, and joins from meets

    Awodey, §6.3, Definition 6.8 (p. 137); Fong & Spivak, §2.5.2,
    Proposition 2.96 (p. 72). A lower bound of a family is an element
    together with its comparisons to every member. The join of these
    elements is the meet of the original family. This argument uses no
    antisymmetry and no choice. In particular the chosen joins of a
    quantale suffice: neither its multiplication nor its unit is needed. *)

(** The bound argument also works when inequalities carry data in [Type],
    as they do for the order of a setoid lattice. Read a comprehension
    as an indexed family: return the point and forget its witness. The
    pattern match keeps both universe levels polymorphic. *)
Definition comprehension {A : Type} (P : A → Type) (b : { x : A & P x }) : A :=
  let (x, _) := b in x.

Definition lower_bounds {A : Type} (R : A → A → Type) {I : Type} (f : I → A) :=
  comprehension (fun x => ∀ i, R x (f i)).

Lemma join_lower_bounds_spec {A : Type} (R : A → A → Type) {I : Type}
  (f : I → A) (m : A)
  (upper : ∀ b, R (lower_bounds R f b) m)
  (least : ∀ x, (∀ b, R (lower_bounds R f b) x) → R m x) :
  (∀ i, R m (f i)) * (∀ x, (∀ i, R x (f i)) → R x m).
Proof.
  split.
  - intro i. apply least. intros [x h]. exact (h i).
  - intros x h. exact (upper (x; h)).
Qed.

(** [HasAllJoins] and [HasAllMeets] are the existing chosen operations
    from [Instance.Proset.Limit]. Dualizing the construction exchanges
    the roles of upper and lower bounds, not the order in the conclusion.
    The index of the given operation must fit the carrier of possible
    bounds. It may be strictly larger than that carrier. *)
Definition all_meets_of_joins@{a j +} {A : Type@{a}} {R : relation A}
  (J : HasAllJoins@{a _ _ j _ _} R) : HasAllMeets R.
Proof.
  intros I f. pose (s := J _ (lower_bounds R f)).
  exists (comprehension _ s). destruct s as [m [upper least]].
  exact (join_lower_bounds_spec R f m upper least).
Defined.

Definition all_joins_of_meets@{a j +} {A : Type@{a}} {R : relation A}
  (M : HasAllMeets@{a _ j _ _} R) : HasAllJoins R :=
  all_meets_of_joins (R:=op_rel R) M.

Definition complete_iff_cocomplete@{a j +} {A : Type@{a}} (R : relation A) :
  HasAllMeets@{a _ j _ _} R ↔ HasAllJoins@{a _ _ j _ _} R :=
  (@all_joins_of_meets A R, @all_meets_of_joins A R).

(** The two round trips preserve the selected value pointwise only up to
    mutual precedence in general. In a poset, apply antisymmetry. *)
Lemma meet_round_trip {A : Type} {R : relation A} (M : HasAllMeets R)
  {I : Type} (f : I → A) :
  let m := comprehension _ (M I f) in
  let n := comprehension _ (all_meets_of_joins (all_joins_of_meets M) I f) in
  R m n * R n m.
Proof.
  destruct (M I f) as [m hm], (all_meets_of_joins (all_joins_of_meets M) I f) as [n hn].
  exact (glb_unique R f m n hm hn).
Qed.

Definition join_round_trip {A : Type} {R : relation A} (J : HasAllJoins R)
  {I : Type} (f : I → A) :
  let j := comprehension _ (J I f) in
  let k := comprehension _ (all_joins_of_meets (all_meets_of_joins J) I f) in
  R k j * R j k := meet_round_trip (R:=op_rel R) J f.

(** Completeness and cocompleteness of the *same* thin category, not the
    definitional equality of cocompleteness with completeness of its dual. *)
Definition proset_complete_iff_cocomplete@{a i h r +} {A : Type@{a}}
  {R : relation A} (P : PreOrder R) :
  @Complete@{r i h a} (Proset P) ↔ @Cocomplete@{r i h a} (Proset P).
Proof.
  split; intro h.
  - apply (snd (proset_Cocomplete_iff_all_joins P)), all_joins_of_meets.
    exact (fst (proset_Complete_iff_all_meets P) h).
  - apply (snd (proset_Complete_iff_all_meets P)), all_meets_of_joins.
    exact (fst (proset_Cocomplete_iff_all_joins P) h).
Defined.
