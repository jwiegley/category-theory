Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Skeleton.
Require Import Category.Construction.Opposite.
Require Import Category.Structure.Cartesian.
Require Import Category.Structure.Cocartesian.
Require Import Category.Structure.Cone.
Require Import Category.Structure.Limit.
Require Import Category.Structure.Limit.Preservation.
Require Import Category.Structure.Limit.Comparison.
Require Import Category.Structure.Limit.Product.
Require Import Category.Structure.Limit.Product.Finite.
Require Import Category.Structure.Limit.Coproduct.
Require Import Category.Structure.Thin.
Require Import Category.Structure.Lattice.Complete.
Require Import Category.Instance.Poset.
Require Import Category.Instance.Proset.
Require Import Category.Instance.Proset.Skeletal.
Require Import Stdlib.Classes.RelationClasses.
Require Import Stdlib.Relations.Relation_Definitions.

(** * Meets and joins in a preorder

    Fong and Spivak, Seven Sketches, §1.3.1 (printed pp. 24–25).
    A singleton product needs neither thinness nor a terminal object.
    In contrast, for a binary self-product the diagonal is in general
    only a section of the projection: a two-element set has a four-element
    square. Thinness makes the other composite an identity up to [≈].
    In [Proset P] these products and coproducts are meets and joins by
    [cartesian_product_IsGLB] and [cocartesian_coproduct_IsLUB].
    [Proset_Skeletal_iff_Antisymmetric] identifies the extra hypothesis
    for turning the resulting isomorphisms into object equalities. *)

(** ** Exercise 1.85: the identity leg is universal *)
Definition singleton_product {C : Category} (x : C) :
  IsIndexedProduct (fun _ : unit => x) x (fun _ => id).
Proof.
  constructor. intros c pi. exists (pi tt).
  - intros []. apply id_left.
  - intros u H. specialize (H tt). rewrite id_left in H. symmetry. exact H.
Defined.

Definition singleton_coproduct {C : Category} (x : C) :
  IsIndexedCoproduct (fun _ : unit => x) x (fun _ => id) :=
  @singleton_product (C^op) x.

Definition meet_singleton {C : Category} (x : C) {m : C} {proj : unit → (m ~> x)}
  (H : IsIndexedProduct (fun _ : unit => x) m proj) : m ≅ x :=
  iprod_unique_iso (fun _ : unit => x) m x proj (fun _ => id) H (singleton_product x).

Definition join_singleton {C : Category} (x : C) {j : C} {inj : unit → (x ~> j)}
  (H : IsIndexedCoproduct (fun _ : unit => x) j inj) : j ≅ x :=
  Isomorphism_Opposite (@meet_singleton (C^op) x j inj H).

Lemma meet_singleton_skeletal {C : Category} (x : C) (S : Skeletal C)
  {m : C} {proj : unit → (m ~> x)}
  (H : IsIndexedProduct (fun _ : unit => x) m proj) : m = x.
Proof. exact (S m x (meet_singleton x H)). Qed.

Lemma join_singleton_skeletal {C : Category} (x : C) (S : Skeletal C)
  {j : C} {inj : unit → (x ~> j)}
  (H : IsIndexedCoproduct (fun _ : unit => x) j inj) : j = x.
Proof. exact (S j x (join_singleton x H)). Qed.

(** The order reading: arbitrary bounds of the indicated kind, not a
    preselected operation. Antisymmetry is exactly [Poset]'s hypothesis. *)
Lemma meet_singleton_poset {X : Type} {R : relation X} (P : PreOrder R)
  (Anti : @Antisymmetric X eq eq_equiv R) (x m : X)
  (M : IsGLB R (fun _ : unit => x) m) : m = x.
Proof.
  exact (@meet_singleton_skeletal (Proset P) x (@Poset_Skeletal X R P Anti) m _
    (Proset_IsIndexedProduct P _ m M)).
Qed.

Lemma join_singleton_poset {X : Type} {R : relation X} (P : PreOrder R)
  (Anti : @Antisymmetric X eq eq_equiv R) (x j : X)
  (J : IsLUB R (fun _ : unit => x) j) : j = x.
Proof.
  exact (meet_singleton_poset (op_PreOrder P)
    (fun u v h k => Anti u v k h) x j J).
Qed.

(** ** Example 1.86: repetition *)
Definition meet_idempotent_thin {C : Category} {CP : @Cartesian C}
  (T : Thin C) (x : C) : x × x ≅ x :=
  thin_iso T exl (id △ id).

Definition join_idempotent_thin {C : Category} {CP : @Cocartesian C}
  (T : Thin C) (x : C) : x + x ≅ x :=
  Isomorphism_Opposite (@meet_idempotent_thin (C^op) CP (Thin_Opposite T) x).

(** Every preorder has these particular bounds, even if not all pairs
    have meets or joins. In a partial order any choices must equal [x]. *)
Definition repeated_meet {X : Type} {R : relation X} (P : PreOrder R) (x : X) :
  IsGLB R (pair_family x x) x.
Proof.
  split.
  - intros []; exact (@PreOrder_Reflexive X R P x).
  - intros n h. exact (h true).
Defined.

Definition repeated_join {X : Type} {R : relation X} (P : PreOrder R) (x : X) :
  IsLUB R (pair_family x x) x := repeated_meet (op_PreOrder P) x.

Lemma poset_idempotent {X : Type} {R : relation X} (P : PreOrder R)
  (Anti : @Antisymmetric X eq eq_equiv R) (x m j : X)
  (M : IsGLB R (pair_family x x) m) (J : IsLUB R (pair_family x x) j) :
  (m = x) * (j = x).
Proof.
  destruct (glb_unique R _ _ _ M (repeated_meet P x)) as [mx xm].
  destruct (lub_unique R _ _ _ J (repeated_join P x)) as [xj jx].
  exact (Anti m x mx xm, Anti j x jx xj).
Qed.

(** ** Restriction along a change of index

    [cone_reindex] restricts any cone. The restricted cone need not be
    limiting; its mediator into a chosen limit gives the comparison. *)
Section Reindex.
  Context {J' J C : Category} (K : J' ⟶ J) {F : J ⟶ C}
    (L : Limit F) (M : Limit (F ◯ K)).

  Definition limit_reindex : vertex_obj[L] ~{C}~> vertex_obj[M] :=
    limit_med (limit_is_alimit M) (cone_reindex K L).

  Lemma limit_reindex_leg (i : J') :
    cone_leg M i ∘ limit_reindex ≈ cone_leg L (K i).
  Proof. exact (limit_med_commutes (limit_is_alimit M) (cone_reindex K L) i). Qed.
End Reindex.

(** ** Proposition 1.91

    Subsets are comprehensions. Restrict the projections of the larger
    meet along inclusion; the smaller meet receives the induced arrow.
    Only these two meets are assumed. Reversing the order gives joins. *)
Definition meet_antitone_subset {X : Type} {R : relation X} (P : PreOrder R)
  {A B : X → Type} (incl : ∀ x, A x → B x) {m n : X}
  (M : IsGLB R (comprehension A) m) (N : IsGLB R (comprehension B) n) : R n m.
Proof.
  pose (L := Proset_Limit P (comprehension A) m M).
  pose (K := Proset_Limit P (comprehension B) n N).
  refine (unique_obj (iprod_ump (C:=Proset P) (comprehension A) L n _)).
  intros [x hx]. exact (iprod_proj (C:=Proset P) (comprehension B) K (x; incl x hx)).
Defined.

Definition join_monotone_subset {X : Type} {R : relation X} (P : PreOrder R)
  {A B : X → Type} (incl : ∀ x, A x → B x) {m n : X}
  (M : IsLUB R (comprehension A) m) (N : IsLUB R (comprehension B) n) : R m n :=
  meet_antitone_subset (op_PreOrder P) incl M N.
