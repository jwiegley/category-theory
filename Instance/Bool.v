Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Instance.Sets.
Require Import Category.Theory.Concrete.
Require Import Category.Structure.Lattice.
Require Import Category.Structure.Lattice.Lift.
Require Import Category.Instance.Sets.Classifier.
Require Export Category.Structure.BooleanAlgebra.

(** * The category of Boolean algebras (Awodey, §2.2)

    An arrow preserves the four bounded-lattice operations.  Preservation of
    complement is a consequence, not an additional field.  Arrows are
    equivalent when their underlying setoid maps agree pointwise. *)
Record BooleanHom@{o p q} (A B : BooleanAlgebra@{o p q}) := {
  boolean_map :> SetoidMorphism@{o p} (sl_setoid A) (sl_setoid B);
  boolean_map_bot : boolean_map (sl_bot A) ≈ sl_bot B;
  boolean_map_top : boolean_map (sl_top A) ≈ sl_top B;
  boolean_map_join : ∀ x y, boolean_map (sl_join A x y) ≈
                             sl_join B (boolean_map x) (boolean_map y);
  boolean_map_meet : ∀ x y, boolean_map (sl_meet A x y) ≈
                             sl_meet B (boolean_map x) (boolean_map y)
}.
Arguments boolean_map {A B} _.
Arguments boolean_map_bot {A B} _.
Arguments boolean_map_top {A B} _.
Arguments boolean_map_join {A B} _ _ _.
Arguments boolean_map_meet {A B} _ _ _.

Lemma boolean_map_monotone@{o p q +} {A B : BooleanAlgebra@{o p q}} (f : BooleanHom A B) (x y : carrier A) :
  lattice_le A x y → lattice_le B (f x) (f y).
Proof. unfold lattice_le; intro h; rewrite <- boolean_map_meet, h; reflexivity. Qed.

Lemma boolean_map_compl@{o p q +} {A B : BooleanAlgebra@{o p q}} (f : BooleanHom A B) (x : carrier A) :
  f (ba_compl A x) ≈ ba_compl B (f x).
Proof.
  apply ba_compl_unique.
  - rewrite <- boolean_map_meet, ba_meet_compl; apply boolean_map_bot.
  - rewrite <- boolean_map_join, ba_join_compl; apply boolean_map_top.
Qed.

#[local] Obligation Tactic := idtac.

(** Compare the maps pointwise, as for monotone maps in [Pos].  The
    hom-setoid of [Sets] identifies the carrier and equivalence universes;
    the pointwise relation itself needs no such identification. *)
#[export] Program Instance BooleanHom_Setoid@{o p q +}
  {A B : BooleanAlgebra@{o p q}} : Setoid@{p p} (BooleanHom A B) := {|
  equiv := fun f g => ∀ x, boolean_map f x ≈ boolean_map g x
|}.
Next Obligation.
  intros A B; constructor.
  - intros f x; reflexivity.
  - intros f g h x; symmetry; apply h.
  - intros f g k h j x; transitivity (g x); [apply h|apply j].
Qed.

Definition boolean_id@{o p q +} (A : BooleanAlgebra@{o p q}) : BooleanHom A A.
Proof.
  unshelve refine {| boolean_map := setoid_morphism_id |}; intros; reflexivity.
Defined.

Definition boolean_compose@{o p q +} {A B C : BooleanAlgebra@{o p q}} (g : BooleanHom B C)
  (f : BooleanHom A B) : BooleanHom A C.
Proof.
  unshelve refine {| boolean_map := setoid_morphism_compose (boolean_map g) (boolean_map f) |};
    cbn; intros.
  - rewrite (boolean_map_bot f); apply boolean_map_bot.
  - rewrite (boolean_map_top f); apply boolean_map_top.
  - rewrite (boolean_map_join f); apply boolean_map_join.
  - rewrite (boolean_map_meet f); apply boolean_map_meet.
Defined.

(** Objects retain the carrier, equivalence and auxiliary lattice universes
    of [BooleanAlgebra]; none of the three needs to equal another. *)
Program Definition Bool@{o p q s +} : Category@{s p p} := {|
  obj := BooleanAlgebra@{o p q}; hom := BooleanHom@{o p q}; homset := @BooleanHom_Setoid;
  id := @boolean_id; compose := @boolean_compose
|}.
Next Obligation.
  intros A B C g g' hg f f' hf x.
  transitivity (g (f' x)); [apply (proper_morphism (boolean_map g)), hf|apply hg].
Qed.
Next Obligation. intros A B f x; reflexivity. Qed.
Next Obligation. intros A B f x; reflexivity. Qed.
Next Obligation. intros A B C D f g h x; reflexivity. Qed.
Next Obligation. intros A B C D f g h x; reflexivity. Qed.

(** Truth values: the existing [Bool_Lattice] with Boolean negation.  Its
    native equivalence lives in [Set].  Lift the lattice, not its elements,
    so [Two_Boolean] is available in the same [Bool] as a full powerset. *)
Definition Two_Boolean@{u s} : BooleanAlgebra@{u u u}.
Proof.
  unshelve refine {| ba_lattice := SetoidLattice_Lift@{Set u} Bool_Lattice;
    ba_compl := SetoidMorphism_Lift@{Set u} Sets_negb@{Set s} |}.
  - intros [] [] []; reflexivity.
  - intros []; reflexivity.
  - intros []; reflexivity.
Defined.
