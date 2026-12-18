Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Kan.Extension.
Require Import Category.Theory.Equivalence.
Require Import Category.Construction.Opposite.
Require Import Category.Construction.Comma.
Require Import Category.Functor.Opposite.
Require Import Category.Functor.Diagonal.
Require Import Category.Instance.Discrete.
Require Import Category.Instance.Fun.
Require Import Category.Instance.Two.
Require Import Category.Instance.Proset.Closure.
Require Import Category.Instance.One.
Require Import Category.Instance.Two.Predicates.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Powerset.
Require Import Category.Instance.Sets.Products.
Require Import Category.Instance.Powerset.
Require Import Category.Instance.Powerset.Quantifier.
Require Import Category.Structure.Thin.
Require Import Category.Structure.Cone.
Require Import Category.Structure.Limit.
Require Import Category.Structure.Limit.Preservation.
Require Import Category.Structure.Limit.Kan.Pointwise.

(** * Set functions and two-valued Kan extensions (Mac Lane X.3 Ex 1)

    A truth table on a discrete category is a decidable subset. Use the
    existing truth-set construction on objects and the existing powerset of
    Prop-valued subsets. The equivalence with *all* subsets requires a
    choice of truth value for each predicate; the pushforwards only need
    decisions for the direct and dual image predicates, respectively. *)

Local Definition two_of_dec (P : Prop) (d : {P} + {~ P}) : _2 :=
  if d then TwoY else TwoX.

Local Lemma two_of_dec_true (P : Prop) (d : {P} + {~ P}) :
  two_of_dec P d = TwoY <-> P.
Proof. destruct d; simpl; split; congruence. Qed.

Local Definition two_entailment (x y : _2) :
  (x ~{_2}~> y) ↔ (x = TwoY → y = TwoY).
Proof.
  split.
  - intros f; destruct f; congruence.
  - intros H; destruct x, y; try constructor; discriminate (H eq_refl).
Defined.

Section TruthTables.
Context (X : Type).
Local Abbreviation SubX := (Subsets (Sets_discrete X)).
Local Abbreviation Pred := [DiscreteCat X, _2].

Definition two_of_subset (S : SubX) (d : ∀ x, {S x} + {~ S x}) : Pred :=
  @DiscreteCat_Functor X _2 (fun x => @two_of_dec (S x) (d x)).

Lemma two_of_subset_truth (S : SubX) (d : ∀ x, {S x} + {~ S x}) :
  two_truth_set (two_of_subset S d) ≈ S.
Proof. intro x; exact (@two_of_dec_true (S x) (d x)). Qed.

Definition two_truth_set_decidable (T : Pred) (x : X) :
  {two_truth_set T x} + {~ two_truth_set T x}.
Proof.
  change ({T x = TwoY} + {T x <> TwoY}); destruct (T x);
    [right; discriminate | left; reflexivity].
Defined.

(** Any decision procedure gives the same table up to isomorphism.
    In particular, [two_truth_set_decidable] needs no extra principle. *)
Definition two_table_roundtrip (T : Pred)
  (d : ∀ x, {two_truth_set T x} + {~ two_truth_set T x}) :
  T ≅[Pred] two_of_subset (two_truth_set T) d.
Proof.
  pose (e := two_of_subset_truth (two_truth_set T) d).
  exact (thin_iso (@Thin_Fun (DiscreteCat X) _2 (@Two_thin))
    (snd (two_truth_set_order _ _) (fun x => proj2 (e x)))
    (snd (two_truth_set_order _ _) (fun x => proj1 (e x)))).
Defined.

#[local] Obligation Tactic := idtac.
Program Definition two_truth_functor : Pred ⟶ SubX := {|
  fobj := two_truth_set;
  fmap := fun p q f => fst (two_truth_set_order p q) f
|}.
Next Obligation. intros x y f g E; exact I. Qed.
Next Obligation. intros; exact I. Qed.
Next Obligation. intros; exact I. Qed.

Context (dec : ∀ P : Prop, {P} + {~ P}).
Program Definition subset_truth_functor : SubX ⟶ Pred := {|
  fobj := fun S => two_of_subset S (fun x => dec (S x));
  fmap := fun S T h => snd (two_truth_set_order _ _) (fun x hx => _)
|}.
Next Obligation.
  intros S T h x hx.
  apply (proj2 (@two_of_dec_true (T x) (dec (T x)))), (h x).
  exact (proj1 (@two_of_dec_true (S x) (dec (S x))) hx).
Qed.
Next Obligation. intros S T f g E; apply Thin_Fun; exact (@Two_thin). Qed.
Next Obligation. intros; apply Thin_Fun; exact (@Two_thin). Qed.
Next Obligation. intros; apply Thin_Fun; exact (@Two_thin). Qed.

Definition two_powerset_equivalence : EquivalenceOfCategories two_truth_functor.
Proof using dec.
  unshelve refine {| quasi_inverse := subset_truth_functor |}.
  - exists (fun S => subsets_iso_of_equiv (two_of_subset_truth S (fun x => dec (S x)))).
    intros; exact I.
  - exists (fun p => two_table_roundtrip p (fun x => dec (two_truth_set p x))).
    intros; apply Thin_Fun; exact (@Two_thin).
Defined.
End TruthTables.

(** At y the comma objects are pairs of x with k x = y (or its
    reverse). A cocone must take every true entry to truth, hence the
    existential. A cone with true vertex requires every entry to be true,
    hence the universal. Thinness supplies coherence and uniqueness. *)
(** [Powerset_Prop_obj] stores Prop-valued predicates and requires its
    carrier level strictly above Set. Even a Set-sized carrier such as
    bool is used cumulatively at this higher level. *)
Section Fibres.
Universe o.
Constraint Set < o.
Context {X Y : Type@{o}} (k : X → Y) (T : DiscreteCat X ⟶ _2).
Local Abbreviation K := (@DiscreteCat_Functor X (DiscreteCat Y) k).
Definition kan_set_map : SetoidMorphism@{o o} (Sets_discrete X) (Sets_discrete Y).
Proof using k.
  refine (@Build_SetoidMorphism X (eq_Setoid X) Y (eq_Setoid Y) k _).
  intros x y []; reflexivity.
Defined.
Local Abbreviation Im := (Powerset_Prop_image kan_set_map (two_truth_set T)).
Local Abbreviation CoIm := (Powerset_Prop_dual kan_set_map (two_truth_set T)).

Section Direct.
Context (d : ∀ y : Y, {Im y} + {~ Im y}).
Local Abbreviation L := (two_of_subset Y Im d).

Definition two_image_comma_colimit (y : Y) : Colimit (@lan_comma_diagram _ _ K _2 T y).
Proof using d.
  pose (D := @lan_comma_diagram _ _ K _2 T y).
  unshelve refine (@Build_Limit _ _ (D^op)
    (@Build_Cone _ (_2^op) (D^op) (L y) (@Build_ACone _ (_2^op) (L y) (D^op) _ _)) _).
  - intros [[x t] e]; destruct t.
    apply (snd (two_entailment _ _)); intro h.
    apply (proj2 (@two_of_dec_true (Im y) (d y))).
    apply Powerset_squash_intro; exists x; split; assumption.
  - intros; apply Two_thin.
  - intro N; unshelve refine {| unique_obj := snd (two_entailment (L y) vertex_obj[N]) _ |}.
    + intros h. apply (proj1 (@two_of_dec_true (Im y) (d y))) in h.
      (* Eliminate the squashed image witness into a proposition. *)
      apply h; intros [x [hx he]].
      exact (fst (two_entailment _ _) (cocone_inj N (existT _ (x, ttt) he)) hx).
    + intros; apply Two_thin.
    + intros; apply Two_thin.
Defined.

Definition two_direct_image_lan : LocalLeftKan K T :=
  @Pointwise_LocalLeftKan _ _ K _2 T two_image_comma_colimit.

Lemma two_lan_is_direct_image :
  two_truth_set (@LocalLan _ _ K _2 T two_direct_image_lan) ≈ Im.
Proof using d. exact (two_of_subset_truth Y Im d). Qed.
End Direct.

Section Dual.
Context (d : ∀ y : Y, {CoIm y} + {~ CoIm y}).
Local Abbreviation R := (two_of_subset Y CoIm d).

Definition two_dual_image_comma_limit (y : Y) : Limit (@ran_comma_diagram _ _ K _2 T y).
Proof using d.
  pose (D := @ran_comma_diagram _ _ K _2 T y).
  unshelve refine (@Build_Limit _ _ D
    (@Build_Cone _ _ _ (R y) (@Build_ACone _ _ _ _ _ _)) _).
  - intros [[t x] e]; destruct t.
    apply (snd (two_entailment _ _)); intro h.
    exact (proj1 (@two_of_dec_true (CoIm y) (d y)) h x (eq_sym e)).
  - intros; apply Two_thin.
  - intro N; unshelve refine {| unique_obj := snd (two_entailment vertex_obj[N] (R y)) _ |}.
    + intro h; apply (proj2 (@two_of_dec_true (CoIm y) (d y))).
      intros x e.
      exact (fst (two_entailment _ _) (cone_leg N (existT _ (ttt, x) (eq_sym e))) h).
    + intros; apply Two_thin.
    + intros; apply Two_thin.
Defined.

Definition two_dual_image_ran : LocalRightKan K T :=
  @Pointwise_LocalRightKan _ _ K _2 T two_dual_image_comma_limit.

Lemma two_ran_is_dual_image :
  two_truth_set (@LocalRan _ _ K _2 T two_dual_image_ran) ≈ CoIm.
Proof using d. exact (two_of_subset_truth Y CoIm d). Qed.
End Dual.
End Fibres.
