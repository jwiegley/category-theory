Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Structure.Monoidal.
Require Import Category.Structure.Monoidal.Strict.
Require Import Category.Structure.Monoidal.Braided.
Require Import Category.Structure.Monoidal.Symmetric.
Require Import Category.Construction.PROP.
Require Import Category.Construction.PROP.StrictPROP.
Require Import Category.Instance.FdVect.
Require Import Category.Instance.Field.
Require Import Category.Instance.Rng.
Require Import Category.Construction.PROP.Presentation.
Require Import Category.Instance.SignalFlow.Presentation.Equations.
Require Import Category.Instance.Matr.
Require Import Category.Theory.Algebra.Rig.
Require Import Stdlib.Arith.PeanoNat.
Require Import Category.Construction.Product.
Require Import Category.Construction.PROP.Functor.
Require Import Category.Instance.Matr.PROP.
Require Import Category.Construction.Subcategory.
Require Import Category.Instance.Rel.Rig.
Require Import Category.Instance.SignalFlow.Behavior.
Require Import Category.Instance.SignalFlow.Solutions.
Require Import Category.Construction.PROP.Term.

(** * Linear relations (Seven Sketches, §5.4.3, Exercise 5.85)

    We use [LinearRel] from Solutions: besides addition and left
    scaling we require the zero pair. Without it the empty relation
    satisfies both printed clauses, but cannot be a behavior. The
    composite is [comp_linear]: use the sum or scalar multiple of
    intermediate rows as witness. [LinearRepresentability] (#2309)
    and [LinearPresentation] below record the surrounding claims,
    not used or proved here. *)

Section LinearRelations.
Context (R : RigObject).
Local Abbreviation C := (RelR R).
Local Abbreviation M := (Mat R).
Local Abbreviation U := (RelR_Monoidal R).

Lemma diagonal_linear (m : nat) : LinearRel R (@id C m).
Proof.
  exact (linear_equiv R (symmetry (@fmap_id _ _ (matrix_graph R) m))
    (graph_linear R (@id M m))).
Qed.

Lemma braid_linear (a b : nat) : LinearRel R (@braid C (RelR_Braided R) a b).
Proof. exact (graph_linear R (Mat_braid R a b)). Qed.

Definition linear_sub : Subcategory C.
Proof.
  refine (@Build_Subcategory C (fun _ => unit)
    (fun _ _ _ _ P => LinearRel R P) _ _).
  - intros x y z _ _ _ f g. exact (comp_linear R f g).
  - intros x _. exact (diagonal_linear x).
Defined.

Lemma linear_wide : Wide C linear_sub.
Proof. intro x. exact tt. Qed.

Definition LinRel := Sub C linear_sub.
Local Abbreviation L := LinRel.
Definition wires (m : nat) : L := (m; tt).
Local Abbreviation forget := (Incl C linear_sub).

Definition lin_tensor : L ∏ L ⟶ L.
Proof.
  refine (@Build_Functor (L ∏ L) L (fun p => wires (`1 (fst p) + `1 (snd p)))
    (fun p q f => (parallel R `1 (fst f) `1 (snd f);
      parallel_linear R _ _ `2 (fst f) `2 (snd f))) _ _ _).
  - intros [a c] [b d] [f g] [h k] E.
    exact (@fmap_respects _ _ (rel_tensor R) (`1 a,`1 c) (`1 b,`1 d)
      (`1 f,`1 g) (`1 h,`1 k) E).
  - intros [a b]. exact (@fmap_id _ _ (rel_tensor R) (`1 a,`1 b)).
  - intros [a b] [c d] [e f] [g h] [i j].
    exact (@fmap_comp _ _ (rel_tensor R) (`1 a,`1 b) (`1 c,`1 d) (`1 e,`1 f)
      (`1 g,`1 h) (`1 i,`1 j)).
Defined.

Definition lin_iso {a b : L} (i : `1 a ≅[M] `1 b) : a ≅[L] b.
Proof.
  refine (@Build_Isomorphism L a b
    (to (graph_iso R i); graph_linear R (to i))
    (from (graph_iso R i); graph_linear R (from i)) _ _).
  - exact (iso_to_from (graph_iso R i)).
  - exact (iso_from_to (graph_iso R i)).
Defined.

Local Abbreviation T := (Mat_Monoidal R).
Definition lin_monoidal : @Monoidal L.
Proof.
  refine (@Build_Monoidal L (wires 0) lin_tensor
    (fun a => @lin_iso (wires (0 + `1 a)) a (@unit_left M T `1 a))
    (fun a => @lin_iso (wires (`1 a + 0)) a (@unit_right M T `1 a))
    (fun a b c => @lin_iso (wires ((`1 a + `1 b) + `1 c))
      (wires (`1 a + (`1 b + `1 c)))
      (@tensor_assoc M T `1 a `1 b `1 c)) _ _ _ _ _ _ _ _).
  - intros x y g. exact (@to_unit_left_natural C U _ _ `1 g).
  - intros x y g. exact (@from_unit_left_natural C U _ _ `1 g).
  - intros x y g. exact (@to_unit_right_natural C U _ _ `1 g).
  - intros x y g. exact (@from_unit_right_natural C U _ _ `1 g).
  - intros a b c d e h f g k. exact (@to_tensor_assoc_natural C U _ _ _ _ _ _ `1 f `1 g `1 k).
  - intros a b c d e h f g k. exact (@from_tensor_assoc_natural C U _ _ _ _ _ _ `1 f `1 g `1 k).
  - intros a b. exact (@triangle_identity C U `1 a `1 b).
  - intros a b c d. exact (@pentagon_identity C U `1 a `1 b `1 c `1 d).
Defined.

Local Abbreviation B := (RelR_Braided R).
Definition lin_braided : @BraidedMonoidal L.
Proof.
  refine (@Build_BraidedMonoidal L lin_monoidal
    (fun a b => (@braid C B `1 a `1 b; braid_linear `1 a `1 b)) _ _ _).
  - intros a b f c d g. exact (@braid_natural C B _ _ `1 f _ _ `1 g).
  - intros a b c. exact (@hexagon_identity C B `1 a `1 b `1 c).
  - intros a b c. exact (@hexagon_identity_sym C B `1 a `1 b `1 c).
Defined.

Definition lin_symmetric : @SymmetricMonoidal L.
Proof.
  refine (@Build_SymmetricMonoidal L lin_braided _).
  intros a b. exact (@braid_invol C (RelR_Symmetric R) `1 a `1 b).
Defined.

Definition wires_eta (a : L) : wires `1 a = a.
Proof. destruct a as [n []]. reflexivity. Defined.

Lemma wires_cast {m n : nat} (e : m = n) :
  fmap[forget] (match f_equal wires e in _ = t return wires m ~{L}~> t with eq_refl => id end)
  ≈[C] match e in _ = t return m ~{C}~> t with eq_refl => id end.
Proof. destruct e. reflexivity. Qed.

Lemma reflect_lin {a b : L} (f g : a ~{L}~> b) :
  fmap[forget] f ≈[C] fmap[forget] g → f ≈[L] g.
Proof. exact (fun E => E). Qed.

Definition lin_strict : @StrictMonoidal L.
Proof.
  refine (@Build_StrictMonoidal L lin_monoidal
    (fun a b c => f_equal wires (eq_sym (Nat.add_assoc `1 a `1 b `1 c)))
    wires_eta (fun a => eq_trans (f_equal wires (Nat.add_0_r `1 a)) (wires_eta a)) _ _ _).
  - intros a b c. apply reflect_lin.
    etransitivity; [|symmetry; exact (wires_cast (eq_sym (Nat.add_assoc `1 a `1 b `1 c)))].
    exact (@strict_assoc_to C (RelR_Strict R) `1 a `1 b `1 c).
  - intros [a []]. exact (@strict_unit_left_to C (RelR_Strict R) a).
  - intros [a []]. cbn [wires_eta]. rewrite eq_trans_refl_r.
    apply reflect_lin.
    etransitivity; [|symmetry; exact (wires_cast (Nat.add_0_r a))].
    exact (@strict_unit_right_to C (RelR_Strict R) a).
Defined.

Definition LinRel_PROP : PROP := {|
  prop_cat := L;
  prop_strict := lin_strict;
  prop_symmetric := lin_symmetric;
  prop_monoidal_coherence := eq_refl;
  prop_of_nat := wires;
  prop_unit_zero := eq_refl;
  prop_tensor_plus := fun _ _ => eq_refl
|}.

#[export] Instance LinRel_StrictPROP : @StrictPROP LinRel_PROP.
Proof.
  refine {| prop_of_nat_bijective := _ |}. intro x.
  refine {| unique_obj := `1 x; unique_property := wires_eta x; uniqueness := _ |}.
  intros n E. symmetry. exact (f_equal (fun a : L => `1 a) E).
Defined.

Definition linear_inclusion : PROPFunctor LinRel_PROP (RelR_PROP R).
Proof.
  refine (@Build_PROPFunctor LinRel_PROP (RelR_PROP R) forget (fun _ => eq_refl) _).
  intros a b c d f g.
  change (parallel R `1 f `1 g ∘[C] id ≈[C] id ∘[C] parallel R `1 f `1 g).
  rewrite id_left, id_right. reflexivity.
Defined.

Lemma linear_faithful : Faithful linear_inclusion.
Proof. exact (Incl_Faithful C linear_sub). Qed.

Local Abbreviation S := (SFGplus R).
Local Abbreviation H := (SFGplus_behavior R).
Definition behavior_lift : S ⟶ L.
Proof.
  refine (@Build_Functor S L wires
    (fun m n t => (behavior_plus R t; behavior_is_linear R t)) _ _ _).
  - intros m n f g E. exact (@fmap_respects S C H m n f g E).
  - intro m. exact (@fmap_id S C H m).
  - intros m n p f g. exact (@fmap_comp S C H m n p f g).
Defined.

Definition linear_behavior : PROPFunctor S LinRel_PROP.
Proof.
  refine (@Build_PROPFunctor S LinRel_PROP behavior_lift (fun _ => eq_refl) _).
  intros a b c d f g. exact (@pf_tensor S (RelR_PROP R) H a b c d f g).
Defined.

Theorem behavior_factors_through_LinRel {m n} (t : Term (plus_sig R) m n) :
  fmap[linear_inclusion] (fmap[linear_behavior] t) ≈[C] behavior_plus R t.
Proof. reflexivity. Qed.
End LinearRelations.

(** The two claims flanking Exercise 5.85 (printed p. 177) are
    statements, not hypotheses of the construction. See §5.5 and
    Bonchi, Sobociński and Zanasi, Interacting Hopf Algebras.
    Representability (#2309) asks for a term even for an arbitrary
    invariant predicate, not just a subspace given by generators.
    For the presentation we require bounded arities of the axioms
    (not of their consequences), so merely taking all true equations
    at every arity is not the requested presentation. *)
Definition LinearRepresentability (F : FieldObject) : Prop :=
  forall m n (P : RelHom F m n), LinearRel F P →
    exists t : Term (plus_sig F) m n,
      forall x y, iff (behavior_plus F t x y) (P x y).

Definition LinearPresentation (F : FieldObject) : Prop :=
  exists (E : EqSystem (plus_sig F)) (bound : nat),
    (forall m n f g, E m n f g → (m + n <= bound)%nat) /\
    (forall m n f g, E_R F m n f g → E m n (embed F f) (embed F g)) /\
    (forall m n (f g : Term (plus_sig F) m n),
      iff (TermEqW {| smt_sig := plus_sig F; smt_eqs := E |} f g)
        (forall x y, iff (behavior_plus F f x y) (behavior_plus F g x y))).

Check (LinRel_StrictPROP Nat_Rig).
Check (linear_faithful Nat_Rig).
Check (@behavior_factors_through_LinRel Nat_Rig).
Check (@behavior_factors_through_LinRel Q_Field).
