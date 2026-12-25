Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Category.Monoid.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Morphisms.Stability.
Require Import Category.Theory.Kan.Extension.
Require Import Category.Theory.Shapes.
Require Import Category.Construction.Elements.
Require Import Category.Construction.Comma.Diagram.
Require Import Category.Construction.Quotient.
Require Import Category.Construction.Deloop.
Require Import Category.Functor.Hom.
Require Import Category.Instance.Cat.
Require Import Category.Instance.Cat.Pullback.
Require Import Category.Instance.StrictCat.
Require Import Category.Instance.One.
Require Import Category.Instance.Sets.
Require Import Category.Structure.SubobjectClassifier.

Generalizable All Variables.

(** * Restriction and pullback (Seven Sketches §3.5.3, Remark 3.100; #809)

    Do not confuse the two uses of "pullback": restriction is precomposition
    (Induced), whereas a pullback square is a limit of a cospan. Presenting a
    set-valued functor by #345's category of elements relates them:

       Elements (I ◯ F) --restriction_elements--> Elements I
              |                                      |
          Elements_proj                         Elements_proj
              |                                      |
              C ----------------- F ---------------> D.

    The ordinary categorical reading is StrictCat. We identify this apex
    with #337's FibreProduct by a strict isomorphism respecting BOTH legs,
    without UIP. Only applying #337's pullback theorem asks for ObjUIP D.

    The library's Cat instead identifies naturally isomorphic functors.
    Every square still has a mediator, unique up to natural isomorphism
    for triangles coherent with the given square. IsPullback forgets that
    coherence. We prove it when parallel base isomorphisms agree and refute
    the unrestricted claim: over a point, the two elements of the regular
    action of Z/2 become isomorphic only after mapping to Elements I.
    DiscreteFibration.v gives the discrete-opfibration correspondence. *)

(* A base isomorphism carrying the source element lifts to an isomorphism
   of pairs. Its inverse carries the target element by functoriality. *)
Definition elements_iso {D : Category} (I : D ⟶ Sets) {x y : Elements I} (i : `1 x ≅ `1 y)
    (e : fmap[I] (to i) (`2 x) ≈ `2 y) : x ≅ y.
Proof.
  unshelve refine (@Build_Isomorphism (Elements I) x y (to i; e) (from i; _) _ _).
  - rewrite <- e, <- (@fmap_comp _ _ I _ _ _ (from i) (to i) (`2 x)).
    etransitivity; [apply elements_respects_cond; apply iso_from_to | apply elements_id_cond].
  - exact (iso_to_from i).
  - exact (iso_from_to i).
Defined.

Section Restriction.
Context {C D : Category} (F : C ⟶ D) (I : D ⟶ Sets).
Local Abbreviation K := (I ◯ F).
Local Abbreviation π := (Elements_proj I).
Local Abbreviation ρ := (Elements_proj K).

Program Definition restriction_elements : Elements K ⟶ Elements I := {|
  fobj := fun x => (F (`1 x); `2 x);
  fmap := fun _ _ f => (fmap[F] (`1 f); `2 f)
|}.
Next Obligation. intros f g e. exact (@fmap_respects _ _ F _ _ _ _ e). Qed.
Next Obligation. apply fmap_comp. Qed.

Definition restriction_commutes_strict :
    F ∘[StrictCat] ρ ≈[StrictCat] π ∘[StrictCat] restriction_elements.
Proof.
  refine (@Build_strict_eq _ _ (F ◯ ρ) (π ◯ restriction_elements)
            (fun _ => eq_refl) _); intros; reflexivity.
Defined.

Local Abbreviation FP := (FibreProduct F π).

Definition restriction_to_fibre_product : Elements K ⟶ FP :=
  FP_med F π ρ restriction_elements restriction_commutes_strict.

Definition restriction_pair (x : FP) : Elements K.
Proof.
  destruct x as [[c [d t]] p]; simpl in p; destruct p. exact (c; t).
Defined.

Definition fibre_product_to_restriction : FP ⟶ Elements K.
Proof.
  unshelve refine (@Build_Functor FP (Elements K) restriction_pair (fun x y g => _) _ _ _).
  - destruct x as [[c [d t]] p], y as [[c' [d' t']] q]; simpl in p, q; destruct p, q.
    exists (fst ``g). simpl.
    etransitivity; [apply elements_respects_cond; exact (`2 g) | exact (`2 (snd ``g))].
  - intros [[c [d t]] p] [[c' [d' t']] q] f g e; simpl in p, q; destruct p, q.
    exact (fst e).
  - intros [[c [d t]] p]; simpl in p; destruct p; simpl; reflexivity.
  - intros [[c [d t]] p] [[c' [d' t']] q] [[c'' [d'' t'']] r] f g.
    simpl in p, q, r; destruct p, q, r; simpl; reflexivity.
Defined.

Definition restriction_fibre_product_iso : Elements K ≅[StrictCat] FP.
Proof.
  refine (@Build_Isomorphism StrictCat _ _ restriction_to_fibre_product
            fibre_product_to_restriction _ _).
  - unshelve refine (@Build_strict_eq _ _
      (restriction_to_fibre_product ◯ fibre_product_to_restriction) Id _ _).
    + intros [[c [d t]] p]; simpl in p; destruct p; reflexivity.
    + intros [[c [d t]] p] [[c' [d' t']] q] f; simpl in p, q; destruct p, q.
      split; [reflexivity | exact (`2 f)].
  - unshelve refine (@Build_strict_eq _ _
      (fibre_product_to_restriction ◯ restriction_to_fibre_product) Id _ _).
    + intros [c t]; reflexivity.
    + intros [c t] [c' t'] f; simpl; reflexivity.
Defined.

Theorem restriction_is_elements_pullback_strict (uip : ObjUIP D) :
    @IsPullback StrictCat C (Elements I) D F π
      (Elements (@Induced C D F Sets I)) ρ restriction_elements.
Proof.
  exact (is_pullback_precompose_iso restriction_fibre_product_iso
    (FP_med_fst F π ρ restriction_elements restriction_commutes_strict)
    (FP_med_snd F π ρ restriction_elements restriction_commutes_strict)
    (FibreProduct_IsPullback F π uip)).
Qed.

Definition restriction_commutes :
    F ∘[Cat] ρ ≈[Cat] π ∘[Cat] restriction_elements.
Proof. exists (fun _ => iso_id); intros; simpl; now rewrite id_left, id_right. Defined.

Section Mediation.
Context {Q : Category} (q1 : Q ⟶ C) (q2 : Q ⟶ Elements I)
        (s : F ◯ q1 ≈ π ◯ q2).

(* Move the second leg's element back along the specified isomorphism.
   The first triangle is identity; the second lies over s itself. *)
Definition restriction_mediator : Q ⟶ Elements K.
Proof using s.
  unshelve refine (@Build_Functor Q (Elements K)
    (fun x => (q1 x; fmap[I] (from (`1 s x)) (`2 (q2 x))))
    (fun x y f => (fmap[q1] f; _)) _ _ _).
  - etransitivity.
    + symmetry. exact (@fmap_comp _ _ I _ _ _ (fmap[F] (fmap[q1] f))
                         (from (`1 s x)) (`2 (q2 x))).
    + transitivity (fmap[I] (from (`1 s y) ∘ `1 (fmap[q2] f)) (`2 (q2 x))).
      * apply (elements_respects_cond I). exact (fun_equiv_fmap_from s x y f).
      * eapply (elements_comp_cond I); [exact (`2 (fmap[q2] f)) | reflexivity].
  - intros x y f g e; exact (@fmap_respects _ _ q1 _ _ f g e).
  - intro x; apply fmap_id.
  - intros x y z f g; apply fmap_comp.
Defined.

Definition restriction_mediator_fst : ρ ◯ restriction_mediator ≈ q1.
Proof.
  exists (fun _ => iso_id). intros; simpl; now rewrite id_left, id_right.
Defined.

Definition restriction_mediator_snd : restriction_elements ◯ restriction_mediator ≈ q2.
Proof.
  unshelve refine (existT _ (fun x => elements_iso I
    (x:=restriction_elements (restriction_mediator x)) (y:=q2 x) (`1 s x) _) _).
  - simpl.
    rewrite <- (@fmap_comp _ _ I _ _ _ (to (`1 s x)) (from (`1 s x)) (`2 (q2 x))).
    etransitivity; [apply elements_respects_cond; apply iso_to_from | apply elements_id_cond].
  - intros x y f. exact (`2 s x y f).
Defined.

(* The two triangles must recover s, not just be separately invertible. *)
Definition RestrictionCoherent (u : Q ⟶ Elements K)
    (l : ρ ◯ u ≈ q1) (r : restriction_elements ◯ u ≈ q2) :=
  ∀ x, to (`1 s x) ∘ fmap[F] (to (`1 l x)) ≈ `1 (to (`1 r x)).

Lemma restriction_mediator_coherent :
    RestrictionCoherent restriction_mediator restriction_mediator_fst restriction_mediator_snd.
Proof. intro x; simpl; now rewrite fmap_id, id_right. Qed.

Definition restriction_mediator_unique (u : Q ⟶ Elements K)
    (l : ρ ◯ u ≈ q1) (r : restriction_elements ◯ u ≈ q2)
    (coh : RestrictionCoherent u l r) : u ≈ restriction_mediator.
Proof.
  unshelve refine (existT _ (fun x => elements_iso K (x:=u x)
    (y:=restriction_mediator x) (`1 l x) _) _).
  - simpl. symmetry.
    transitivity (fmap[I] (from (`1 s x) ∘ `1 (to (`1 r x))) (`2 (u x))).
    + symmetry; eapply (elements_comp_cond I); [exact (`2 (to (`1 r x))) | reflexivity].
    + apply (elements_respects_cond I).
      rewrite <- (coh x), comp_assoc, iso_from_to; apply id_left.
  - intros x y f; exact (`2 l x y f).
Defined.

Theorem restriction_coherent_ump :
    ∃! u : Q ⟶ Elements K,
      ∃ (l : ρ ◯ u ≈ q1) (r : restriction_elements ◯ u ≈ q2), RestrictionCoherent u l r.
Proof.
  refine {| unique_obj := restriction_mediator;
            unique_property := (restriction_mediator_fst;
                                 (restriction_mediator_snd; restriction_mediator_coherent)) |}.
  intros u [l [r coh]]. symmetry; exact (restriction_mediator_unique u l r coh).
Qed.

End Mediation.

Theorem restriction_is_elements_pullback
    (rigid : ∀ (a b : D) (i j : a ≅ b), to i ≈ to j) :
    @IsPullback Cat C (Elements I) D F π
      (Elements (@Induced C D F Sets I)) ρ restriction_elements.
Proof.
  constructor.
  - exact restriction_commutes.
  - intros Q q1 q2 s. pose (m := restriction_coherent_ump q1 q2 s).
    destruct (unique_property m) as [l [r _]].
    refine {| unique_obj := unique_obj m; unique_property := (l, r) |}.
    intros u [l' r']; apply (uniqueness m); exists l', r'.
    intro x. exact (rigid _ _
      (iso_compose (`1 s x) (fobj_iso F _ _ (`1 l' x)))
      (fobj_iso π _ _ (`1 r' x))).
Qed.

End Restriction.

(** ** Counterexample to uniqueness in Cat

    The two point functors to the restricted elements have identical first
    legs. Their second legs are isomorphic via translation by true, but a
    morphism in the restricted elements could only translate by false. *)
Section Counterexample.
Local Abbreviation B := (Deloop Bool_Xor).
Local Abbreviation F := (@Point B ttt).
Local Abbreviation I := (Curried_Hom B ttt).
Local Abbreviation R := (restriction_elements F I).
Local Abbreviation ρ := (Elements_proj (I ◯ F)).

Definition xor_element (b : bool) : _1 ⟶ Elements (I ◯ F) :=
  @Point (Elements (I ◯ F)) (ttt; b).

Lemma xor_translation : R ◯ xor_element false ≈ R ◯ xor_element true.
Proof.
  assert (i : @Isomorphism (Elements I) (ttt; false) (ttt; true)).
  { unshelve refine (@Build_Isomorphism (Elements I) _ _ (true; _) (true; _) _ _);
      reflexivity. }
  exists (fun _ => i). intros x y f.
  change (id ≈ from i ∘ id ∘ to i).
  rewrite id_right; symmetry; apply iso_from_to.
Qed.

Theorem restriction_not_always_Cat_pullback :
    ¬ @IsPullback Cat _1 (Elements I) B F (Elements_proj I)
        (Elements (I ◯ F)) ρ R.
Proof.
  intro pb.
  pose (q := xor_element true).
  assert (s : F ◯ (ρ ◯ q) ≈ Elements_proj I ◯ (R ◯ q)).
  { exists (fun _ => iso_id); intros; reflexivity. }
  pose (m := is_pullback_ump pb _1 (ρ ◯ q) (R ◯ q) s).
  assert (e : xor_element false ≈ xor_element true).
  { transitivity (unique_obj m).
    - symmetry; apply (uniqueness m); split; [apply one_functors_equiv | exact xor_translation].
    - apply (uniqueness m); split; reflexivity. }
  pose proof (`2 (to (`1 e ttt))) as impossible.
  discriminate impossible.
Qed.

End Counterexample.
