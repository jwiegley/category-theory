Require Import Category.Lib.
Require Import Category.Lib.TList.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Theory.Morphisms.Classes.
Require Import Category.Theory.Morphisms.Inverted.
Require Import Category.Construction.Subcategory.
Require Import Category.Construction.Reflective.
Require Import Category.Construction.Localization.
Require Import Category.Construction.Localization.Universal.
Require Import Category.Construction.Quotient.
Require Import Category.Construction.Fractions.
Require Import Category.Construction.Deloop.
Require Import Category.Functor.Construction.Postcompose.
Require Import Category.Structure.Groupoid.
Require Import Category.Instance.Fun.

Generalizable All Variables.

(** * The category of functors inverting a class of morphisms *)

(* nLab: https://ncatlab.org/nlab/show/localization
   Mathlib: CategoryTheory/MorphismProperty/IsInvertedBy.lean

   [FunctorsInverting W D] is the full subcategory of [C, D] on the functors
   that send every morphism of W to an isomorphism.  An object carries its
   inverses as data, and its morphisms are compared as natural
   transformations.  Objects that differ only in the inverses are therefore
   isomorphic, by [Full_membership_iso]. *)

Section Inverting.

Context {C : Category}.
Context (W : MorphismClass C).
Context (D : Category).

Definition FunctorsInvertingSub : Subcategory ([C, D]) :=
  @Build_Subcategory ([C, D])
    (fun F => IsInvertedBy W F)
    (fun _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ _ _ _ _ => I)
    (fun _ _ => I).

Definition FunctorsInverting : Category := Sub ([C, D]) FunctorsInvertingSub.

Definition FunctorsInverting_Full : Subcategory.Full ([C, D]) FunctorsInvertingSub :=
  fun _ _ _ _ _ => I.

Definition FunctorsInverting_Incl : FunctorsInverting ⟶ [C, D] :=
  Incl ([C, D]) FunctorsInvertingSub.

Definition FunctorsInverting_Incl_Full : Functor.Full FunctorsInverting_Incl :=
  Full_Implies_Full_Functor _ _ FunctorsInverting_Full.

Definition FunctorsInverting_Incl_Faithful : Functor.Faithful FunctorsInverting_Incl :=
  Incl_Faithful _ _.

Lemma FunctorsInverting_Replete : Replete ([C, D]) FunctorsInvertingSub.
Proof.
  intros F H G i.
  exists (inverted_nat_iso (iso_equiv i) H).
  exact (I, I).
Defined.

Definition FunctorsInverting_mk (F : C ⟶ D) (H : IsInvertedBy W F) :
  FunctorsInverting := existT (sobj _ FunctorsInvertingSub) F H.

Lemma FunctorsInverting_hom_iff {F G : FunctorsInverting} (s t : F ~> G) :
  s ≈ t ↔ fmap[FunctorsInverting_Incl] s ≈ fmap[FunctorsInverting_Incl] t.
Proof. split; intro E; exact E. Qed.

End Inverting.

(** ** Postcomposition *)

Program Definition FunctorsInverting_Postcompose {C D E : Category}
  (W : MorphismClass C) (G : D ⟶ E) :
  FunctorsInverting W D ⟶ FunctorsInverting W E := {|
  fobj := fun F => FunctorsInverting_mk W E (G ◯ `1 F)
                     (inverted_postcompose G (`2 F));
  fmap := fun F F' s => (fmap[Postcompose G] (`1 s); I)
|}.
Next Obligation. repeat intro; simpl in *; apply fmap_respects; auto. Qed.
Next Obligation. reflexivity. Qed.
Next Obligation. apply fmap_comp. Qed.

(* Naturally isomorphic functors G induce naturally isomorphic
   postcompositions. *)
#[export] Instance FunctorsInverting_Postcompose_respects {C D E : Category}
  (W : MorphismClass C) :
  Proper (equiv ==> equiv) (@FunctorsInverting_Postcompose C D E W).
Proof.
  intros G G' [i N].
  unshelve eexists.
  - intro F.
    unshelve refine (@Build_Isomorphism (FunctorsInverting W E) _ _ _ _ _ _).
    + unshelve refine (_; I).
      unshelve refine (@Build_Transform' C E (G ◯ `1 F) (G' ◯ `1 F) (fun x => to (i (fobj[`1 F] x))) _).
      intros x y f; simpl.
      rewrite (N _ _ (fmap[`1 F] f)), !comp_assoc, iso_to_from, id_left.
      reflexivity.
    + unshelve refine (_; I).
      unshelve refine (@Build_Transform' C E (G' ◯ `1 F) (G ◯ `1 F) (fun x => from (i (fobj[`1 F] x))) _).
      intros x y f; simpl.
      rewrite (N _ _ (fmap[`1 F] f)), <- !comp_assoc, iso_to_from, id_right.
      reflexivity.
    + intro x; simpl; rewrite !fmap_id; apply iso_to_from.
    + intro x; simpl; rewrite !fmap_id; apply iso_from_to.
  - intros F F' s x; simpl.
    exact (N _ _ (transform[`1 s] x)).
Defined.

(** ** Examples *)

Definition ZigZagProj_IsInvertedBy {C : Category} (W : MorphismClass C) :
  IsInvertedBy W (ZigZagProj W) := fun x y f w => ZigZagProj_inverts W f w.

Definition ZigZag_inverting {C : Category} (W : MorphismClass C) :
  FunctorsInverting W (FracZigZag W) :=
  FunctorsInverting_mk W _ (ZigZagProj W) (ZigZagProj_IsInvertedBy W).

Definition reflector_IsInvertedBy {C : Category} {W : MorphismClass C}
  (R : Reflective (C_W W)) : IsInvertedBy W (reflector R) :=
  fun x y f w => reflector_inverts_W R f w.

(* The hypotheses of the two factorization theorems are the predicate as
   written, so an object of [FunctorsInverting] can be passed to them. *)
Definition ZigZagLift_inverting {C D : Category} (W : MorphismClass C)
  (F : FunctorsInverting W D) : FracZigZag W ⟶ D :=
  ZigZagLift W (`1 F) (`2 F).

(* Isomorphic objects of [FunctorsInverting W D] have isomorphic lifts. *)
Definition inverting_iso_at {C D : Category} {W : MorphismClass C}
  {F G : FunctorsInverting W D} (e : F ≅ G) (x : C) :
  fobj[`1 F] x ≅ fobj[`1 G] x.
Proof.
  refine {| to   := transform[`1 (to e)] x;
            from := transform[`1 (from e)] x |}.
  - transitivity (fmap[`1 G] (id[x])); [ exact (iso_to_from e x) | apply fmap_id ].
  - transitivity (fmap[`1 F] (id[x])); [ exact (iso_from_to e x) | apply fmap_id ].
Defined.

#[export] Instance inverting_iso_at_respects {C D : Category}
  {W : MorphismClass C} {F G : FunctorsInverting W D} (x : C) :
  Proper (equiv ==> equiv) (fun e : F ≅ G => inverting_iso_at e x).
Proof.
  intros e e' E; split; simpl.
  - exact (fst E x).
  - exact (snd E x).
Qed.

#[export] Instance ZigZagLift_inverting_respects {C D : Category}
  (W : MorphismClass C) :
  Proper (Isomorphism ==> equiv) (@ZigZagLift_inverting C D W).
Proof.
  intros F G e; exists (inverting_iso_at e).
  assert (Hf : ∀ (x y : C) (f : x ~> y),
    fmap[ZigZagLift_inverting W F] (fmap[ZigZagProj W] f) ≈
      from (inverting_iso_at e y)
        ∘ fmap[ZigZagLift_inverting W G] (fmap[ZigZagProj W] f)
        ∘ to (inverting_iso_at e x)).
  { intros x y f; unfold ZigZagLift_inverting.
    rewrite !ZigZagLift_fwd.
    rewrite <- comp_assoc.
    pose proof (naturality[`1 (to e)] x y f) as N; simpl in N |- *.
    rewrite N, comp_assoc.
    pose proof (iso_from_to (inverting_iso_at e y)) as K; simpl in K.
    now rewrite K, id_left. }
  intros x y u.
  induction u as [| a b s rest IH].
  - rewrite !fmap_id, id_right; symmetry; apply iso_from_to.
  - assert (Hu : @equiv _ (@homset (FracZigZag W) a y) (s ::: rest)
                   (@compose (FracZigZag W) a b y rest (tlist_singleton s))).
    { apply cc_equiv.
      rewrite (tlist_app_cons s rest); reflexivity. }
    assert (He : fmap[ZigZagLift_inverting W F] (tlist_singleton s) ≈
      from (inverting_iso_at e b)
        ∘ fmap[ZigZagLift_inverting W G] (tlist_singleton s)
        ∘ to (inverting_iso_at e a)).
    { destruct s as [f | [g w]].
      - exact (Hf a b f).
      - apply (comp_inverse_unique
                 (fmap[ZigZagLift_inverting W F] (fmap[ZigZagProj W] g))).
        + exact (zfwd_zbwd_functor W (ZigZagLift_inverting W F) g w).
        + rewrite (Hf b a g).
          rewrite <- !comp_assoc.
          rewrite (comp_assoc (to (inverting_iso_at e a))), iso_to_from, id_left.
          rewrite (comp_assoc (fmap[ZigZagLift_inverting W G] _)
                              (fmap[ZigZagLift_inverting W G] _)).
          rewrite (zbwd_zfwd_functor W (ZigZagLift_inverting W G) g w), id_left.
          apply iso_from_to. }
    rewrite (@fmap_respects _ _ (ZigZagLift_inverting W F) _ _ _ _ Hu).
    rewrite (@fmap_respects _ _ (ZigZagLift_inverting W G) _ _ _ _ Hu).
    rewrite !fmap_comp, IH, He.
    rewrite <- !comp_assoc.
    now rewrite (comp_assoc (to (inverting_iso_at e b))), iso_to_from, id_left.
Qed.

Definition localization_factors_inverting {C E : Category}
  {W : MorphismClass C} (R : Reflective (C_W W)) (G : FunctorsInverting W E)
  (Hunit : ∀ c : C,
     W c (Incl C (C_W W) (reflector R c))
       (@Category.Theory.Adjunction.unit _ _ _ _ (reflective_adj R) c)) :
  `1 G ≈ (`1 G ◯ Incl C (C_W W)) ◯ reflector R :=
  localization_factors R (`1 G) (`2 G) Hunit.

(* The identity of B(ℕ, +) does not invert the arrow 1. *)
Theorem deloop_nat_Id_not_inverted :
  IsInvertedBy (WAll (Deloop Nat_Plus)) Id[Deloop Nat_Plus] → False.
Proof.
  intro H.
  apply deloop_nat_one_not_invertible.
  exact (H ttt ttt 1%nat tt).
Qed.
