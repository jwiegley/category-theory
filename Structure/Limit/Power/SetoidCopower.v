Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Construction.Product.
Require Import Category.Construction.Opposite.
Require Import Category.Construction.Product.Limit.
Require Import Category.Instance.Discrete.
Require Import Category.Instance.Parallel.
Require Import Category.Instance.Sets.
Require Import Category.Structure.Limit.Preservation.
Require Import Category.Structure.Limit.
Require Import Category.Structure.Complete.
Require Import Category.Structure.Limit.Power.
Require Import Category.Structure.Coequalizer.

(** * Descending a copower to a setoid of indices

    The copower of Structure/Limit/Power.v takes a type of indices.
    With a weight in [Sets], two equivalent indices must give equivalent
    injections: otherwise even pointwise equivalent maps of weights
    could induce inequivalent arrows. Coequalize the projections

         (Σ s t, s ≈ t) · A ⇉ |S| · A → S · A.

    Both objects on the left are the ordinary copowers. The quotient
    represents precisely the families of arrows respecting [≈]. *)
Section Descent.
Universes d h.
Context {D : Category@{d h h}} (H : @Cocomplete@{h h h d} D).
Context (S : Sets@{h _}) (A : D).
Local Abbreviation copies J :=
  (Complete_op_of_Cocomplete H _ (@DiscreteCat_Functor J (D^op) (fun _ => A))).
Local Abbreviation leg := (copower_inj_of_colimit A (copies S)).
Local Abbreviation fold := (copower_ump_of_colimit A (copies S)).
Local Abbreviation pairs := ({ s : S & { t : S & s ≈ t } }).
Local Abbreviation pair_fold := (copower_ump_of_colimit A (copies pairs)).
Local Abbreviation l := (pair_fold _ (fun p => leg (`1 p))).
Local Abbreviation r := (pair_fold _ (fun p => leg (`1 (`2 p)))).
Local Abbreviation L := (H _ (APair (unique_obj l) (unique_obj r))).
Local Abbreviation q := (colimit_inj (colimit_is_acolimit L) ParY).
Local Abbreviation Q := (coequalizer_is_coequalizer (unique_obj l) (unique_obj r) L).

Definition setoid_copower : D := colimit_apex L.
Definition setoid_inj (s : S) : A ~> setoid_copower := q ∘ leg s.

Lemma setoid_inj_respects : Proper (equiv ==> equiv) setoid_inj.
Proof.
  intros s t e; unfold setoid_inj.
  pose (p := (s; (t; e)) : pairs).
  transitivity (q ∘ (unique_obj l ∘ copower_inj_of_colimit A (copies pairs) p)).
  - rewrite (unique_property l p); reflexivity.
  - rewrite comp_assoc, (cofork Q), <- comp_assoc, (unique_property r p); reflexivity.
Qed.

Section DescentUMP.
Context {Z : D} (i : S → (A ~> Z)) (hi : Proper (equiv ==> equiv) i).
Local Abbreviation m := (fold Z i).
Lemma copower_cofork : unique_obj m ∘ unique_obj l ≈ unique_obj m ∘ unique_obj r.
Proof using Type hi.
  pose (n := pair_fold Z (fun p => i (`1 p))).
  transitivity (unique_obj n).
  - symmetry; apply (uniqueness n); intro p.
    rewrite <- comp_assoc, (unique_property l p), (unique_property m _); reflexivity.
  - apply (uniqueness n); intros [s [t e]].
    rewrite <- comp_assoc, (unique_property r _), (unique_property m _).
    symmetry; exact (hi s t e).
Qed.

Definition setoid_copower_ump :
  ∃! u : setoid_copower ~> Z, ∀ s : S, u ∘ setoid_inj s ≈ i s.
Proof using Type hi.
  pose (n := coeq_desc Q (unique_obj m) copower_cofork).
  refine (Build_Unique _ _ _ (unique_obj n) _ _).
  - intro s; unfold setoid_inj; rewrite comp_assoc, (unique_property n).
    exact (unique_property m s).
  - intros u hu; apply (uniqueness n); symmetry; apply (uniqueness m).
    intro s; rewrite <- comp_assoc; exact (hu s).
Defined.
End DescentUMP.
End Descent.

Section Action.
Context {D : Category} (H : @Cocomplete D).
Context {S T : Sets} {A B : D} (f : S ~{Sets}~> T) (g : A ~> B).

Definition setoid_copower_map : setoid_copower H S A ~> setoid_copower H T B.
Proof using Type f g.
  refine (unique_obj (setoid_copower_ump H S A
    (fun s => setoid_inj H T B (f s) ∘ g) _)).
  intros s t e; apply compose_respects; [|reflexivity].
  apply setoid_inj_respects, proper_morphism; exact e.
Defined.

Lemma setoid_copower_map_inj (s : S) :
  setoid_copower_map ∘ setoid_inj H S A s ≈ setoid_inj H T B (f s) ∘ g.
Proof. exact (unique_property (setoid_copower_ump H S A _ _) s). Qed.
End Action.

Section Bifunctor.
Context {D : Category} (H : @Cocomplete D).
Local Obligation Tactic := idtac.
Program Definition SetoidCopower : Sets ∏ D ⟶ D := {|
  fobj := fun p => setoid_copower H (fst p) (snd p);
  fmap := fun _ _ f => setoid_copower_map H (fst f) (snd f)
|}.
Next Obligation.
  intros [S A] [T B] [f g] [f' g'] [ef eg].
  apply (uniqueness (setoid_copower_ump H S A _ _)); intro s.
  rewrite setoid_copower_map_inj; symmetry; apply compose_respects.
  - apply setoid_inj_respects; exact (ef s).
  - exact eg.
Qed.
Next Obligation.
  intros [S A]; apply (uniqueness (setoid_copower_ump H S A _ _)); intro s.
  rewrite id_left, id_right; reflexivity.
Qed.
Next Obligation.
  intros [S A] [T B] [U C] [f g] [k m].
  apply (uniqueness (setoid_copower_ump H S A _ _)); intro s.
  rewrite <- comp_assoc, setoid_copower_map_inj, comp_assoc, setoid_copower_map_inj.
  rewrite <- comp_assoc; reflexivity.
Qed.
End Bifunctor.
