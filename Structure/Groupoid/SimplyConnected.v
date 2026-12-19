(** Categories equivalent to the point and thin groupoids (#2060).

    A category equivalent to the terminal category has a chosen object and
    exactly one hom-setoid class between each pair of objects. Conversely,
    chosen arrows and thinness supply the unit isomorphisms. This is the
    categorical form of Hatcher, Algebraic Topology §1.1, Proposition 1.6,
    and the groupoid reading in Brown, Topology and Groupoids, §6.5.
    Hom-setoid uniqueness means [≈], not equality of raw arrows; witnesses
    and the Type-valued equivalence both retain their data. As in the
    existing [EquivalenceOfCategories] and [Functor_Setoid], the source
    has type [Category@{o h h}]: its hom and equivalence levels coincide.
    A reading at distinct hom and proof levels is not claimed.

    The reverse direction uses [thin_iso] and [Cat_Terminal]. For transport
    along an arbitrary equivalence, [one_functors_equiv] constructs the cell
    between functors into 1 directly with explicit object and hom universes:
    the generic terminality proof would identify the source-object and 1-object
    levels. The category and target-object levels remain independent, checked
    in Test/ProbeSimplyConnected2060.v. No topology or real numbers are used.
    [Bool_Wide_not_thin] shows that connectedness alone does not imply thinness.
*)

Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Equivalence.
Require Import Category.Theory.Equivalence.FullFaithful.
Require Import Category.Theory.Equivalence.Bundled.
Require Import Category.Structure.Thin.
Require Import Category.Structure.Terminal.
Require Import Category.Structure.Groupoid.
Require Import Category.Structure.Groupoid.Connected.
Require Import Category.Theory.Connected.Components.
Require Import Category.Instance.Cat.
Require Import Category.Instance.One.

#[local] Obligation Tactic := idtac.

Program Definition point_functor@{o h so +} {C : Category@{o h h}} (c : C) : _1@{so h h} ⟶ C := {|
  fobj := fun _ => c;
  fmap := fun _ _ _ => id
|}.
Next Obligation. intros C c x y; unfold Proper, respectful; intros; reflexivity. Qed.
Next Obligation. intros; reflexivity. Qed.
Next Obligation. intros; symmetry; apply id_left. Qed.

Definition point_counit@{o h so +} {C : Category@{o h h}} (c : C) :
  (Erase C : C ⟶ _1@{so h h}) ◯ (point_functor c : _1@{so h h} ⟶ C) ≈ Id[_1@{so h h}].
Proof. apply (@one_unique Cat Cat_Terminal). Qed.

Definition point_unit@{o h so +} {C : Category@{o h h}} (c : C) (ar : ∀ x y : C, x ~> y) (T : Thin C) :
  Id[C] ≈ (point_functor c : _1@{so h h} ⟶ C) ◯ (Erase C : C ⟶ _1@{so h h}).
Proof.
  unshelve eexists.
  - intro x; exact (thin_iso T (ar x c) (ar c x)).
  - intros x y f; apply T.
Defined.

Definition point_equivalence_of_thin@{o h so +} {C : Category@{o h h}}
  (c : C) (ar : ∀ x y : C, x ~> y) (T : Thin C) : EquivalenceOfCategories (Erase C : C ⟶ _1@{so h h}) :=
  @Build_EquivalenceOfCategories C _1@{so h h} (Erase C) (point_functor c)
    (point_counit c) (point_unit c ar T).

Definition point_equivalence_data@{o h so +} {C : Category@{o h h}} (E : EquivalenceOfCategories (Erase C : C ⟶ _1@{so h h})) :
  (C * (∀ x y : C, x ~> y) * Thin C)%type.
Proof.
  refine ((@quasi_inverse C _1@{so h h} (Erase C) E ttt, _), _).
  - intros x y; exact (@prefmap C _1@{so h h} (Erase C) (Equivalence_Full E) x y ttt).
  - intros x y f g; apply (@fmap_inj C _1@{so h h} (Erase C) (Equivalence_Faithful E) x y); reflexivity.
Defined.

Theorem point_equivalence_iff@{o h so +} (C : Category@{o h h}) :
  EquivalenceOfCategories (Erase C : C ⟶ _1@{so h h}) ↔ (C * (∀ x y : C, x ~> y) * Thin C)%type.
Proof.
  split; [apply point_equivalence_data | intros [[c ar] T]; exact (point_equivalence_of_thin c ar T)].
Defined.

Theorem groupoid_thin_iff_loops {C : Category} (G : IsGroupoid C) :
  Thin C ↔ (∀ (x : C) (f : x ~> x), f ≈ id).
Proof.
  split.
  - intros T x f; apply T.
  - intros H x y f g.
    transitivity (g ∘ (ginv G g ∘ f)).
    + symmetry; rewrite comp_assoc, ginv_right, id_left; reflexivity.
    + rewrite (H x (ginv G g ∘ f)), id_right; reflexivity.
Defined.

Theorem groupoid_point_iff_connected@{o h so +} {C : Category@{o h h}} (G : IsGroupoid C) :
  EquivalenceOfCategories (Erase C : C ⟶ _1@{so h h}) ↔ (ConnectedNonempty C * Thin C)%type.
Proof.
  split.
  - intro E; destruct (point_equivalence_data E) as [[c ar] T].
    exact (Build_ConnectedNonempty c (arrow_connected ar), T).
  - intros [K T]; exact (point_equivalence_of_thin (cn_obj K) (connected_arrow G (cn_zigzag K)) T).
Defined.

Definition one_thin@{o h +} : Thin (_1@{o h h}).
Proof. intros [] [] [] []; reflexivity. Defined.
Definition point_self_equivalence@{o h so +} :
  EquivalenceOfCategories (Erase (_1@{o h h}) : _1@{o h h} ⟶ _1@{so h h}) :=
  @point_equivalence_of_thin _1@{o h h} ttt@{o} (fun _ _ => ttt@{h}) one_thin.

Theorem Bool_Wide_not_thin : Thin Bool_Wide → False.
Proof.
  intro T; specialize (T true true true false); discriminate T.
Qed.

Theorem Bool_Wide_not_point_equivalent :
  EquivalenceOfCategories (Erase Bool_Wide) → False.
Proof.
  intro E; apply Bool_Wide_not_thin.
  exact (snd (fst (groupoid_point_iff_connected Bool_Wide_IsGroupoid) E)).
Qed.

(* The direct cell between functors to 1 avoids forcing their source-object
   universe to equal the chosen object universe of 1. *)
Definition one_functors_equiv@{o h so +} {C : Category@{o h h}}
  (F G : C ⟶ _1@{so h h}) : F ≈ G.
Proof.
  unshelve eexists.
  - intro x; exact (@thin_iso _1@{so h h} (one_thin : Thin _1@{so h h}) (F x) (G x) ttt@{h} ttt@{h}).
  - intros; apply (one_thin : Thin _1@{so h h}).
Defined.

Definition equivalence_transport_functor {C D : Category} {F G : C ⟶ D}
  (E : EquivalenceOfCategories F) (e : F ≈ G) : EquivalenceOfCategories G.
Proof.
  refine (@Build_EquivalenceOfCategories C D G (@quasi_inverse C D F E) _ _).
  - rewrite <- e; exact (@equivalence_counit C D F E).
  - rewrite <- e; exact (@equivalence_unit C D F E).
Defined.

Definition point_equivalence_pullback@{oc od h so +} {C : Category@{oc h h}} {D : Category@{od h h}}
  (F : C ⟶ D) (E : EquivalenceOfCategories F)
  (K : EquivalenceOfCategories (Erase D : D ⟶ _1@{so h h})) :
  EquivalenceOfCategories (Erase C : C ⟶ _1@{so h h}).
Proof.
  refine (equivalence_transport_functor (EquivalenceOfCategories_Compose E K) _).
  apply one_functors_equiv.
Defined.

Definition point_equivalence_pushforward@{oc od h so +} {C : Category@{oc h h}} {D : Category@{od h h}}
  (F : C ⟶ D) (E : EquivalenceOfCategories F)
  (K : EquivalenceOfCategories (Erase C : C ⟶ _1@{so h h})) :
  EquivalenceOfCategories (Erase D : D ⟶ _1@{so h h}) :=
  point_equivalence_pullback (@quasi_inverse C D F E) (@EquivalenceOfCategories_sym C D F E) K.
