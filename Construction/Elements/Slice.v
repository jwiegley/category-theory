Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Theory.Equivalence.
Require Import Category.Theory.Equivalence.FullFaithful.
Require Import Category.Construction.Opposite.
Require Import Category.Construction.Comma.
Require Import Category.Construction.Slice.
Require Import Category.Construction.Subcategory.
Require Import Category.Construction.Elements.
Require Import Category.Functor.Opposite.
Require Import Category.Functor.Diagonal.
Require Import Category.Functor.Hom.
Require Import Category.Functor.Hom.Yoneda.
Require Import Category.Functor.Representable.
Require Import Category.Instance.One.
Require Import Category.Instance.Cat.
Require Import Category.Instance.Fun.
Require Import Category.Instance.Sets.

Generalizable All Variables.

(** Awodey §8.6 and §9.7; Riehl §2.4. In the comma presentation an
    object supplies an actual Yoneda domain. In the full slice it may
    supply any domain isomorphic to one.

    The slice equivalence and both comma isomorphisms use [Yoneda_Lemma],
    which identifies the object, hom and proof universes of [C]. *)

Definition PresheafRepresentable {C : Category} (Q : C^op ⟶ Sets) :=
  @Representable (C^op) Q.

Section YonedaSlice.
Context {C : Category} (P : C^op ⟶ Sets).
Local Abbreviation PS := ([C^op, Sets]).
Local Abbreviation Y := (Curried_CoHom C).
Local Abbreviation El := (PElements P).

Definition YonedaComma : Category := Y ↓ (@Diagonal PS _1 P).

Local Definition name_element {c : C} (x : P c) : Y c ⟹ P :=
  from (Yoneda_Lemma C P c) x.

Local Definition at_identity {c : C} (a : Y c ⟹ P) : P c :=
  to (Yoneda_Lemma C P c) a.

Local Lemma yoneda_triangle {a b : C} (f : a ~{C}~> b) (x : P a) (y : P b)
  (H : fmap[P] f y ≈ x) :
  name_element y ∘[PS] fmap[Y] f ≈ name_element x.
Proof.
  intros e g.
  exact (@elements_comp_cond (C^op) P b a e y x (fmap[P] g x)
           g f H (reflexivity _)).
Qed.

Local Lemma triangle_at_identity {a b : C} (f : a ~{C}~> b)
  (alpha : Y a ⟹ P) (beta : Y b ⟹ P)
  (H : beta ∘[PS] fmap[Y] f ≈ alpha) :
  fmap[P] f (at_identity beta) ≈ at_identity alpha.
Proof.
  transitivity (transform[beta] a (@id C b ∘[C] f)).
  - exact (@naturality _ _ _ _ beta b a f (@id C b)).
  - transitivity (transform[beta] a (f ∘[C] @id C a)).
    + apply proper_morphism. rewrite id_left, id_right. reflexivity.
    + exact (H a (@id C a)).
Qed.

Local Definition element_comma_obj (u : El) : YonedaComma :=
  ((`1 u, ttt); name_element (`2 u)).

Local Definition element_comma_map {u v : El} (h : u ~{El}~> v) :
  element_comma_obj u ~{YonedaComma}~> element_comma_obj v.
Proof.
  exists (`1 h, ttt).
  transitivity (name_element (`2 u)).
  - exact (yoneda_triangle (`1 h) (`2 u) (`2 v) (`2 h)).
  - symmetry. apply id_left.
Defined.

Definition elements_to_yoneda_comma : El ⟶ YonedaComma.
Proof.
  refine (@Build_Functor _ _ element_comma_obj (@element_comma_map) _ _ _).
  - intros u v f g H. split; [exact H | reflexivity].
  - intro u. split; reflexivity.
  - intros u v w f g. split; reflexivity.
Defined.

Local Definition comma_element_obj (q : YonedaComma) : El :=
  (fst (`1 q); at_identity (`2 q)).

Local Definition comma_element_map {q r : YonedaComma} (h : q ~{YonedaComma}~> r) :
  comma_element_obj q ~{El}~> comma_element_obj r.
Proof.
  exists (fst (`1 h)). apply triangle_at_identity.
  transitivity (@id PS P ∘[PS] `2 q).
  - exact (`2 h).
  - exact (@id_left PS _ _ (`2 q)).
Defined.

Definition yoneda_comma_to_elements : YonedaComma ⟶ El.
Proof.
  refine (@Build_Functor _ _ comma_element_obj (@comma_element_map) _ _ _).
  - intros q r f g H. exact (fst H).
  - intro q. change (@id C (fst (`1 q)) ≈ @id C (fst (`1 q))). reflexivity.
  - intros q r s f g.
    change (fst (`1 (f ∘[YonedaComma] g)) ≈ fst (`1 f) ∘[C] fst (`1 g)).
    reflexivity.
Defined.

(** The round trips lie over identities of C. Their object components
    are the two inverse laws of the Yoneda bijection, not equalities
    between records containing naturality proofs. *)

Local Definition comma_vertical {c : C} (k l : _1) (a b : Y c ⟹ P)
  (H : b ≈ a) :
  (((c, k); a) : YonedaComma) ~{YonedaComma}~> (((c, l); b) : YonedaComma).
Proof.
  exists (@id C c, ttt).
  change (b ∘[PS] fmap[Y] (@id C c) ≈ @id PS P ∘[PS] a).
  rewrite fmap_id, id_right, id_left. exact H.
Defined.

Local Definition comma_roundtrip (q : YonedaComma) :
  elements_to_yoneda_comma (yoneda_comma_to_elements q) ≅[YonedaComma] q.
Proof.
  destruct q as [[c k] a].
  pose proof (iso_from_to (Yoneda_Lemma C P c) a) as H.
  refine (@Build_Isomorphism YonedaComma _ _
    (comma_vertical ttt k (name_element (at_identity a)) a (symmetry H))
    (comma_vertical k ttt a (name_element (at_identity a)) H) _ _).
  - split; [exact (@id_left C c c (@id C c)) | reflexivity].
  - split; [exact (@id_left C c c (@id C c)) | reflexivity].
Defined.

Local Definition element_vertical {c : C} (x y : P c) (H : y ≈ x) :
  ((c; x) : El) ~{El}~> ((c; y) : El).
Proof.
  exists (@id C c).
  transitivity y; [exact (elements_id_cond P y) | exact H].
Defined.

Local Definition element_roundtrip (u : El) :
  yoneda_comma_to_elements (elements_to_yoneda_comma u) ≅[El] u.
Proof.
  destruct u as [c x].
  pose proof (iso_to_from (Yoneda_Lemma C P c) x) as H.
  refine (@Build_Isomorphism El _ _
    (element_vertical (at_identity (name_element x)) x (symmetry H))
    (element_vertical x (at_identity (name_element x)) H) _ _).
  - exact (@id_left C c c (@id C c)).
  - exact (@id_left C c c (@id C c)).
Defined.

Definition elements_yoneda_comma_iso : El ≅[Cat] YonedaComma.
Proof.
  refine (@Build_Isomorphism Cat El YonedaComma
    elements_to_yoneda_comma yoneda_comma_to_elements _ _).
  - exists comma_roundtrip.
    intros [[a k] alpha] [[b l] beta] [[f g] H]. split.
    + change (f ≈ @id C b ∘[C] f ∘[C] @id C a).
      rewrite id_left, id_right. reflexivity.
    + destruct g. reflexivity.
  - exists element_roundtrip.
    intros [a x] [b y] [f H].
    change (f ≈ @id C b ∘[C] f ∘[C] @id C a).
    rewrite id_left, id_right. reflexivity.
Defined.

Program Definition elements_yoneda_comma_projection :
  comma_proj1 ◯ elements_to_yoneda_comma ≅[[El, C]] PElements_proj P := {|
  to   := {| transform := fun _ => id |};
  from := {| transform := fun _ => id |}
|}.

(** The full slice includes arbitrary representable domains, not just the
    literal values of Y. A representation is data on an object; it places
    no further condition on a slice triangle. *)
Definition YonedaSlice_sub : Subcategory (@Slice PS P) :=
  @Build_Subcategory (@Slice PS P)
    (fun q => PresheafRepresentable (`1 q))
    (fun _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ _ _ _ _ => I)
    (fun _ _ => I).

Definition YonedaSlice : Category := Sub (@Slice PS P) YonedaSlice_sub.

Lemma YonedaSlice_inclusion_full : Functor.Full (Incl (@Slice PS P) YonedaSlice_sub).
Proof.
  exact (@Full_Implies_Full_Functor (@Slice PS P) YonedaSlice_sub
           (fun _ _ _ _ _ => I)).
Qed.

Local Definition slice_arrow {q r : YonedaSlice}
  (f : `1 (`1 q) ~{PS}~> `1 (`1 r))
  (T : `2 (`1 r) ∘[PS] f ≈ `2 (`1 q)) : q ~{YonedaSlice}~> r :=
  ((f; T); I).

Local Definition element_slice_obj (u : El) : YonedaSlice :=
  ((Y (`1 u); name_element (`2 u)); @Hom_Representable (C^op) (`1 u)).

Local Definition element_slice_map {u v : El} (h : u ~{El}~> v) :
  element_slice_obj u ~{YonedaSlice}~> element_slice_obj v :=
  @slice_arrow (element_slice_obj u) (element_slice_obj v)
    (fmap[Y] (`1 h)) (yoneda_triangle (`1 h) (`2 u) (`2 v) (`2 h)).

Definition elements_to_yoneda_slice : El ⟶ YonedaSlice.
Proof.
  refine (@Build_Functor _ _ element_slice_obj (@element_slice_map) _ _ _).
  - intros u v f g H. exact (@fmap_respects _ _ Y (`1 u) (`1 v) (`1 f) (`1 g) H).
  - intro u. exact (@fmap_id _ _ Y (`1 u)).
  - intros u v w f g. exact (@fmap_comp _ _ Y _ _ _ (`1 f) (`1 g)).
Defined.

(** Fullness lifts a triangle through the fully faithful Yoneda embedding;
    evaluating that triangle at the identity gives the element condition. *)
Local Definition element_slice_preimage {u v : El}
  (g : element_slice_obj u ~{YonedaSlice}~> element_slice_obj v) : u ~{El}~> v.
Proof.
  pose (t := `1 (`1 g)).
  pose (f := @prefmap _ _ Y (Yoneda_Full (C^op)) (`1 u) (`1 v) t).
  exists f.
  assert (T : name_element (`2 v) ∘[PS] fmap[Y] f ≈ name_element (`2 u)).
  { transitivity (name_element (`2 v) ∘[PS] t).
    - exact (@compose_respects PS (Y (`1 u)) (Y (`1 v)) P
        (name_element (`2 v)) (name_element (`2 v)) (reflexivity _)
        (fmap[Y] f) t (@fmap_sur _ _ Y (Yoneda_Full (C^op)) (`1 u) (`1 v) t)).
    - exact (`2 (`1 g)). }
  transitivity (fmap[P] f (at_identity (name_element (`2 v)))).
  - apply proper_morphism. symmetry. exact (iso_to_from (Yoneda_Lemma C P (`1 v)) (`2 v)).
  - transitivity (at_identity (name_element (`2 u))).
    + exact (triangle_at_identity f _ _ T).
    + exact (iso_to_from (Yoneda_Lemma C P (`1 u)) (`2 u)).
Defined.

Local Definition element_slice_full : Functor.Full elements_to_yoneda_slice.
Proof.
  refine (@Build_Full _ _ elements_to_yoneda_slice (@element_slice_preimage) _).
  intros u v g.
  exact (@fmap_sur _ _ Y (Yoneda_Full (C^op)) (`1 u) (`1 v) (`1 (`1 g))).
Defined.

Local Lemma element_slice_faithful : Faithful elements_to_yoneda_slice.
Proof.
  constructor. intros u v f g H.
  exact (@fmap_inj _ _ Y (Yoneda_Faithful (C^op)) (`1 u) (`1 v) (`1 f) (`1 g) H).
Qed.

(** An isomorphism of domains satisfying the forward triangle lifts to
    the slice: precomposing that triangle with its inverse gives the
    reverse triangle. *)
Local Definition lift_domain_iso (q r : YonedaSlice)
  (i : `1 (`1 q) ≅[PS] `1 (`1 r)) (T : `2 (`1 r) ∘[PS] to i ≈ `2 (`1 q)) :
  q ≅[YonedaSlice] r.
Proof.
  assert (V : `2 (`1 q) ∘[PS] from i ≈ `2 (`1 r)).
  { transitivity ((`2 (`1 r) ∘[PS] to i) ∘[PS] from i).
    - exact (@compose_respects PS (`1 (`1 r)) (`1 (`1 q)) P
        (`2 (`1 q)) (`2 (`1 r) ∘[PS] to i) (symmetry T)
        (from i) (from i) (reflexivity _)).
    - rewrite <- comp_assoc, iso_to_from, id_right. reflexivity. }
  exact (@Build_Isomorphism YonedaSlice q r
    (@slice_arrow q r (to i) T) (@slice_arrow r q (from i) V)
    (iso_to_from i) (iso_from_to i)).
Defined.

Local Definition represented_element (q : YonedaSlice) : El :=
  (@repr_obj _ _ (`2 q);
   at_identity (`2 (`1 q) ∘[PS] to (@represented _ _ (`2 q)))).

Local Definition represented_element_iso (q : YonedaSlice) :
  elements_to_yoneda_slice (represented_element q) ≅[YonedaSlice] q.
Proof.
  apply (lift_domain_iso (elements_to_yoneda_slice (represented_element q)) q (@represented _ _ (`2 q))).
  symmetry.
  exact (iso_from_to (Yoneda_Lemma C P (@repr_obj _ _ (`2 q)))
    (`2 (`1 q) ∘[PS] to (@represented _ _ (`2 q)))).
Defined.

Definition elements_yoneda_slice_equiv : EquivalenceOfCategories elements_to_yoneda_slice :=
  @FF_ESO_Equivalence El YonedaSlice elements_to_yoneda_slice
    element_slice_full element_slice_faithful
    (@Build_EssentiallySurjective El YonedaSlice elements_to_yoneda_slice
      represented_element represented_element_iso).

End YonedaSlice.

(** Riehl §2.4, Exercise i: for a covariant functor the correspondence
    reverses elements arrows. Both projections here land in C^op. *)
Definition covariant_elements_yoneda_comma_iso {C : Category} (F : C ⟶ Sets) :
  ((Elements F)^op)%category ≅[Cat] (Curried_Hom C ↓ (@Diagonal ([C, Sets]) _1 F)) :=
  @elements_yoneda_comma_iso (C^op) F.

Program Definition covariant_elements_yoneda_comma_projection
  {C : Category} (F : C ⟶ Sets) :
  comma_proj1 ◯ to (covariant_elements_yoneda_comma_iso F)
    ≅[[(Elements F)^op, C^op]] (Elements_proj F)^op := {|
  to   := {| transform := fun _ => id |};
  from := {| transform := fun _ => id |}
|}.
