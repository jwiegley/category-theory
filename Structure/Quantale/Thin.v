Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Construction.Opposite.
Require Import Category.Functor.Opposite.
Require Import Category.Structure.Thin.
Require Import Category.Structure.Initial.
Require Import Category.Structure.Terminal.
Require Import Category.Structure.Cone.
Require Import Category.Structure.Limit.
Require Import Category.Structure.Limit.Preservation.
Require Import Category.Instance.Proset.Limit.

(** For an arbitrary thin category, the relation is the existing
    Prop-squashed hom preorder. Extracting coherent cocone legs from a
    family of merely inhabited homs requires [HomChoice], explicitly;
    thinness then proves their coherence and mediator uniqueness. At a
    [Proset], the in-tree [proset_HomChoice] provides this without an
    axiom; #684's [proset_colimit_iff_lub] is the direct dictionary.
    The initial-to-empty-join direction needs neither hypothesis. *)
Section ThinJoin.
  Context {C : Category} (T : Thin C) (Ch : HomChoice C).

  Definition thin_cocone {J : Category} (F : J ⟶ C) (n : C)
    (Hn : forall j : J, thin_preorder C (F j) n) : Cone (Opposite_Functor F).
  Proof using T Ch.
    unshelve econstructor.
    - exact n.
    - unshelve econstructor.
      + intro j. exact (Ch (F j) n (Hn j)).
      + intros x y f. apply T.
  Defined.

  Definition thin_colimit_is_join {J : Category} (F : J ⟶ C) (c : C)
    (H : IsAColimit F c) : IsLUB (thin_preorder C) (fobj[F]) c.
  Proof using T Ch.
    split.
    - intro j. exact (inhabits (@vertex_map _ _ _ _ (@limit_acone _ _ _ _ H) j)).
    - intros n Hn. exact (inhabits (unique_obj (@ump_limit _ _ _ _ H (thin_cocone F n Hn)))).
  Defined.

  Definition thin_join_is_colimit {J : Category} (F : J ⟶ C) (c : C)
    (H : IsLUB (thin_preorder C) (fobj[F]) c) : IsAColimit F c.
  Proof using T Ch.
    unshelve econstructor.
    - unshelve econstructor.
      + intro j. exact (Ch (F j) c (fst H j)).
      + intros x y f. apply T.
    - intro N. unshelve econstructor.
      + apply Ch. apply (snd H). intro j.
        exact (inhabits (@vertex_map _ _ _ _ (@coneFrom _ _ _ N) j)).
      + intro x. apply T.
      + intros v Hv. apply T.
  Defined.
End ThinJoin.

Definition initial_is_empty_join {C : Category} (Iobj : @Initial C) :
  IsLUB (thin_preorder C) (@empty_family C) (@terminal_obj (C^op) Iobj).
Proof.
  apply (fst (least_iff_empty_lub (thin_preorder C) _)).
  intro x. exact (inhabits (@one (C^op) Iobj x)).
Defined.

Definition thin_empty_join_initial {C : Category} (T : Thin C) (Ch : HomChoice C)
  (c : C) (H : IsLUB (thin_preorder C) (@empty_family C) c) : @Initial C.
Proof.
  unshelve refine (@Build_Terminal (C^op) c _ _).
  - intro x. apply Ch. exact ((snd (least_iff_empty_lub (thin_preorder C) c) H) x).
  - intros x f g. apply T.
Defined.
