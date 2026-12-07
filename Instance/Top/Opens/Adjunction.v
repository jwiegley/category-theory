Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Adjunction.
Require Import Category.Theory.Monad.
Require Import Category.Comonad.Core.
Require Import Category.Comonad.Duality.
Require Import Category.Construction.Subcategory.
Require Import Category.Construction.Reflective.
Require Import Category.Construction.Reflective.Coreflective.
Require Import Category.Construction.Reflective.FixedPoints.
Require Import Category.Structure.Thin.Monad.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Powerset.
Require Import Category.Instance.Powerset.
Require Import Category.Instance.Top.Prop.
Require Import Category.Instance.Top.Interior.
Require Import Category.Instance.Top.Opens.

(** * Inclusion of open sets is left adjoint to interior

    Awodey, §9.4, Example 9.11: a map from an open [U] into a subset
    [S] factors through the largest open in [S]. We use [Subsets] and
    cut out its full subcategory by [is_open_subset], so its objects are
    precisely the existing [POpenSets], including their openness proofs.
    In this subcategory, as in the ambient preorder, any two parallel
    arrows are equivalent. After introducing their arguments, both inverse
    laws and all four naturality laws reduce to [True]. The content of
    the adjunction is the two directions of [opens_interior_iff]. *)
Definition opens_interior_iff@{o} (X : PTop@{o})
  (U : carrier (POpenSets X))
  (S : carrier (Powerset_Prop_obj (pt_carrier X))) :
  subset_le (open_members U) S <-> subset_le (open_members U) (pinterior X S).
Proof.
  split; intros i x ux.
  - exact (pint_mono X _ _ i x (sub_pint_of_open X _ (open_is_open U) x ux)).
  - exact (pint_defl X S x (i x ux)).
Defined.

Section OpenCoreflection.
Universes o h.
Context (X : PTop@{o}).
Local Abbreviation PX := (Subsets@{o h} (pt_carrier X)).

Definition Opens_Subcategory : Subcategory@{o h Set h} PX :=
  @Build_Subcategory PX (@is_open_subset X) (fun _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ _ _ _ _ => I) (fun _ _ => I).

Definition POpens : Category@{o h h} := Sub PX Opens_Subcategory.

Definition Opens_Inclusion : POpens ⟶ PX := Incl PX Opens_Subcategory.

Program Definition interior : PX ⟶ POpens := {|
  fobj := fun S => (pinterior X S; pint_open X S);
  fmap := fun S T i => (pint_mono X S T i; I)
|}.

#[export] Program Instance Opens_Interior_Adjunction : Opens_Inclusion ⊣ interior := {|
  adj := fun U S =>
    {| to := {| morphism := fun i => (proj1 (opens_interior_iff X U S) i; I) |};
       from := {| morphism := fun j => proj2 (opens_interior_iff X U S) (`1 j) |} |}
|}.

Definition Opens_Coreflective : Coreflective Opens_Subcategory :=
  @Coreflective_of_adjunction PX Opens_Subcategory (fun _ _ _ _ _ => I)
    interior Opens_Interior_Adjunction.

(** The counit really is deflation. Its domain is the existing union of
    opens [pinterior X S], not another object isomorphic to it. *)
Definition interior_counit (S : PX) : subset_le (pinterior X S) S :=
  @counit _ _ _ _ Opens_Interior_Adjunction S.

Definition opens_interior_comonad : @Comonad PX (Opens_Inclusion ◯ interior) :=
  Adjunction_Comonad Opens_Interior_Adjunction.

Definition opens_interior_idempotent :
  IdempotentComonad (Opens_Inclusion ◯ interior) opens_interior_comonad :=
  thin_IdempotentComonad (Subsets_thin (pt_carrier X)).

Lemma interior_twice (S : PX) : pinterior X (pinterior X S) ≈ pinterior X S.
Proof.
  intro x; split.
  - exact (interior_counit (pinterior X S) x).
  - exact (@duplicate _ _ opens_interior_comonad S x).
Qed.
End OpenCoreflection.

(** The opposite adjunction reverses the order on the same objects; it
    does not turn open predicates into closed ones. In particular,
    [pcl_closed_of_sub] for the intersection-of-closed-supersets closure
    takes excluded middle. No such hypothesis is used for interior. *)
