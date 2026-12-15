Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Construction.Opposite.
Require Import Category.Monad.Algebra.
Require Import Category.Monad.Eilenberg.Moore.
Require Import Category.Comonad.Coalgebra.
Require Import Category.Instance.Cat.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Powerset.
Require Import Category.Instance.Powerset.
Require Import Category.Instance.Top.Prop.
Require Import Category.Instance.Top.Interior.

(** * Complement exchanges interior coalgebras and closure algebras

    Awodey §10.4 presents interior as a comonad and closure as a monad.
    Exercise 10.6.8 asks for an isomorphism between their categories of
    coalgebras and algebras. Both use inclusions in the same direction:
    a coalgebra arrow [U ⊆ V] induces the algebra arrow [¬V ⊆ ¬U].
    Thus the complement comparison is with the *opposite* category of
    algebras, not a covariant isomorphism as printed in the exercise.
    [Modalities/Asymmetry.v] gives a space on which no covariant
    isomorphism exists at all.

    We use the intersection-of-closed-supersets monad [pclosure_monad]
    and the open-set comonad [pinterior_comonad]. Excluded middle is an
    explicit hypothesis for recovering closedness from an algebra and
    for identifying a predicate with its double complement. Neither
    propositional extensionality nor equality of structure records is
    needed: the round trips in [Cat] have natural isomorphisms as laws.
    The other closure [ncl] is defined by negation; [pclosure_ncl_lem]
    identifies its membership with [pclosure] under excluded middle. *)

Definition PInteriorCoalgebras@{o h a k} (X : PTop@{o}) : Category@{a h h} :=
  @WCoalgebras@{h o a k} (Subsets@{o h} (pt_carrier X)) _ (pinterior_comonad X).

Definition PClosureAlgebras@{o h a} (X : PTop@{o}) : Category@{a h h} :=
  @EilenbergMoore (Subsets@{o h} (pt_carrier X)) _ (pclosure_monad X).

Section SubsetComplement.
Universe o.
Context (X : PTop@{o}).
Local Abbreviation Subset := (carrier (Powerset_Prop_obj (pt_carrier X))).

Definition pcomp_antitone {S T : Subset} (i : subset_le S T) :
  subset_le (pcomp X T) (pcomp X S) := fun x nt s => nt (i x s).

Context (em : ∀ P : Prop, P \/ ~ P).

Lemma pcomp_twice (S : Subset) : pcomp X (pcomp X S) ≈ S.
Proof using X em.
  intro x; split.
  - intro nn. destruct (em (S x)) as [s|ns]; [exact s|exfalso; exact (nn ns)].
  - intros s ns; exact (ns s).
Qed.

End SubsetComplement.

Section Complement.
Universes o h a.
Context (X : PTop@{o}).
Local Abbreviation PX := (Subsets@{o h} (pt_carrier X)).
Local Abbreviation Alg := (PClosureAlgebras@{o h a} X).

(** Every inclusion between structured carriers is a homomorphism:
    the square commutes because parallel inclusions are equivalent. *)
Definition pcl_hom {C D : Alg} (i : subset_le (`1 C) (`1 D)) :
  C ~{Alg}~> D := @Build_TAlgebraHom PX _ (pclosure_monad X) _ _ (`2 C) (`2 D) i I.

Universe k.
Local Abbreviation Coalg := (PInteriorCoalgebras@{o h a k} X).

Definition pint_hom {U V : Coalg} (i : subset_le (`1 U) (`1 V)) :
  U ~{Coalg}~> V := @Build_WCoalgebraHom PX _ (pinterior_comonad X) _ _ (`2 U) (`2 V) i I.

Context (em : ∀ P : Prop, P \/ ~ P).

Definition pint_complement_obj (U : Coalg) : Alg.
Proof using X em.
  refine (pcomp X (`1 U); pcl_talgebra_of_closed X _ _).
  apply (popen_respects X (`1 U)).
  - intro x; exact (iff_sym (pcomp_twice X em (`1 U) x)).
  - destruct (pint_coalgebra_iff_open@{o h h} X (`1 U)) as [is_open _].
    exact (is_open (`2 U)).
Defined.

Definition pcl_complement_obj (C : Alg) : Coalg :=
  let (_, of_open) := pint_coalgebra_iff_open@{o h h} X (pcomp X (`1 C)) in
  (pcomp X (`1 C); of_open (pcl_closed_of_talgebra em X _ (`2 C))).

Program Definition pint_complement : Coalg ⟶ Alg^op := {|
  fobj := pint_complement_obj;
  fmap := fun U V f => @pcl_hom (pint_complement_obj V) (pint_complement_obj U)
    (pcomp_antitone X w_coalg_hom[f])
|}.

Program Definition pcl_complement : Alg^op ⟶ Coalg := {|
  fobj := pcl_complement_obj;
  fmap := fun C D f => @pint_hom (pcl_complement_obj C) (pcl_complement_obj D)
    (pcomp_antitone X t_alg_hom[f])
|}.

Definition interior_closure_iso : Coalg ≅[Cat] Alg^op.
Proof using X em.
  refine (@Build_Isomorphism Cat _ _ pint_complement pcl_complement _ _).
  - unshelve eexists.
    + intro C. pose (CC := pint_complement_obj (pcl_complement_obj C)).
      exact (@Build_Isomorphism (Alg^op) CC C
        (@pcl_hom C CC (fun x => proj2 (pcomp_twice X em (`1 C) x)))
        (@pcl_hom CC C (fun x => proj1 (pcomp_twice X em (`1 C) x))) I I).
    + intros; exact I.
  - unshelve eexists.
    + intro U. pose (UU := pcl_complement_obj (pint_complement_obj U)).
      exact (@Build_Isomorphism Coalg UU U
        (@pint_hom UU U (fun x => proj1 (pcomp_twice X em (`1 U) x)))
        (@pint_hom U UU (fun x => proj2 (pcomp_twice X em (`1 U) x))) I I).
    + intros; exact I.
Defined.
End Complement.
