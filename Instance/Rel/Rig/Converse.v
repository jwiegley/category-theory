Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Construction.Opposite.
Require Import Category.Structure.Dagger.
Require Import Category.Theory.Isomorphism.
Require Import Category.Instance.StrictCat.
Require Import Category.Functor.Opposite.
Require Import Category.Theory.Algebra.Rig.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Mat.Underlying.
Require Import Category.Instance.Rel.
Require Import Category.Instance.Rel.Dagger.
Require Import Category.Instance.Rel.Rig.
Require Import Category.Instance.Rel.Rig.Graph.

(** * Converse on powers of a rig

    Restrict the existing converse on Rel to predicates invariant
    under vector equivalence. The diagonal uses that equivalence
    rather than Leibniz equality. *)
Section Converse.
Context (R : RigObject).
Local Abbreviation V := (vectors R).

Definition RelR_converse {m n} (P : RelHom R m n) : RelHom R n m.
Proof.
  refine (@Build_RelHom R n m
    (@fmap Rel (Rel^op) Rel_Converse (carrier (V m)) (carrier (V n))
      (underlying_relation R P)) _).
  intros x x' y y' E H D. exact (@stable R m n P y y' x x' H E D).
Defined.

Lemma RelR_involution {m n} (P : RelHom R m n) :
  RelR_converse (RelR_converse P) ≈[RelR R] P.
Proof.
  intros x y. destruct (@dagger_involution Rel Rel_Dagger _ _ (underlying_relation R P) x y).
  split; assumption.
Qed.

Lemma RelR_contravariance {a b c} (P : RelHom R b c) (Q : RelHom R a b) :
  RelR_converse (P ∘[RelR R] Q) ≈[RelR R] RelR_converse Q ∘[RelR R] RelR_converse P.
Proof.
  intros x y. destruct (@dagger_compose Rel Rel_Dagger _ _ _
    (underlying_relation R P) (underlying_relation R Q) x y) as [L H].
  split; intros [z [E F]].
  - edestruct L as [w [A B]]; [exists z; split; assumption|exists w; split; assumption].
  - edestruct H as [w [A B]]; [exists z; split; assumption|exists w; split; assumption].
Qed.

#[export] Instance RelR_Dagger : DaggerCategory (RelR R).
Proof.
  refine (@Build_DaggerCategory (RelR R) (@RelR_converse) _ _ _ _).
  - intros m n f g E x y. exact (E y x).
  - exact (@RelR_involution).
  - intros n x y. split; intro E; apply (vin R); symmetry; apply (vout R), E.
  - exact (@RelR_contravariance).
Defined.

Definition RelR_Converse : RelR R ⟶ ((RelR R)^op)%category.
Proof.
  refine (@Build_Functor (RelR R) (((RelR R)^op)%category) (fun x => x) (@RelR_converse) _ _ _).
  - intros m n f g E x y. exact (E y x).
  - exact (@dagger_id _ RelR_Dagger).
  - intros a b c f g. exact (RelR_contravariance f g).
Defined.

Definition RelR_self_dual : RelR R ≅[StrictCat] ((RelR R)^op)%category.
Proof.
  refine (@Build_Isomorphism StrictCat (RelR R) (((RelR R)^op)%category)
    RelR_Converse (RelR_Converse^op) _ _).
  all: exists (fun _ => eq_refl); intros; apply RelR_involution.
Defined.
End Converse.
