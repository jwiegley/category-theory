Require Import Category.Lib.
Require Import Category.Structure.Monoidal.Preorder.
Require Import Stdlib.Classes.RelationClasses.
Require Import Stdlib.Relations.Relation_Definitions.

(** * Catalysis (Fong and Spivak, Seven Sketches, §2.2.3, p. 49)

    The three reactions in (2.22) suffice for the positive half of
    catalysis.  They cannot prove its negative half in an arbitrary
    preorder: there may be other ways of making [z]. *)
Section Catalysis.
  Context {A : Type} {R : relation A} {P : PreOrder R}
          (D : SymmetricMonoidalPreorder P).
  Local Infix "⊕" := (@smp_tensor A R P D) (at level 50, left associativity).

  Definition Catalyses (k x y z : A) : Prop :=
    R ((x ⊕ y) ⊕ k) (z ⊕ k) /\ ~ R (x ⊕ y) z.

  (** (2.23): leave [x] unchanged, then [k'] unchanged, then
      regenerate [k]. No exchange of factors is needed. *)
  Lemma catalysis_derivation (x y k y' k' z' z : A) :
    R (y ⊕ k) (y' ⊕ k') -> R (x ⊕ y') z' -> R (z' ⊕ k') (z ⊕ k) ->
    R ((x ⊕ y) ⊕ k) (z ⊕ k).
  Proof.
    intros h1 h2 h3.
    rewrite (@smp_assoc _ _ P D x y k).
    eapply (@PreOrder_Transitive A R P _ (x ⊕ (y' ⊕ k')) _).
    - exact (@smp_monotone A R P D _ _ _ _ (@PreOrder_Reflexive A R P x) h1).
    - rewrite <- (@smp_assoc _ _ P D x y' k').
      eapply (@PreOrder_Transitive A R P _ (z' ⊕ k') _).
      + exact (@smp_monotone A R P D _ _ _ _ h2 (@PreOrder_Reflexive A R P k')).
      + exact h3.
  Qed.

  Lemma catalyst_prevents_order_reflection (k x y z : A) :
    Catalyses k x y z ->
    (forall a b, R (a ⊕ k) (b ⊕ k) -> R a b) -> False.
  Proof. intros [with_k without_k] cancel. exact (without_k (cancel _ _ with_k)). Qed.
End Catalysis.
