Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Adjunction.
Require Import Category.Adjunction.Continuity.
Require Import Category.Adjunction.Choice.
Require Import Category.Instance.Discrete.
Require Import Category.Instance.Proset.
Require Import Category.Instance.Proset.Monotone.
Require Import Category.Instance.Proset.Galois.
Require Import Category.Structure.Lattice.Complete.
Require Import Category.Structure.Limit.Preservation.
Require Import Stdlib.Classes.RelationClasses.
Require Import Stdlib.Relations.Relation_Definitions.

(** The dual preorder criterion of Seven Sketches Theorem 1.115.
    The candidate left adjoint is the meet of the comprehension
    [a ≤ U b]. Its monotonicity is the antitonicity of meets under
    inclusion. [galois_of_unit_counit] supplies the Galois rule and a
    genuine adjunction. The converse is RAPL through #422's existing
    [proset_limit_iff_glb]. Meet choices and preservation must cover
    the codomain-carrier-sized comprehension. *)
Section Preservation.
  Context {A B : Type} {R : relation A} {S : relation B}
    (P : PreOrder R) (Q : PreOrder S) (U : Proset Q ⟶ Proset P).

  Definition PreservesMeets : Type := forall (Ix : Type) (d : Ix -> B) m,
    IsGLB S d m -> IsGLB R (fun i => U (d i)) (U m).

  Definition right_adjoint_preserves_meets (F : Proset P ⟶ Proset Q)
      (Adj : F ⊣ U) : PreservesMeets.
  Proof.
    intros Ix d m h.
    pose (G := @DiscreteCat_Functor Ix (Proset Q) d).
    pose (K := snd (proset_limit_iff_glb Q G m) h).
    pose (L := limitcone_limit _ (isalimit_limitcone K)).
    exact (fst (proset_limit_iff_glb P (U ◯ G) (U m))
      (@preserves_limit _ _ _ _ _ (right_adjoint_preserves_limits Adj (DiscreteCat Ix) G) L)).
  Defined.
End Preservation.

Lemma glb_comprehension_antitone {B : Type} {S : relation B}
  {U V : B → Prop} {u v : B}
  (Hu : IsGLB S (comprehension U) u) (Hv : IsGLB S (comprehension V) v)
  (incl : ∀ x, V x → U x) : S u v.
Proof.
  apply (snd Hv). intros [x hx]. exact (fst Hu (x; incl x hx)).
Qed.

Section MeetAdjoint.
  Context {A B : Type} {R : relation A} {S : relation B}
    (P : PreOrder R) (Q : PreOrder S) (U : Proset Q ⟶ Proset P).
  Context (M : HasAllMeets S).
  Definition left_index (a : A) := {b : B & R a (U b)}.
  Definition left_family (a : A) : left_index a -> B := comprehension _.
  Definition left_value (a : A) : B := projT1 (M _ (left_family a)).
  Definition left_value_glb (a : A) : IsGLB S (left_family a) (left_value a) :=
    projT2 (M _ (left_family a)).
  Lemma left_value_monotone a a' : R a a' -> S (left_value a) (left_value a').
  Proof.
    intro h. apply (glb_comprehension_antitone (left_value_glb a) (left_value_glb a')).
    intros b hb. exact (@PreOrder_Transitive A R P _ a' _ h hb).
  Qed.
  Lemma left_value_counit (b : B) : S (left_value (U b)) b.
  Proof.
    exact (fst (left_value_glb (U b)) (b; @PreOrder_Reflexive A R P (U b))).
  Qed.

  Definition left_map : @MonotoneFun _ R _ S := {|
    mono_map := left_value;
    mono_pres := left_value_monotone
  |}.
  Definition left_functor : Proset P ⟶ Proset Q := Functor_of_monotone P Q left_map.

  Context (HU : PreservesMeets P Q U).
  Lemma left_value_unit (a : A) : R a (U (left_value a)).
  Proof using HU.
    destruct (HU _ _ _ (left_value_glb a)) as [_ greatest].
    apply greatest. intros [b hb]. exact hb.
  Qed.
  Definition meet_galois : GaloisConnection R S :=
    galois_of_unit_counit P Q left_value U left_value_monotone
      (fun b b' h => @fmap _ _ U b b' h) left_value_unit left_value_counit.
  Definition left_value_rule (a : A) (b : B) :
    S (left_value a) b ↔ R a (U b) :=
    (gal_to meet_galois a b, gal_from meet_galois a b).
  Program Definition left_adjunction : left_functor ⊣ U := {|
    adj := galois_adj_iso P Q meet_galois
  |}.
End MeetAdjoint.

Section Criterion.
  Context {A B : Type} {R : relation A} {S : relation B}
    (P : PreOrder R) (Q : PreOrder S) (U : Proset Q ⟶ Proset P)
    (M : HasAllMeets S).
  Definition meet_preserves_iff_left_adjoint : PreservesMeets P Q U ↔ { F : Proset P ⟶ Proset Q & F ⊣ U }.
  Proof using M.
    split.
    - intro HM. exists (left_functor P Q U M). exact (left_adjunction P Q U M HM).
    - intros [F HF]. exact (right_adjoint_preserves_meets P Q U F HF).
  Defined.
End Criterion.
