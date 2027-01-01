Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Structure.Dagger.
Require Import Category.Construction.Subcategory.
Require Import Category.Construction.Subcategory.Dagger.
Require Import Category.Instance.Rel.
Require Import Category.Instance.Rel.Dagger.

Generalizable All Variables.

(** * Dagger subcategories of [Rel]: finite sets and partial injections *)

(* Karvonen, "The Way of the Dagger" (2018), Example 2.1.2: FinRel is a full
   subcategory of Rel and PInj a wide one, and both inherit the converse as
   their dagger.  PInj is not full, so [DaggerClosed] is weaker than
   [Full].

   The [FinRel] below is not the one of Instance/FinRel.v, whose objects are
   natural numbers standing for [Fin.t n].  The two share a short name, and
   in a file importing both the later import shadows the earlier, so qualify
   the name there; no comparison is made here. *)

(** ** Finite sets and all relations between them *)

(* A type with a list of all its elements.  The list is data, as in
   Construction/Subcategory/Finite.v, so one type can give several
   isomorphic objects. *)
Definition FiniteType (A : Type) : Type :=
  { l : list A | ∀ a : A, List.In a l }.

Definition FinRels : Subcategory Rel :=
  @Build_Subcategory Rel FiniteType
    (fun _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ _ _ _ _ => I)
    (fun _ _ => I).

Definition FinRels_Full : Subcategory.Full Rel FinRels :=
  fun _ _ _ _ _ => I.

Definition FinRel : Category := Sub Rel FinRels.

Definition FinRel_Dagger : DaggerCategory FinRel :=
  Full_Sub_Dagger FinRels_Full.

Definition bool_FiniteType : FiniteType bool.
Proof.
  exists (cons true (cons false nil)).
  intros [|]; simpl; auto.
Defined.

Definition FinRel_bool : FinRel :=
  @existT (obj[Rel]) (sobj Rel FinRels) bool bool_FiniteType.

(* The relation holding of (true, false) alone.  Its dagger holds of
   (false, true) alone, so this dagger is not the identity. *)
Definition true_false : FinRel_bool ~{FinRel}~> FinRel_bool :=
  ((fun a b : bool => a = true /\ b = false); I).

Lemma true_false_dagger :
  @dagger _ FinRel_Dagger _ _ true_false ≈ true_false → False.
Proof.
  intro H; simpl in H.
  destruct (H false true) as [K _].
  destruct (K (conj eq_refl eq_refl)) as [E _].
  discriminate E.
Qed.

(** ** Partial injections *)

(* Single-valued in both directions. *)
Definition PartialInjection {A B : Type} (R : A ~{Rel}~> B) : Prop :=
  (∀ a b b', R a b → R a b' → b = b') /\
  (∀ a a' b, R a b → R a' b → a = a').

#[export] Instance PartialInjection_respects {A B : Type} :
  Proper (equiv ==> iff) (@PartialInjection A B).
Proof.
  assert (H : ∀ R S : A ~{Rel}~> B,
             R ≈ S → PartialInjection R → PartialInjection S).
  { intros R S E [H1 H2]; split.
    - intros a b b' K K'.
      exact (H1 a b b' (snd (E a b) K) (snd (E a b') K')).
    - intros a a' b K K'.
      exact (H2 a a' b (snd (E a b) K) (snd (E a' b) K')). }
  intros R S E; split; apply H; [ exact E | symmetry; exact E ].
Qed.

Lemma PartialInjection_id (A : Type) : PartialInjection (@id Rel A).
Proof.
  split.
  - intros a b b' H H'; destruct H, H'; reflexivity.
  - intros a a' b H H'; destruct H, H'; reflexivity.
Qed.

Lemma PartialInjection_compose {A B E : Type}
  (R : B ~{Rel}~> E) (T : A ~{Rel}~> B) :
  PartialInjection R → PartialInjection T → PartialInjection (R ∘ T).
Proof.
  intros [R1 R2] [T1 T2]; split.
  - intros a c c' [b [Hb Hc]] [b' [Hb' Hc']].
    rewrite (T1 a b' b Hb' Hb) in Hc'.
    exact (R1 b c c' Hc Hc').
  - intros a a' c [b [Hb Hc]] [b' [Hb' Hc']].
    rewrite (R2 b' b c Hc' Hc) in Hb'.
    exact (T2 a a' b Hb Hb').
Qed.

Definition PInjs : Subcategory Rel :=
  @Build_Subcategory Rel (fun _ => True)
    (fun _ _ _ _ R => PartialInjection R)
    (fun _ _ _ _ _ _ R T HR HT => PartialInjection_compose R T HR HT)
    (fun A _ => PartialInjection_id A).

Definition PInjs_Wide : Wide Rel PInjs := fun _ => I.

(* The converse exchanges the two halves of the definition. *)
Lemma PInjs_DaggerClosed : DaggerClosed PInjs.
Proof.
  intros A B ox oy R [H1 H2]; split.
  - intros b a a' H H'; exact (H2 a a' b H H').
  - intros b b' a H H'; exact (H1 a b b' H H').
Qed.

Definition PInj : Category := Sub Rel PInjs.

Definition PInj_Dagger : DaggerCategory PInj := Sub_Dagger PInjs_DaggerClosed.

(* The total relation on [bool] is not single-valued. *)
Lemma PInjs_not_Full : Subcategory.Full Rel PInjs → False.
Proof.
  intro F.
  destruct (F bool bool I I (fun _ _ : bool => True)) as [H _].
  discriminate (H true true false I I).
Qed.
