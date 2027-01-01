Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Morphisms.
Require Import Category.Structure.Pullback.
Require Import Category.Structure.Coequalizer.
Require Import Category.Structure.Regular.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Image.
Require Import Category.Instance.Sets.Pullback.
Require Import Category.Instance.Sets.Quotient.
Require Import Category.Instance.Sets.QuotObj.
Require Import Category.Instance.Sets.Regular.

Generalizable All Variables.

(** * Epimorphisms of [Sets] are effective *)

(* nLab: https://ncatlab.org/nlab/show/effective+epimorphism
   nLab: https://ncatlab.org/nlab/show/regular+epimorphism

   Adámek, Herrlich and Strecker, "Abstract and Concrete Categories",
   Examples 7.72(1); UniMath, [isCoeqKernelPairSet] and [EffectiveEpis_HSET]
   (CategoryTheory/Categories/HSET/Structures.v).

   A morphism is an effective epimorphism when it is the coequalizer of its
   kernel pair.  In [Sets] every epimorphism is one: an epimorphism is
   surjective, and a map out of A that identifies whatever f identifies
   descends along a surjection f by evaluation at a preimage.  No choice
   principle is used, because [epic_implies_surjective] returns the preimages
   as data.

   Effective does not mean split.  A chosen preimage function need not
   respect `≈`, but composing it with a map respecting the kernel pair always
   gives a respectful function.
   [sets_coarsen_effective_split_dec] records the difference: that arrow is
   effective for every P, and a section of it decides P.

   Universes, by [About] on Rocq 9.3.0: [epic_implies_surjective] and
   [Sets_HasPullbacks] meet at one instance, so [sets_epic_kernel_pair_coeq]
   is stated over [Sets@{u0 u}] with [u0 < u], and otherwise carries only
   upper bounds from the stdlib projections.

   Pullback stability is not proved here, so this is not an instance of
   [Regular]. *)

(** ** A surjection is the coequalizer of its kernel pair *)

Definition sets_surjection_ker_coeq {A B : Sets} (f : A ~{Sets}~> B)
  (Hs : ∀ b : carrier B, ∃ a : carrier A, f a ≈ b) :
  IsCoequalizer (sets_ker_fst f) (sets_ker_snd f) B f.
Proof.
  unshelve refine {| cofork := _ |}.
  - exact (sets_ker_related f).
  - intros Z h Hh.
    (* h identifies whatever f identifies: read Hh at a kernel-pair point. *)
    assert (K : ∀ u v : carrier A, f u ≈ f v → h u ≈ h v)
      by (intros u v H; exact (Hh (sets_ker_pair f u v H))).
    unshelve eapply Build_Unique.
    + unshelve refine {| morphism := fun b => h (`1 (Hs b)) |}.
      intros b b' Hb.
      apply K.
      rewrite (`2 (Hs b)), (`2 (Hs b')).
      exact Hb.
    + intro a; exact (K _ _ (`2 (Hs (f a)))).
    + intros v Hv b; simpl.
      rewrite <- (Hv (`1 (Hs b))); simpl.
      exact (proper_morphism v _ _ (`2 (Hs b))).
Defined.

(** ** Every epimorphism is effective, hence regular *)

Definition sets_epic_ker_coeq {A B : Sets} (f : A ~{Sets}~> B) (E : Epic f) :
  IsCoequalizer (sets_ker_fst f) (sets_ker_snd f) B f :=
  sets_surjection_ker_coeq f (epic_implies_surjective f E).

(* The same statement about the generic kernel pair of Structure/Regular.v,
   whose object and projections are the ones above by conversion. *)
Definition sets_epic_kernel_pair_coeq {A B : Sets} (f : A ~{Sets}~> B)
  (E : Epic f) :
  IsCoequalizer (pullback_fst f f (kernel_pair f))
                (pullback_snd f f (kernel_pair f)) B f :=
  sets_epic_ker_coeq f E.

Definition sets_epic_RegularEpi {A B : Sets} (f : A ~{Sets}~> B)
  (E : Epic f) : RegularEpi f :=
  {| regepi_dom     := sets_ker f
   ; regepi_p1      := sets_ker_fst f
   ; regepi_p2      := sets_ker_snd f
   ; regepi_is_coeq := sets_epic_ker_coeq f E |}.

Definition sets_epic_iff_RegularEpi {A B : Sets} (f : A ~{Sets}~> B) :
  Epic f ↔ RegularEpi f :=
  (sets_epic_RegularEpi f, regular_epi_epic f).

Definition sets_RegularEpi_iff_surjective {A B : Sets} (f : A ~{Sets}~> B) :
  RegularEpi f ↔ (∀ b : carrier B, ∃ a : carrier A, f a ≈ b) :=
  (fun R => epic_implies_surjective f (regular_epi_epic f R),
   fun Hs => sets_epic_RegularEpi f (surjective_implies_epic f Hs)).

(** ** The first isomorphism theorem for setoids *)

(* The quotient of A by "same value under f". *)
Definition sets_ker_quotient {A B : Sets} (f : A ~{Sets}~> B) : Sets :=
  SetsQuotient A (sets_coimage_rel f) (sets_coimage_rel_Equivalence f).

Definition sets_ker_quotient_proj {A B : Sets} (f : A ~{Sets}~> B) :
  A ~{Sets}~> sets_ker_quotient f :=
  sets_quot_proj A (sets_coimage_rel f) (sets_coimage_rel_Equivalence f)
    (sets_coimage_rel_coarser f).

(* The quotient has the carrier of A, so one direction is f itself and the
   other picks a preimage.  Built directly rather than from
   [coequalizer_unique], which is closed by [Qed] and would hide both
   functions. *)
Definition sets_first_iso {A B : Sets} (f : A ~{Sets}~> B) (E : Epic f) :
  sets_ker_quotient f ≅[Sets] B.
Proof.
  pose proof (epic_implies_surjective f E) as Hs.
  unshelve refine {| to := _ ; from := _ |}.
  - unshelve refine {| morphism := fun a : carrier A => f a |}.
    intros a a' H; exact H.
  - unshelve refine {| morphism := fun b => `1 (Hs b) |}.
    intros b b' Hb.
    change (f (`1 (Hs b)) ≈ f (`1 (Hs b'))).
    rewrite (`2 (Hs b)), (`2 (Hs b')).
    exact Hb.
  - intro b; exact (`2 (Hs b)).
  - intro a; exact (`2 (Hs (f a))).
Defined.

Lemma sets_first_iso_to {A B : Sets} (f : A ~{Sets}~> B) (E : Epic f) :
  to (sets_first_iso f E) ∘ sets_ker_quotient_proj f ≈ f.
Proof. intro a; simpl; reflexivity. Qed.

Lemma sets_first_iso_from {A B : Sets} (f : A ~{Sets}~> B) (E : Epic f) :
  from (sets_first_iso f E) ∘ f ≈ sets_ker_quotient_proj f.
Proof.
  intro a.
  exact (`2 (epic_implies_surjective f E (f a))).
Qed.

(** ** Effective is not split *)

(* [sets_coarsen P] is the coequalizer of its kernel pair whatever P is, and
   a section of it decides P. *)
Theorem sets_coarsen_effective_split_dec (P : Prop) :
  IsCoequalizer (sets_ker_fst (sets_coarsen P)) (sets_ker_snd (sets_coarsen P))
    (sets_coarse P) (sets_coarsen P)
  ∧ (Retraction (sets_coarsen P) → (P + (P → False))%type).
Proof.
  split.
  - exact (sets_epic_ker_coeq (sets_coarsen P) (sets_coarsen_epic P)).
  - exact (sets_coarsen_retraction_dec P).
Defined.

(** ** Examples *)

(* The epi leg of the image factorization, for every setoid map. *)
Definition sets_image_epi_ker_coeq {X Y : Sets} (f : X ~{Sets}~> Y) :
  IsCoequalizer (sets_ker_fst (Sets_Image_epi f))
    (sets_ker_snd (Sets_Image_epi f)) (Sets_Image f) (Sets_Image_epi f) :=
  sets_epic_ker_coeq (Sets_Image_epi f) (Sets_Image_epi_epic f).

(* The projection of the naturals onto parity classes. *)
Definition parity_proj :
  NatDiscrete ~{Sets}~>
    SetsQuotient NatDiscrete nat_parity nat_parity_Equivalence :=
  sets_quot_proj NatDiscrete nat_parity nat_parity_Equivalence
    nat_parity_coarser.

Definition parity_proj_ker_coeq :
  IsCoequalizer (sets_ker_fst parity_proj) (sets_ker_snd parity_proj)
    (SetsQuotient NatDiscrete nat_parity nat_parity_Equivalence)
    parity_proj :=
  sets_surjection_ker_coeq parity_proj
    (fun n => existT (fun a : carrier NatDiscrete => parity_proj a ≈ n) n
                (@Equivalence_Reflexive _ _ nat_parity_Equivalence n)).

(* Its kernel pair relates 0 and 2, which are distinct naturals. *)
Example parity_ker_0_2 : carrier (sets_ker parity_proj) :=
  sets_ker_pair parity_proj 0%nat 2%nat eq_refl.
