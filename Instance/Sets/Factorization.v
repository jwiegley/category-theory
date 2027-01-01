Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Morphisms.
Require Import Category.Theory.Morphisms.Classes.
Require Import Category.Theory.Orthogonality.
Require Import Category.Structure.Factorization.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Image.

(** * Uniqueness of the image in Sets

    Fong and Spivak, Seven Sketches, §7.2.1, p. 227. The preimages
    supplied by [epic_implies_surjective] are data (from the cokernel
    pair), not a section in [Sets]: the choice of representative need
    not respect ≈. But its composite with the top of a lifting square
    does respect ≈, since the right leg is injective. No choice axiom
    or classifier for [Sets] is needed. *)

Lemma sets_epi_mono_orthogonal {A B X Y : SetoidObject}
    (e : A ~{Sets}~> B) (m : X ~{Sets}~> Y) :
  Epic e → Monic m → e ⫫ m.
Proof.
  intros E M; constructor; intros u v comm.
  pose (pre := epic_implies_surjective e E).
  pose (d := fun b : B => u (`1 (pre b))).
  assert (lower : ∀ b : B, m (d b) ≈ v b).
  { intro b; transitivity (v (e (`1 (pre b)))).
    - exact (comm (`1 (pre b))).
    - apply (proper_morphism v); exact (`2 (pre b)). }
  pose (inj := snd (injectivity_is_monic m) M).
  assert (resp : Proper (equiv ==> equiv) d).
  { intros b b' H; apply inj; rewrite !lower; now apply (proper_morphism v). }
  refine {| unique_obj := {| morphism := d; proper_morphism := resp |} |}.
  - split; [| exact lower].
    intro a; apply inj; transitivity (v (e a)).
    + exact (lower (e a)).
    + symmetry; exact (comm a).
  - intros d' [_ H]; apply (monic (Monic := M)); rewrite H; exact lower.
Defined.

Definition Sets_OFS : OFS (@EpiClass Sets) (@MonoClass Sets).
Proof.
  refine (@Build_OFS Sets EpiClass MonoClass _ _
            (@Sets_Image_Factorization) (@sets_epi_mono_orthogonal)).
  - intros x y f g Hfg E; constructor; intros z a b Hab.
    apply (epic (Epic := E)); now rewrite Hfg.
  - intros x y f g Hfg M; constructor; intros z a b Hab.
    apply (monic (Monic := M)); now rewrite Hfg.
Defined.

Section ImageUniqueness.
Context {X Y : SetoidObject} (f : X ~{Sets}~> Y).
Context (F : Factorization f EpiClass MonoClass).

Corollary sets_image_unique :
  ∃ i : Sets_Image f ≅[Sets] fact_mid F,
    (to i ∘ Sets_Image_epi f ≈ fact_e F) ∧
    (fact_m F ∘ to i ≈ Sets_Image_mono f).
Proof.
  exact (factorization_unique (O := Sets_OFS) (Sets_Image_Factorization f) F).
Qed.

(* Even the triangle with the surjection alone determines the comparison. *)
Corollary sets_image_comparison_unique (d d' : Sets_Image f ~{Sets}~> fact_mid F) :
  d ∘ Sets_Image_epi f ≈ fact_e F → d' ∘ Sets_Image_epi f ≈ fact_e F → d ≈ d'.
Proof.
  intros H H'; apply (epic (Epic := Sets_Image_epi_epic f)); now rewrite H, H'.
Qed.

End ImageUniqueness.
