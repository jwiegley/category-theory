Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Morphisms.
Require Import Category.Theory.Morphisms.Stability.
Require Import Category.Construction.Opposite.
Require Import Category.Construction.Ses.Ladder.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Additive.
Require Import Category.Structure.Kernel.
Require Import Category.Structure.Kernel.Universal.
Require Import Category.Structure.Pullback.
Require Import Category.Structure.Pushout.
Require Import Category.Structure.Abelian.
Require Import Category.Structure.Abelian.Exact.
Require Import Category.Structure.Abelian.Pullback.
Require Import Category.Structure.Abelian.Member.Lift.

(** * The connecting arrow (Mac Lane, CWM, §VIII.4, Lemma 5)

    Pull back the top row along [ker h] and push out the bottom row
    along [coker f]. The composite from the new top middle object to
    the new bottom middle object kills the new kernel, so descends to
    [Ker h]. Its descent is killed by the new quotient, so lands in
    [Coker f]. Both factorizations are through the *given* legs. *)
Section Boundary.
Context {C : Category} {A : Abelian C} {X Y : Ses A} (u : X ~{Ses A}~> Y).
Local Abbreviation f := (ses_left_map u).
Local Abbreviation g := (ses_middle_map u).
Local Abbreviation h := (ses_right_map u).
Local Abbreviation k := (abelian_kernel h).
Local Abbreviation q := (abelian_coker f).
Let P := abelian_pullback (ses_out X) k.
Let Q := abelian_pushout (ses_in Y) q.
Local Abbreviation b := (pullback_fst _ _ P).
Local Abbreviation v := (pullback_snd _ _ P).
Local Abbreviation c := (pushout_in1 Q).
Local Abbreviation n := (pushout_in2 Q).
Let PS := pullback_is_pullback _ _ P.
Let QS := @pullback_is_pullback (C^op) _ _ _ _ _ Q.
Let L := short_exact_kernel (ses_exact X).
Let R := short_exact_cokernel (ses_exact Y).
Let U := abelian_pullback_SES PS (ses_exact X).
Let V := abelian_pushout_SES QS (ses_exact Y).
Local Abbreviation zeros := (ZeroMorphisms_of_ZeroObject (@additive_zero C abelian_additive)).
Local Abbreviation j := (pullback_kernel_lift (ZM := zeros) PS L).
Local Abbreviation t := (pushout_cokernel_desc QS R).

Local Lemma kills_inclusion : ((c ∘ g) ∘ b) ∘ j ≈ zero_mor.
Proof.
  rewrite <- comp_assoc, (fst (pullback_kernel_legs (ZM := zeros) PS L)), <- comp_assoc, <- (ses_left_square u),
    comp_assoc, (pushout_commutes Q), <- comp_assoc, (cokernel_comp_zero (abelian_coker_is f)).
  apply zero_mor_left.
Qed.
Let across := cokernel_desc (short_exact_cokernel U) _ kills_inclusion.
Local Lemma killed_by_projection : t ∘ unique_obj across ≈ zero_mor.
Proof.
  apply (@epic C _ _ _ (cokernel_epic (short_exact_cokernel U))).
  rewrite <- comp_assoc, (unique_property across), !comp_assoc,
    (fst (pushout_cokernel_legs QS R)), (ses_right_square u), <- comp_assoc,
    (pullback_commutes _ _ P), comp_assoc, (kernel_comp_zero (abelian_kernel_is h)), !zero_mor_right.
  reflexivity.
Qed.
Let into := kernel_desc (short_exact_kernel V) _ killed_by_projection.
Definition snake_connecting : abelian_kernel_obj h ~> abelian_coker_obj f := unique_obj into.

(** The zig-zag equation on compatible representatives. The quotient
    [q] erases the choice of left-end lift; the equation does not assert
    that a representative [z] always lifts through [ses_out X] on its
    original domain. *)
Lemma snake_zigzag {d : C} (z : d ~> abelian_kernel_obj h)
  (x : d ~> ses_middle X) (y : d ~> ses_left Y)
  (E : ses_out X ∘ x ≈ k ∘ z) (F : g ∘ x ≈ ses_in Y ∘ y) :
  snake_connecting ∘ z ≈ q ∘ y.
Proof using Type PS QS U V into across.
  destruct (ump_pullbacks _ _ P d x z E) as [w [Bx Vz] _].
  apply (@monic C _ _ _ (kernel_monic (short_exact_kernel V))).
  rewrite comp_assoc, (unique_property into), <- Vz, comp_assoc, (unique_property across),
    <- (comp_assoc (c ∘ g) b w), Bx, <- (comp_assoc c g x), F, comp_assoc, (pushout_commutes Q).
  apply comp_assoc_sym.
Qed.

(** Every representative has such a zig-zag after an epic refinement.
    This existence statement gives no choice of a section of the cover. *)
Lemma snake_local_zigzag {d : C} (z : d ~> abelian_kernel_obj h) :
  ∃ (s : C) (p : s ~> d) (x : s ~> ses_middle X) (y : s ~> ses_left Y),
    Epic p ∧ (ses_out X ∘ x ≈ k ∘ (z ∘ p)) ∧
      (g ∘ x ≈ ses_in Y ∘ y) ∧ (snake_connecting ∘ (z ∘ p) ≈ q ∘ y).
Proof using Type PS QS U V into across.
  destruct (epic_local_lift _ (cokernel_epic (short_exact_cokernel (ses_exact X))) (k ∘ z))
    as [s [p [x [Ep Ex]]]].
  assert (E : ses_out X ∘ x ≈ k ∘ (z ∘ p)) by (now rewrite comp_assoc).
  assert (Z : ses_out Y ∘ (g ∘ x) ≈ zero_mor).
  { now rewrite comp_assoc, (ses_right_square u), <- comp_assoc, E, comp_assoc,
      (kernel_comp_zero (abelian_kernel_is h)), zero_mor_right. }
  destruct (kernel_desc (short_exact_kernel (ses_exact Y)) _ Z) as [y Hy _].
  exists s, p, x, y. split; [exact Ep | split; [exact E |]].
  split; [now symmetry | exact (snake_zigzag _ _ _ E (symmetry Hy))].
Defined.
End Boundary.
