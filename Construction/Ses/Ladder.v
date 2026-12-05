Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Morphisms.
Require Import Category.Construction.Comma.
Require Import Category.Construction.Arrow.
Require Import Category.Construction.Comma.Diagram.
Require Import Category.Construction.Subcategory.
Require Import Category.Structure.Terminal.
Require Import Category.Structure.Initial.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Additive.
Require Import Category.Structure.Kernel.
Require Import Category.Structure.Abelian.
Require Import Category.Structure.Abelian.Exact.

(** Mac Lane, CWM, §VIII.4. In the comma category (cod ↓ Id), an object
    is a composable pair and an arrow is a square followed by a third
    component making the second square commute. Short exactness selects
    objects, not arrows: every commuting ladder between selected rows
    is retained. Neither composition nor hom-setoid equality compares
    the proofs of the squares or the proofs of exactness. *)
Section Ladders.
Context {C : Category}.

Definition ComposablePairs : Category := (@Arrow_cod C ↓ Id[C]).

Definition Ses_Sub (A : Abelian C) : Subcategory ComposablePairs :=
  @Build_Subcategory ComposablePairs
    (fun X => @ShortExact C A _ _ _ (projT2 (fst (projT1 X))) (projT2 X))
    (fun _ _ _ _ _ => True) (fun _ _ _ _ _ _ _ _ _ _ => I) (fun _ _ => I).

Definition Ses (A : Abelian C) : Category := Sub ComposablePairs (Ses_Sub A).

Context {A : Abelian C}.
Local Notation "'S'" := (Ses A).

Definition ses_row {a b c : C} {i : a ~> b} {p : b ~> c} (H : ShortExact i p) : S :=
  (((((a, b); i), c); p); H).

Definition ses_left   (X : S) : C := fst (projT1 (fst (projT1 (projT1 X)))).
Definition ses_middle (X : S) : C := snd (projT1 (fst (projT1 (projT1 X)))).
Definition ses_right  (X : S) : C := snd (projT1 (projT1 X)).
Definition ses_in (X : S) : ses_left X ~> ses_middle X := projT2 (fst (projT1 (projT1 X))).
Definition ses_out (X : S) : ses_middle X ~> ses_right X := projT2 (projT1 X).
Definition ses_exact (X : S) : ShortExact (ses_in X) (ses_out X) := projT2 X.

Definition ses_ladder {X Y : S}
  (a : ses_left X ~> ses_left Y) (b : ses_middle X ~> ses_middle Y)
  (c : ses_right X ~> ses_right Y)
  (L : ses_in Y ∘ a ≈ b ∘ ses_in X) (R : ses_out Y ∘ b ≈ c ∘ ses_out X) : X ~{S}~> Y :=
  (((((a, b); L), c); R); I).

Definition ses_left_map {X Y : S} (u : X ~{S}~> Y) : ses_left X ~> ses_left Y :=
  fst (projT1 (fst (projT1 (projT1 u)))).
Definition ses_middle_map {X Y : S} (u : X ~{S}~> Y) : ses_middle X ~> ses_middle Y :=
  snd (projT1 (fst (projT1 (projT1 u)))).
Definition ses_right_map {X Y : S} (u : X ~{S}~> Y) : ses_right X ~> ses_right Y :=
  snd (projT1 (projT1 u)).
Definition ses_left_square {X Y : S} (u : X ~{S}~> Y) :
  ses_in Y ∘ ses_left_map u ≈ ses_middle_map u ∘ ses_in X := Arrow_square _ _ (fst (projT1 (projT1 u))).
Definition ses_right_square {X Y : S} (u : X ~{S}~> Y) :
  ses_out Y ∘ ses_middle_map u ≈ ses_right_map u ∘ ses_out X := projT2 (projT1 u).

(** Monicity of the target inclusion and epicity of the source quotient
    determine a ladder from its middle arrow. The converse is projection
    out of the componentwise hom-setoid. *)
Lemma ses_middle_ext {X Y : S} (u v : X ~{S}~> Y) :
  ses_middle_map u ≈ ses_middle_map v → u ≈ v.
Proof.
  intro H; split; [split |].
  - apply (@monic C _ _ (ses_in Y) (kernel_monic (short_exact_kernel (ses_exact Y)))).
    now rewrite (ses_left_square u), (ses_left_square v), H.
  - exact H.
  - apply (@epic C _ _ (ses_out X) (cokernel_epic (short_exact_cokernel (ses_exact X)))).
    now rewrite <- (ses_right_square u), <- (ses_right_square v), H.
Qed.

Definition ses_middle_congr {X Y : S} {u v : X ~{S}~> Y} (E : u ≈ v) :
  ses_middle_map u ≈ ses_middle_map v := snd (fst E).

Definition SesMiddle : S ⟶ C :=
  (Arrow_cod ◯ @comma_proj1 (@Arrow C) C C Arrow_cod Id[C] ◯ Incl ComposablePairs (Ses_Sub A))%functor.

#[export] Instance SesMiddle_Faithful : Faithful SesMiddle :=
  @Build_Faithful S C SesMiddle (@ses_middle_ext).

(** The two elementary rows on x, with identity on the outgoing or
    incoming leg respectively. The chosen zero object is the terminal
    representative; [zero_coincide] also makes it initial. *)
Definition ses_on_right (x : C) : S.
Proof.
  apply (@ses_row zero_obj x x zero_mor id).
  split; [apply (snd (exact_at_zero_left _)) | split].
  - constructor; intros; apply (@one_unique C zero_terminal).
  - apply (snd (exact_at_zero_left _)), id_monic.
  - apply (snd (exact_at_zero_right _)), id_epic.
Defined.

Definition ses_on_left (x : C) : S.
Proof.
  apply (@ses_row x x zero_obj id zero_mor).
  split; [apply (snd (exact_at_zero_left _)), id_monic | split].
  - apply (snd (exact_at_zero_right _)), id_epic.
  - apply (snd (exact_at_zero_right _)); constructor; intros.
    apply (@zero_unique C (Initial_iso zero_initial zero_obj zero_coincide)).
Defined.

End Ladders.
