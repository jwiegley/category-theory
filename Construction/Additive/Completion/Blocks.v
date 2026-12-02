From Stdlib Require Import Vectors.Fin Logic.Eqdep_dec.
Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Construction.Opposite.
Require Import Category.Structure.Cartesian.
Require Import Category.Structure.Cocartesian.
Require Import Category.Structure.Biproduct.
Require Import Category.Structure.Preadditive.
Require Import Category.Structure.Additive.
Require Import Category.Structure.AbCategory.
Require Import Category.Structure.Semiadditive.
Require Export Category.Construction.Additive.Completion.Matrix.

Generalizable All Variables.

(** Concatenation splits columns into a left block and a right block. The
    only transports below identify finite positions, not source objects. *)
Definition block_pos (m n : nat) := (Fin.t m + Fin.t n)%type.

Fixpoint block_cut (m n : nat) : Fin.t (m + n) → block_pos m n :=
  match m as l return Fin.t (l + n) → block_pos l n with
  | O => fun j => Datatypes.inr j
  | S l => fun j => Fin.caseS' j (fun _ => block_pos (S l) n)
       (Datatypes.inl Fin.F1)
       (fun k => match block_cut l n k with
                 | Datatypes.inl i => Datatypes.inl (Fin.FS i)
                 | Datatypes.inr i => Datatypes.inr i
                 end)
  end.

Definition block_paste {m n} (u : block_pos m n) : Fin.t (m + n) :=
  match u with
  | Datatypes.inl i => Fin.L n i
  | Datatypes.inr j => Fin.R m j
  end.

Local Lemma block_cut_l {m} (n : nat) (i : Fin.t m) :
  block_cut m n (Fin.L n i) = Datatypes.inl i.
Proof.
  induction i as [m|m i IH]; cbn [Fin.L block_cut Fin.caseS'].
  - reflexivity.
  - now rewrite IH.
Qed.

Local Lemma block_cut_r (m : nat) {n} (j : Fin.t n) :
  block_cut m n (Fin.R m j) = Datatypes.inr j.
Proof.
  induction m as [|m IH]; cbn [Fin.R block_cut Fin.caseS'].
  - reflexivity.
  - now rewrite IH.
Qed.

Lemma block_cut_paste {m n} (u : block_pos m n) :
  block_cut m n (block_paste u) = u.
Proof. destruct u as [i|j]; [apply block_cut_l|apply block_cut_r]. Qed.

Lemma block_paste_cut (m n : nat) :
  ∀ j : Fin.t (m + n), block_paste (block_cut m n j) = j.
Proof.
  induction m as [|m IH]; intro j.
  - reflexivity.
  - pattern j; apply (Fin.caseS' j).
    + reflexivity.
    + intro k. cbn [block_cut Fin.caseS'].
      specialize (IH k). destruct (block_cut m n k) as [i|i];
        cbn [block_paste Fin.L Fin.R] in *; now f_equal.
Qed.

Local Definition block_dec {m n} (u v : block_pos m n) : {u=v}+{u<>v}.
Proof. decide equality; apply Fin.eq_dec. Defined.

Section Concatenate.
Context {C : Category} `{P : @Preadditive C}.
Local Abbreviation E := (@Add C P).

Section TwoBlocks.
Context (X Y : AddTuple C).
Local Abbreviation U := (block_pos (tuple_length X) (tuple_length Y)).
Local Abbreviation cut := (block_cut (tuple_length X) (tuple_length Y)).

Definition block_label (u : U) : C :=
  match u with
  | Datatypes.inl i => tuple_at X i
  | Datatypes.inr j => tuple_at Y j
  end.
Definition add_concat : AddTuple C :=
  {| tuple_length := tuple_length X + tuple_length Y;
     tuple_at := fun k => block_label (cut k) |}.

Local Definition block_leg_at k u (e : cut k = u) :
  add_single (block_label u) ~{E}~> add_concat :=
  eq_rect (cut k) (fun v => add_single (block_label v) ~{E}~> add_concat)
    (add_inj add_concat k) u e.
Local Definition block_leg (u : U) :=
  block_leg_at (block_paste u) u (block_cut_paste u).

Local Lemma block_leg_transport l k (e : l = k) :
  block_leg_at l (cut k) (f_equal cut e) ≈ add_inj add_concat k.
Proof. destruct e; reflexivity. Qed.

Local Lemma block_leg_cut k : block_leg (cut k) ≈ add_inj add_concat k.
Proof.
  unfold block_leg. rewrite (UIP_dec block_dec (block_cut_paste (cut k))
                              (f_equal cut (block_paste_cut _ _ k))).
  apply block_leg_transport.
Qed.

Definition add_block_inl : X ~{E}~> add_concat :=
  fun r i => block_leg (Datatypes.inl i) r Fin.F1.
Definition add_block_inr : Y ~{E}~> add_concat :=
  fun r j => block_leg (Datatypes.inr j) r Fin.F1.

Section Copair.
Context (W : AddTuple C) (f : X ~{E}~> W) (g : Y ~{E}~> W).
Local Definition block_column r (u : U) : block_label u ~{C}~> tuple_at W r :=
  match u as v return block_label v ~{C}~> tuple_at W r with
  | Datatypes.inl i => f r i
  | Datatypes.inr j => g r j
  end.

Definition add_copair : add_concat ~{E}~> W :=
  fun r k => block_column r (cut k).

Local Lemma block_beta_at k u (e : cut k = u) r l :
  (add_copair ∘[E] block_leg_at k u e) r l ≈ block_column r u.
Proof. destruct e; exact (add_take_column add_copair k r l). Qed.

Lemma add_copair_l : add_copair ∘[E] add_block_inl ≈ f.
Proof. intros r i; exact (block_beta_at _ _ (block_cut_paste (Datatypes.inl i)) r Fin.F1). Qed.
Lemma add_copair_r : add_copair ∘[E] add_block_inr ≈ g.
Proof. intros r i; exact (block_beta_at _ _ (block_cut_paste (Datatypes.inr i)) r Fin.F1). Qed.

Lemma add_copair_unique (h : add_concat ~{E}~> W)
  (Hl : h ∘[E] add_block_inl ≈ f) (Hr : h ∘[E] add_block_inr ≈ g) :
  h ≈ add_copair.
Proof.
  assert (H : ∀ (u : U) r, (h ∘[E] block_leg u) r Fin.F1 ≈ block_column r u).
  { intros [i|j] r; [exact (Hl r i)|exact (Hr r j)]. }
  intros r k. transitivity ((h ∘[E] add_inj add_concat k) r Fin.F1).
  - symmetry; exact (add_take_column h k r Fin.F1).
  - transitivity ((h ∘[E] block_leg (cut k)) r Fin.F1).
    + assert (K : h ∘[E] block_leg (cut k) ≈ h ∘[E] add_inj add_concat k)
        by now rewrite block_leg_cut.
      symmetry; exact (K r Fin.F1).
    + exact (H (cut k) r).
Qed.
End Copair.
End TwoBlocks.

Definition Add_Cocartesian : @Cocartesian E.
Proof using C P.
  refine (@Build_Cartesian (E^op) add_concat
    (fun W X Y f g => add_copair X Y W f g) add_block_inl add_block_inr _ _).
  - intros W X Y f f' H g g' K r k.
    assert (Hu : ∀ u : block_pos (tuple_length X) (tuple_length Y),
      block_column X Y W f g r u ≈ block_column X Y W f' g' r u).
    { intros [i|j]; [exact (H r i)|exact (K r j)]. }
    exact (Hu (block_cut _ _ k)).
  - intros W X Y f g h. split.
    + intro H. split.
      * transitivity (add_copair X Y W f g ∘[E] add_block_inl X Y).
        -- apply (@compose_respects E X (add_concat X Y) W); [exact H|reflexivity].
        -- exact (add_copair_l X Y W f g).
      * transitivity (add_copair X Y W f g ∘[E] add_block_inr X Y).
        -- apply (@compose_respects E Y (add_concat X Y) W); [exact H|reflexivity].
        -- exact (add_copair_r X Y W f g).
    + intros [Hl Hr]; exact (add_copair_unique X Y W f g h Hl Hr).
Defined.

Definition Add_biproducts : @HasBiproducts E (@Add_zero C P) :=
  @cocartesian_has_biproducts E (@Add_zero C P) (@Add_Preadditive C P) Add_Cocartesian.
End Concatenate.

(** The empty tuple and concatenation give the chosen finite sums. *)
#[export] Instance Add_additive {C : Category} (AC : AbEnriched C) :
  Additive (@Add C (@abenriched_preadditive C AC)) :=
  let P := @abenriched_preadditive C AC in
  @Build_Additive (@Add C P) (@Add_zero C P) (@Add_Preadditive C P)
    (@Add_biproducts C P) (@abneg (@Add C P) (@Add_AbEnriched C AC))
    (@abneg_respects (@Add C P) (@Add_AbEnriched C AC))
    (@padd_abneg (@Add C P) (@Add_AbEnriched C AC)).
