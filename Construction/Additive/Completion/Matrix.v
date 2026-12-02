From Stdlib Require Import Vectors.Fin Logic.Eqdep_dec.

Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Structure.Preadditive.
Require Import Category.Structure.AbCategory.
Require Import Category.Structure.Biproduct.Finite.
Require Import Category.Structure.Terminal.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Biproduct.
Require Import Category.Structure.Preadditive.ZeroObject.
Require Import Category.Structure.Additive.

Generalizable All Variables.

(** * Matrices of arrows (Mac Lane VIII.2, Exercise 6)

    A length and its family of entries represent a finite tuple, including
    the empty tuple. Rows index the target, as in Instance/Matr.v. Only
    finite positions, never objects or arrows of C, need decidable equality. *)

Record AddTuple (A : Type) := {
  tuple_length : nat;
  tuple_at : Fin.t tuple_length → A
}.
Arguments tuple_length {A} _.
Arguments tuple_at {A} _ _.

Definition add_empty (A : Type) : AddTuple A :=
  {| tuple_length := 0; tuple_at := Fin.case0 (fun _ => A) |}.

Definition add_single {A : Type} (a : A) : AddTuple A :=
  {| tuple_length := 1; tuple_at := fun _ => a |}.

Section SumLaws.
Context {C : Category} `{P : @Preadditive C}.
Context {x y : C}.

Lemma hom_sum_padd (n : nat) :
  ∀ f g : Fin.t n → (x ~> y),
    finite_hom_sum n (fun i => padd (f i) (g i))
      ≈ padd (finite_hom_sum n f) (finite_hom_sum n g).
Proof.
  induction n as [|n IH]; intros f g; cbn [finite_hom_sum].
  - symmetry; apply padd_zero_left.
  - rewrite IH, !padd_assoc. apply padd_respects; [reflexivity|].
    rewrite <- !padd_assoc. apply padd_respects; [apply padd_comm|reflexivity].
Qed.

Lemma hom_sum_exchange (m n : nat) :
  ∀ f : Fin.t m → Fin.t n → (x ~> y),
    finite_hom_sum m (fun i => finite_hom_sum n (f i))
      ≈ finite_hom_sum n (fun j => finite_hom_sum m (fun i => f i j)).
Proof.
  induction m as [|m IH]; intro f; cbn [finite_hom_sum].
  - symmetry. apply Finite.sum_all_zero; reflexivity.
  - rewrite (IH (fun i j => f (Fin.FS i) j)).
    symmetry; apply hom_sum_padd.
Qed.
End SumLaws.

Section Matrices.
Context {C : Category} `{P : @Preadditive C}.

Definition add_matrix (X Y : AddTuple C) :=
  ∀ (k : Fin.t (tuple_length Y)) (i : Fin.t (tuple_length X)),
    tuple_at X i ~> tuple_at Y k.

Definition add_delta (X : AddTuple C) : add_matrix X X :=
  fun k i =>
    match Fin.eq_dec i k with
    | Specif.left e => eq_rect i (fun j => tuple_at X i ~> tuple_at X j) id k e
    | Specif.right _ => pzero
    end.

Lemma add_delta_diag (X : AddTuple C) (i : Fin.t (tuple_length X)) :
  add_delta X i i ≈ id.
Proof.
  unfold add_delta. destruct (Fin.eq_dec i i) as [e|ne].
  - now rewrite (UIP_dec Fin.eq_dec e eq_refl).
  - now contradiction ne.
Qed.

Lemma add_delta_off (X : AddTuple C) (k i : Fin.t (tuple_length X)) :
  i <> k → add_delta X k i ≈ pzero.
Proof.
  intro ne. unfold add_delta. destruct (Fin.eq_dec i k); [contradiction|reflexivity].
Qed.

Definition add_mult {X Y Z : AddTuple C} (g : add_matrix Y Z)
  (f : add_matrix X Y) : add_matrix X Z :=
  fun k i => finite_hom_sum (tuple_length Y) (fun j => g k j ∘[C] f j i).

Lemma add_mult_id_l {X Y : AddTuple C} (f : add_matrix X Y) k i :
  add_mult (add_delta Y) f k i ≈ f k i.
Proof.
  unfold add_mult. etransitivity; [apply (Finite.sum_single _ _ k)|].
  - intros j H. now rewrite (add_delta_off Y k j H), compose_pzero_left.
  - now rewrite add_delta_diag, id_left.
Qed.

Lemma add_mult_id_r {X Y : AddTuple C} (f : add_matrix X Y) k i :
  add_mult f (add_delta X) k i ≈ f k i.
Proof.
  unfold add_mult. etransitivity; [apply (Finite.sum_single _ _ i)|].
  - intros j H. rewrite (add_delta_off X j i (fun e => H (eq_sym e))).
    apply compose_pzero_right.
  - now rewrite add_delta_diag, id_right.
Qed.

Lemma add_mult_assoc {W X Y Z : AddTuple C}
  (h : add_matrix Y Z) (g : add_matrix X Y) (f : add_matrix W X) k i :
  add_mult h (add_mult g f) k i ≈ add_mult (add_mult h g) f k i.
Proof.
  unfold add_mult. etransitivity.
  { apply finite_hom_sum_respects; intro j. apply compose_finite_hom_sum. }
  etransitivity; [apply hom_sum_exchange|].
  apply finite_hom_sum_respects; intro j.
  etransitivity; [|symmetry; apply finite_hom_sum_compose].
  apply finite_hom_sum_respects; intro l. apply comp_assoc.
Qed.

#[local] Obligation Tactic := idtac.
Program Definition Add : Category := {|
  obj := AddTuple C;
  hom := add_matrix;
  homset := fun X Y => {| Setoid.equiv := fun f g => ∀ k i, f k i ≈ g k i |};
  id := add_delta;
  compose := @add_mult
|}.
Next Obligation.
  intros X Y; simpl. equivalence. now rewrite X0, X1.
Qed.
Next Obligation.
  intros X Y Z g g' Hg f f' Hf k i. apply finite_hom_sum_respects.
  intro j. now rewrite (Hg k j), (Hf j i).
Qed.
Next Obligation. intros X Y f k i. apply add_mult_id_l. Qed.
Next Obligation. intros X Y f k i. apply add_mult_id_r. Qed.
Next Obligation. intros W X Y Z h g f k i. apply add_mult_assoc. Qed.
Next Obligation. intros W X Y Z h g f k i. symmetry; apply add_mult_assoc. Qed.

End Matrices.

(** Entrywise enrichment and the singleton embedding. *)
Section MatrixStructure.
Context {C : Category} `{P : @Preadditive C}.
Local Abbreviation E := (@Add C P).

Definition Add_Preadditive : Preadditive E.
Proof using C P.
  refine (@Build_Preadditive E
    (fun X Y f g k i => padd (f k i) (g k i))
    (fun X Y k i => pzero) _ _ _ _ _ _ _ _).
  - intros X Y f g H u v K k i. apply padd_respects; [apply H|apply K].
  - intros X Y f g h k i. apply padd_assoc.
  - intros X Y f g k i. apply padd_comm.
  - intros X Y f k i. apply padd_zero_left.
  - intros X Y Z h f g k i. etransitivity.
    + apply finite_hom_sum_respects; intro j. apply compose_padd_left.
    + apply hom_sum_padd.
  - intros X Y Z f g h k i. etransitivity.
    + apply finite_hom_sum_respects; intro j. apply compose_padd_right.
    + apply hom_sum_padd.
  - intros X Y Z f k i. apply Finite.sum_all_zero; intro j. apply compose_pzero_left.
  - intros X Y Z f k i. apply Finite.sum_all_zero; intro j. apply compose_pzero_right.
Defined.

Definition Add_zero : ZeroObject E.
Proof using C P.
  apply (@preadditive_zero_from_terminal E Add_Preadditive).
  apply (@Terminal_from_IsTerminalObj E (add_empty C)).
  apply (snd (@preadditive_terminal_iff_id_pzero E Add_Preadditive (add_empty C))).
  intros k i. exfalso; exact (Fin.case0 (fun _ => False) k).
Defined.

Lemma singleton_position (i : Fin.t 1) : i = Fin.F1.
Proof. refine (Fin.caseS' i (fun j => j = Fin.F1) eq_refl _).
  exact (Fin.case0 _).
Qed.

Definition Add_inclusion : C ⟶ E.
Proof using C P.
  refine (@Build_Functor C E (fun x => add_single x)
    (fun x y f k i => f) _ _ _).
  - intros x y f g H k i; exact H.
  - intros x k i. rewrite (singleton_position k), (singleton_position i).
    symmetry; apply add_delta_diag.
  - intros x y z f g k i. symmetry; apply padd_zero_right.
Defined.

Definition add_inj (X : AddTuple C) (i : Fin.t (tuple_length X)) :
  add_single (tuple_at X i) ~{E}~> X := fun k _ => add_delta X k i.

Definition add_pr (X : AddTuple C) (i : Fin.t (tuple_length X)) :
  X ~{E}~> add_single (tuple_at X i) := fun _ j => add_delta X i j.

Lemma add_take_column {X Y : AddTuple C} (f : X ~{E}~> Y)
  (i : Fin.t (tuple_length X)) k l :
  (f ∘[E] add_inj X i) k l ≈ f k i.
Proof. exact (add_mult_id_r f k i). Qed.

Lemma add_take_row {X Y : AddTuple C} (f : X ~{E}~> Y)
  (j : Fin.t (tuple_length Y)) k i :
  (add_pr Y j ∘[E] f) k i ≈ f j i.
Proof. exact (add_mult_id_l f j i). Qed.

Lemma add_entry {X Y : AddTuple C} (f : X ~{E}~> Y) j i :
  (add_pr Y j ∘[E] f) ∘[E] add_inj X i ≈ fmap[Add_inclusion] (f j i).
Proof.
  intros k l. transitivity ((add_pr Y j ∘[E] f) k i).
  - exact (add_take_column (add_pr Y j ∘[E] f) i k l).
  - exact (add_take_row f j k i).
Qed.

Lemma add_pr_inj (X : AddTuple C) i j :
  add_pr X j ∘[E] add_inj X i ≈ fmap[Add_inclusion] (add_delta X j i).
Proof. intros k l; exact (add_take_row (add_inj X i) j k l). Qed.

Lemma add_sum_entry {X Y : AddTuple C} (n : nat) :
  ∀ (f : Fin.t n → (X ~{E}~> Y)) k i,
    (@finite_hom_sum E Add_Preadditive X Y n f) k i
      ≈ finite_hom_sum n (fun j => f j k i).
Proof.
  induction n as [|n IH]; intros f k i; cbn [finite_hom_sum].
  - reflexivity.
  - apply padd_respects; [reflexivity|apply IH].
Qed.

Lemma add_resolution (X : AddTuple C) :
  @finite_hom_sum E Add_Preadditive X X (tuple_length X)
    (fun i => add_inj X i ∘[E] add_pr X i) ≈ @id E X.
Proof.
  intros k i. etransitivity; [apply add_sum_entry|].
  transitivity (add_mult (add_delta X) (add_delta X) k i).
  - apply finite_hom_sum_respects. intro j. apply padd_zero_right.
  - apply add_mult_id_l.
Qed.
End MatrixStructure.

Section Groups.
Context {C : Category} (AC : AbEnriched C).
Local Abbreviation P := (@abenriched_preadditive C AC).

Definition Add_AbEnriched : AbEnriched (@Add C P).
Proof using AC C.
  refine (@Build_AbEnriched (@Add C P) (@Add_Preadditive C P)
    (fun X Y f k i => @abneg C AC _ _ (f k i)) _ _).
  - intros X Y f g H k i. apply abneg_respects, H.
  - intros X Y f k i. apply padd_abneg.
Defined.

Definition Add_inclusion_additive :
  @AdditiveFunctor C (@Add C P) AC Add_AbEnriched (@Add_inclusion C P).
Proof. constructor; intros x y f g k i; reflexivity. Qed.
End Groups.
