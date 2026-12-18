Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Theory.Kan.Extension.
Require Import Category.Instance.Discrete.
Require Import Category.Instance.Fun.Discrete.

(** * A missing point obstructs discrete Kan extensions (Mac Lane X.3 Ex 3)

    Alter a proposed extension at a point outside the image. Its
    restriction is unaffected. Either universal property would then give
    an equality between the original value and every possible new value.
    The only decision used is equality with the missing point, not a
    global choice principle or a decision procedure in the value set. *)
Section MissingPoint.
Context {M B A : Type} (k : M → B).
Local Abbreviation K := (@DiscreteCat_Functor M (DiscreteCat B) k).
Context (T : DiscreteCat M ⟶ DiscreteCat A).
Context (b : B) (miss : ∀ m, k m <> b)
        (at_b : ∀ x : B, {x = b} + {x <> b}).

Local Definition replace_at_point (R : DiscreteCat B ⟶ DiscreteCat A) (a : A) :
  DiscreteCat B ⟶ DiscreteCat A :=
  @DiscreteCat_Functor B (DiscreteCat A) (fun x : B => if at_b x then a else R x).

Local Lemma replace_at_point_value (R : DiscreteCat B ⟶ DiscreteCat A) (a : A) :
  replace_at_point R a b = a.
Proof. change ((if at_b b then a else R b) = a); destruct (at_b b); congruence. Qed.

Local Lemma replace_at_point_restrict (R : DiscreteCat B ⟶ DiscreteCat A) (a : A) (m : M) :
  replace_at_point R a (k m) = R (k m).
Proof using miss.
  change ((if at_b (k m) then a else R (k m)) = R (k m));
    destruct (at_b (k m)) as [E|]; [ contradiction (miss m E) | reflexivity ].
Qed.

Lemma discrete_left_kan_missing_point (a0 a1 : A) (distinct : a0 <> a1) :
  LocalLeftKan K T → False.
Proof using miss at_b.
  intro H.
  pose (R := @LocalLan _ _ K _ T H).
  assert (all : ∀ a : A, R b = a).
  { intro a.
    pose (S := replace_at_point R a).
    assert (u : T ⟹ S ◯ K).
    { apply Discrete_Transform; intro m.
      refine (eq_trans (transform[@lan_transform _ _ K _ T H] m) _).
      exact (eq_sym (replace_at_point_restrict R a m)). }
    pose (v := unique_obj (@ump_lan _ _ K _ T H S u)).
    exact (eq_trans (transform[v] b) (replace_at_point_value R a)). }
  exact (distinct (eq_trans (eq_sym (all a0)) (all a1))).
Qed.

Lemma discrete_right_kan_missing_point (a0 a1 : A) (distinct : a0 <> a1) :
  LocalRightKan K T → False.
Proof using miss at_b.
  intro H.
  pose (R := @LocalRan _ _ K _ T H).
  assert (all : ∀ a : A, a = R b).
  { intro a.
    pose (S := replace_at_point R a).
    assert (u : S ◯ K ⟹ T).
    { apply Discrete_Transform; intro m.
      refine (eq_trans (replace_at_point_restrict R a m) _).
      exact (transform[@ran_transform _ _ K _ T H] m). }
    pose (v := unique_obj (@ump_ran _ _ K _ T H S u)).
    exact (eq_trans (eq_sym (replace_at_point_value R a)) (transform[v] b)). }
  exact (distinct (eq_trans (all a0) (eq_sym (all a1)))).
Qed.
End MissingPoint.

(** The textbook negative premise need not supply a missing point. With
    informative excluded middle on propositions, either Kan extension
    would imply surjectivity: at each b, decide whether its fibre is
    inhabited and rule out the negative case by the lemmas above. *)
Theorem discrete_kan_not_surjective {M B A : Type}
  (dec : ∀ P : Prop, {P} + {~ P}) (k : M → B)
  (T : DiscreteCat M ⟶ DiscreteCat A) (a0 a1 : A) (distinct : a0 <> a1)
  (missing : ~ (∀ b : B, exists m : M, k m = b)) :
  let K := @DiscreteCat_Functor M (DiscreteCat B) k in
  (LocalLeftKan K T → False) ∧ (LocalRightKan K T → False).
Proof.
  intro K; split; intro H; apply missing; intro b;
    destruct (dec (ex (fun m : M => k m = b))) as [yes|no]; try exact yes;
    assert (miss : ∀ m, k m <> b) by (intros m e; apply no; now exists m).
  - exact (False_rect _ (discrete_left_kan_missing_point k T b miss
      (fun x => dec (x = b)) a0 a1 distinct H)).
  - exact (False_rect _ (discrete_right_kan_missing_point k T b miss
      (fun x => dec (x = b)) a0 a1 distinct H)).
Qed.
