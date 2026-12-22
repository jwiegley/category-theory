Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Instance.Rel.
Require Import Category.Instance.Proset.Order.
Require Import Category.Instance.Proset.Limit.
Require Import Category.Instance.Quantale.Bool.
Require Import Category.Structure.Quantale.
Require Import Category.Structure.Quantale.Matrix.

(** [Rel] uses Prop-valued relations, not decidable Boolean predicates.
    The chosen Boolean joins of #799 require informative weak excluded
    middle. A true join then gives double-negated existence, not in
    general an existential witness. We prove the precise additional
    condition for reading composition and identity in [Rel]: ordinary
    excluded middle suffices and preservation of composition forces it.
    No classical principle is imported. *)
Section Relations.
  Context (wlem : forall P : Prop, (~P) + (~~P)).
  Local Abbreviation Q := (bool_quantale wlem).

  Definition true_entries {X Y : Type} (M : VMatrix Q X Y) : X ~{Rel}~> Y :=
    fun x y => M x y = true.

  Lemma bool_join_true {I : Type} (d : I → bool) :
    quantale_join Q d = true <-> ~~ (exists i, d i = true).
  Proof.
    unfold quantale_join, bool_quantale. simpl. unfold bool_joins.
    destruct (wlem (exists i, d i = true)) as [n | nn]; simpl.
    - split; [discriminate | intro h; contradiction].
    - split; [intro; exact nn | intro; reflexivity].
  Qed.

  Definition BoolComposition : Type := forall (X Y Z : Type)
    (M : VMatrix Q X Y) (N : VMatrix Q Y Z),
    true_entries (vmatrix_mult Q M N) ≈ true_entries N ∘[Rel] true_entries M.

  Lemma true_entries_comp_necessity (E : BoolComposition) : forall P : Prop, P \/ ~P.
  Proof.
    intro P. pose (M := fun (_ : unit) (_ : P) => true).
    pose (N := fun (_ : P) (_ : unit) => true).
    destruct (vmatrix_mult Q M N tt tt) eqn:e.
    - left. destruct (fst (E unit P unit M N tt tt) e) as [p _]. exact p.
    - right. intro p. assert (h : vmatrix_mult Q M N tt tt = true).
      { apply (snd (E unit P unit M N tt tt)). exists p. split; reflexivity. }
      congruence.
  Qed.

  Context (em : forall P : Prop, P \/ ~P).
  Local Lemma join_exists {I : Type} (d : I → bool) :
    quantale_join Q d = true <-> exists i, d i = true.
  Proof using em.
    rewrite bool_join_true. destruct (em (exists i, d i = true)); tauto.
  Qed.

  Lemma true_entries_comp : BoolComposition.
  Proof using em.
    intros X Y Z M N x z. split.
    - intro h. destruct (proj1 (join_exists (fun y => andb (M x y) (N y z))) h)
        as [y hy]. exists y. apply Bool.andb_true_iff in hy. destruct hy. split; assumption.
    - intros [y [h k]]. apply (proj2 (join_exists (fun y => andb (M x y) (N y z)))).
      exists y. apply Bool.andb_true_iff. exact (conj h k).
  Qed.

  Lemma true_entries_id (X : Type) : true_entries (vmatrix_id Q X) ≈ @id Rel X.
  Proof using em.
    intros x y. split.
    - intro h. destruct (proj1 (join_exists (fun _ : x = y => true)) h) as [e _].
      subst. constructor.
    - intro h. destruct h. apply (proj2 (join_exists (fun _ : x = x => true))).
      exists eq_refl. reflexivity.
  Qed.

  Definition Mat_Bool_is_Rel : Mat Q ⟶ Rel.
  Proof using em.
    unshelve refine (@Build_Functor (Mat Q) Rel (fun X => X) (fun X Y M => true_entries M) _ _ _).
    - intros X Y M N E x y. destruct (E x y) as [h k]. split; assumption.
    - exact true_entries_id.
    - intros X Y Z N M. exact (true_entries_comp X Y Z M N).
  Defined.
End Relations.
