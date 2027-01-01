Require Import Category.Lib.
Require Import Category.Lib.TList.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Structure.Thin.
Require Import Category.Construction.Quotient.
Require Import Category.Construction.Free.Quiver.
Require Import Category.Construction.Free.Quiver.Presented.
Require Import Category.Instance.StrictCat.
Require Import Category.Instance.Square.
Require Import Stdlib.Lists.List.
Require Import Stdlib.Vectors.Fin.

(** * The free square and the commutative square

    Fong and Spivak, Seven Sketches in Compositionality (2019), §3.2.2,
    Exercises 3.16–17 (p. 84), and §3.3.2, Examples 3.38 and 3.41 and
    Exercise 3.39 (pp. 91–92).  The book's primed and unprimed vertices
    are both [SquareNode]; its bottom edge i is the library's k.
    [Instance/Square.v] already defines [FreeSquare] on [SquareQuiver]
    and presents [Square] by identifying the two diagonals.  Here we
    certify the summands of its counts by executable normal forms.

    Exercise 3.16(3) asks for different paths that are not parallel.
    The witnesses f and g have different target indices.  Their endpoint
    pairs can be compared, but there is no common hom-setoid in which
    one could even ask whether the two arrows are equivalent. *)

(** ** Exercise 3.16 and the two counts

    A normal form is an index into the enumeration of ONE hom-setoid.
    Covering every arrow up to [≈] and separating the indices suffice:
    the normal form is then unique and decides [≈]. *)
Section Enumeration.
Context {C : Category} {x y : C} {n : nat}.
Context (index : (x ~> y) → Fin.t n) (entry : Fin.t n → (x ~> y)).

Definition EnumeratesHom :=
  ((∀ p, entry (index p) ≈ p) *
   (∀ i j, entry i ≈ entry j → i = j))%type.

Lemma enumerates_hom_index (E : EnumeratesHom) (i : Fin.t n) :
  index (entry i) = i.
Proof. apply (snd E); exact (fst E (entry i)). Qed.

Lemma enumerates_hom_iff (E : EnumeratesHom) (p q : x ~> y) :
  ((p ≈ q → index p = index q) * (index p = index q → p ≈ q))%type.
Proof.
  destruct E as [cover separate]; split; intro H.
  - apply separate; now rewrite !cover.
  - rewrite <- (cover p), <- (cover q), H; reflexivity.
Qed.

Definition enumerates_hom_dec (E : EnumeratesHom) (p q : x ~> y) :
  ((p ≈ q) + (p ≈ q → False))%type.
Proof.
  destruct (Fin.eq_dec (index p) (index q)) as [H|H].
  - left; exact (snd (enumerates_hom_iff E p q) H).
  - right; intro e; exact (H (fst (enumerates_hom_iff E p q) e)).
Defined.
End Enumeration.

(** The free square: four identities, four sides and two diagonals.
    Only A → D needs to inspect the path.  Read its intermediate node
    directly, so evaluation never has to unfold [wsq_classify]. *)
Definition free_square_nf {x y : SquareNode} (p : x ~{FreeSquare}~> y) :
  Fin.t (wsq_free_homcount x y).
Proof.
  destruct x, y; simpl; try exact (Fin.F1 : Fin.t 1);
    try exact (False_rect _ (wsq_classify _ _ p)).
  exact (match p with
         | @tcons _ _ _ _ Sq_C _ _ => Fin.FS Fin.F1
         | _ => Fin.F1
         end).
Defined.

Definition free_square_entry (x y : SquareNode) :
  Fin.t (wsq_free_homcount x y) → (x ~{FreeSquare}~> y).
Proof.
  destruct x, y; simpl; intro i;
    try solve [ exact (Fin.case0 _ i) | exact tnil
              | exact wsq_f | exact wsq_g | exact wsq_h | exact wsq_k ].
  destruct i using Fin.caseS'.
  - exact square_diag_fh.
  - exact square_diag_gk.
Defined.

Local Ltac square_indices :=
  repeat match goal with
  | k : Fin.t 0 |- _ => destruct k using Fin.case0
  | k : Fin.t (S _) |- _ => destruct k using Fin.caseS'
  end.

Lemma free_square_enumeration (x y : SquareNode) :
  EnumeratesHom (@free_square_nf x y) (free_square_entry x y).
Proof.
  split.
  - intro p; pose proof (wsq_classify y x p) as H.
    destruct x, y; simpl in H; try contradiction; try (rewrite H; reflexivity).
    destruct H as [H|H]; rewrite H; reflexivity.
  - intros i j; destruct x, y; simpl in i, j;
      square_indices; intro H; try reflexivity.
    + exfalso; apply free_square_diagonals_distinct; symmetry; exact H.
    + exfalso; apply free_square_diagonals_distinct; exact H.
Qed.

Definition free_square_equiv_dec {x y : SquareNode} (p q : x ~{FreeSquare}~> y) :
  ((p ≈ q) + (p ≈ q → False))%type :=
  enumerates_hom_dec _ _ (free_square_enumeration x y) p q.

(** Downstairs both routes have the single index at A → D. *)
Definition comm_square_nf {x y : SquareNode} (p : x ~{Square}~> y) :
  Fin.t (wsq_homcount x y).
Proof.
  destruct x, y; simpl;
    solve [ exact Fin.F1 | exact (False_rect _ (wsq_classify _ _ p)) ].
Defined.

Definition comm_square_entry (x y : SquareNode) :
  Fin.t (wsq_homcount x y) → (x ~{Square}~> y).
Proof.
  destruct x, y; simpl; intro i;
    solve [ exact (Fin.case0 _ i) | exact tnil
          | exact square_f | exact square_g | exact square_h | exact square_k
          | exact square_diagonal ].
Defined.

Lemma comm_square_enumeration (x y : SquareNode) :
  EnumeratesHom (@comm_square_nf x y) (comm_square_entry x y).
Proof.
  split.
  - intro p; exact (Square_Thin _ _ _ _).
  - intros i j; destruct x, y; simpl in i, j;
      square_indices; intro H; reflexivity.
Qed.

Definition comm_square_equiv_dec {x y : SquareNode} (p q : x ~{Square}~> y) :
  ((p ≈ q) + (p ≈ q → False))%type :=
  enumerates_hom_dec _ _ (comm_square_enumeration x y) p q.

(** [wsq_all_pairs_complete] covers all endpoints.  Each contributes
    exactly once to the two sums in [Instance/Square.v]. *)
Lemma wsq_all_pairs_nodup : NoDup wsq_all_pairs.
Proof. repeat constructor; simpl; intuition congruence. Qed.

Definition SquareHomTotal (size : SquareNode → SquareNode → nat) (total : nat) :=
  (NoDup wsq_all_pairs * (∀ x y, In (x, y) wsq_all_pairs) *
   (fold_right (fun q n => size (fst q) (snd q) + n)%nat 0%nat wsq_all_pairs
      = total))%type.

Theorem free_square_ten_morphisms :
  ((∀ x y, EnumeratesHom (@free_square_nf x y) (free_square_entry x y)) *
   SquareHomTotal wsq_free_homcount 10)%type.
Proof.
  exact (free_square_enumeration,
         (wsq_all_pairs_nodup, wsq_all_pairs_complete, free_square_arrow_total_10)).
Qed.

Theorem comm_square_nine_morphisms :
  ((∀ x y, EnumeratesHom (@comm_square_nf x y) (comm_square_entry x y)) *
   SquareHomTotal wsq_homcount 9)%type.
Proof.
  exact (comm_square_enumeration,
         (wsq_all_pairs_nodup, wsq_all_pairs_complete, square_arrow_total_9)).
Qed.

Lemma free_square_parallel_distinct :
  wsq_h ∘ wsq_f ≈ wsq_k ∘ wsq_g → False.
Proof. exact free_square_diagonals_distinct. Qed.

Definition free_square_endpoints {x y : SquareNode} (_ : x ~{FreeSquare}~> y) :=
  (x, y).

Lemma free_square_nonparallel :
  free_square_endpoints wsq_f = free_square_endpoints wsq_g → False.
Proof. discriminate. Qed.

(** ** Examples 3.38 and 3.41, Exercise 3.39

    Restrict the identity of the presented square to the generators,
    then extend freely.  The result fixes every object by reduction. *)
Definition free_to_comm_square : FreeSquare ⟶ Square :=
  InducedFunctor SquareQuiver
    (@presented_restrict SquareQuiver (fe_rel SquareEqns) Square (Id[Square])).

Lemma free_to_comm_square_obj (x : SquareNode) :
  fobj[free_to_comm_square] x = x.
Proof. reflexivity. Qed.

(** This extension acts on every path as the quotient projection. *)
Lemma free_to_comm_square_projection {x y : SquareNode} (p : x ~{FreeSquare}~> y) :
  fmap[free_to_comm_square] p ≈
    fmap[PresentedQuiverProj SquareQuiver (fe_rel SquareEqns)] p.
Proof.
  exact (@presented_restrict_induced SquareQuiver (fe_rel SquareEqns)
           Square (Id[Square]) x y p).
Qed.

Theorem free_to_comm_square_unique (F : FreeSquare ⟶ Square)
  (fixes : ∀ x : SquareNode, fobj[F] x = x) :
  @equiv _ (@Functor_StrictEq_Setoid FreeSquare Square) F free_to_comm_square.
Proof.
  apply (strict_of_hom_cast F free_to_comm_square fixes).
  intros x y p; exact (Square_Thin _ _ _ _).
Qed.

(** Both paths across the square go to the same listed arrow. *)
Theorem free_to_comm_square_table :
  ((fmap[free_to_comm_square] (@id FreeSquare Sq_A) ≈ @id Square Sq_A) *
   (fmap[free_to_comm_square] (@id FreeSquare Sq_B) ≈ @id Square Sq_B) *
   (fmap[free_to_comm_square] (@id FreeSquare Sq_C) ≈ @id Square Sq_C) *
   (fmap[free_to_comm_square] (@id FreeSquare Sq_D) ≈ @id Square Sq_D) *
   (fmap[free_to_comm_square] wsq_f ≈ square_f) *
   (fmap[free_to_comm_square] wsq_g ≈ square_g) *
   (fmap[free_to_comm_square] wsq_h ≈ square_h) *
   (fmap[free_to_comm_square] wsq_k ≈ square_k) *
   (fmap[free_to_comm_square] (wsq_h ∘ wsq_f) ≈ square_diagonal) *
   (fmap[free_to_comm_square] (wsq_k ∘ wsq_g) ≈ square_diagonal))%type.
Proof. repeat split; exact (Square_Thin _ _ _ _). Qed.

(** Fixing objects alone forces the images of all four generators:
    each of their free hom-sets has only one entry.  Transport the
    commutativity inherited by any functor back to those endpoints. *)
Theorem no_object_preserving_comm_to_free (F : Square ⟶ FreeSquare) :
  (∀ x : SquareNode, fobj[F] x = x) → False.
Proof.
  intro fixes.
  pose (side := fun (x y : SquareNode) (e : x ~{Square}~> y) =>
    hom_cast (fixes x) (fixes y) (fmap[F] e)).
  assert (H : side Sq_B Sq_D square_h ∘ side Sq_A Sq_B square_f ≈
              side Sq_C Sq_D square_k ∘ side Sq_A Sq_C square_g).
  { unfold side; rewrite !hom_cast_comp.
    apply hom_cast_respects; exact (functor_square_commutes F). }
  apply free_square_parallel_distinct.
  transitivity (side Sq_B Sq_D square_h ∘ side Sq_A Sq_B square_f).
  - apply compose_respects.
    + exact (fst (free_square_enumeration _ _) (side _ _ square_h)).
    + exact (fst (free_square_enumeration _ _) (side _ _ square_f)).
  - transitivity (side Sq_C Sq_D square_k ∘ side Sq_A Sq_C square_g).
    + exact H.
    + symmetry; apply compose_respects.
      * exact (fst (free_square_enumeration _ _) (side _ _ square_k)).
      * exact (fst (free_square_enumeration _ _) (side _ _ square_g)).
Qed.

(** ** Exercise 3.17: name the diagonal

    Adjoin a generator j : A → D and impose h ∘ f ≈ j and k ∘ g ≈ j.
    These imply the old relation, so one can include the old square.
    Substituting h ∘ f for j gives the inverse.  These are the ideas of
    the derivable-equation and definitional-extension moves in
    [Construction/PROP/Tietze.v], not an application of its theorems:
    [AddEqn_derivable_conservative] concerns [TermEqW] on PROP terms,
    not the congruence on paths of a quiver. *)
Inductive DiagonalEdge : SquareNode → SquareNode → Set :=
| DS_side {x y} (e : SquareEdge x y) : DiagonalEdge x y
| DS_j : DiagonalEdge Sq_A Sq_D.

Definition DiagonalQuiver : Quiver :=
  Build_Quiver_Standard_Eq SquareNode DiagonalEdge.

(** One new edge at the endpoints of the original equation. *)
Definition diagonal_edge_count (x y : SquareNode) :=
  (Square_ecount x y + SquareEqn_count x y)%nat.

Definition diagonal_edge (x y : SquareNode) :
  Fin.t (diagonal_edge_count x y) → DiagonalEdge x y.
Proof.
  destruct x, y; intro i;
    solve [ exact DS_j | apply DS_side; apply Square_edge; exact i ].
Defined.

Definition diagonal_edge_index (x y : SquareNode) (e : DiagonalEdge x y) :
  Fin.t (diagonal_edge_count x y).
Proof. destruct e as [x y e|]; [destruct e|]; exact Fin.F1. Defined.

Definition DiagonalFinite : FiniteQuiver DiagonalQuiver.
Proof.
  refine (@Build_FiniteQuiver DiagonalQuiver 4 Square_node Square_index
            Square_node_rt diagonal_edge_count diagonal_edge diagonal_edge_index _).
  intros x y e; destruct e as [x y e|]; [destruct e|]; reflexivity.
Defined.

Definition diagonal_eqn_count (x y : SquareNode) : nat :=
  match x, y with Sq_A, Sq_D => 2 | _, _ => 0 end.

Definition diagonal_lhs (x y : SquareNode) :
  Fin.t (diagonal_eqn_count x y) → (x ~{FreeOnQuiver DiagonalQuiver}~> y).
Proof.
  destruct x, y; intro i; try exact (Fin.case0 _ i).
  destruct i using Fin.caseS'.
  - exact (tcons _ (DS_side Sq_f) (tlist_singleton (DS_side Sq_h))).
  - exact (tcons _ (DS_side Sq_g) (tlist_singleton (DS_side Sq_k))).
Defined.

Definition diagonal_rhs (x y : SquareNode) :
  Fin.t (diagonal_eqn_count x y) → (x ~{FreeOnQuiver DiagonalQuiver}~> y).
Proof.
  destruct x, y; intro i;
    solve [ exact (Fin.case0 _ i) | exact (tlist_singleton DS_j) ].
Defined.

Definition DiagonalEqns : FiniteEquations DiagonalQuiver :=
  @Build_FiniteEquations DiagonalQuiver diagonal_eqn_count diagonal_lhs diagonal_rhs.

Definition DiagonalPresentation : FinitePresentation := {|
  fp_quiver := DiagonalQuiver;
  fp_finite := DiagonalFinite;
  fp_eqns := DiagonalEqns
|}.

Definition SquareWithDiagonal : Category := FinitelyPresented DiagonalPresentation.

Definition diagonal_gen {x y : SquareNode} (e : DiagonalEdge x y) :
  x ~{SquareWithDiagonal}~> y := @pgen DiagonalQuiver (fe_rel DiagonalEqns) x y e.

Definition diagonal_side {x y : SquareNode} (e : SquareEdge x y) :=
  diagonal_gen (DS_side e).

Definition diagonal_j := diagonal_gen DS_j.

Lemma diagonal_via_B : diagonal_side Sq_h ∘ diagonal_side Sq_f ≈ diagonal_j.
Proof. apply cc_gen; exists Fin.F1; split; reflexivity. Qed.

Lemma diagonal_via_C : diagonal_side Sq_k ∘ diagonal_side Sq_g ≈ diagonal_j.
Proof. apply cc_gen; exists (Fin.FS Fin.F1); split; reflexivity. Qed.

Lemma diagonal_commutes :
  diagonal_side Sq_h ∘ diagonal_side Sq_f ≈ diagonal_side Sq_k ∘ diagonal_side Sq_g.
Proof. rewrite diagonal_via_B, diagonal_via_C; reflexivity. Qed.

(** Use the presentation universal property in both directions with
    literal identity node maps, so the round trips need no transports. *)
Definition diagonal_inclusion :
  QuiverHomomorphism SquareQuiver (QuiverOfCat SquareWithDiagonal).
Proof.
  unshelve eapply Build_QuiverHomomorphism.
  - exact (fun x => x).
  - exact (@diagonal_side).
  - intros x y u v H; simpl in H; subst; reflexivity.
Defined.

Definition include_square : Square ⟶ SquareWithDiagonal.
Proof.
  refine (@PresentedFunctor SquareQuiver (fe_rel SquareEqns)
            SquareWithDiagonal diagonal_inclusion _).
  intros x y p q [i [Hp Hq]]; destruct x, y; try exact (Fin.case0 _ i).
  rewrite Hp, Hq; exact diagonal_commutes.
Defined.

Definition diagonal_subst {x y : SquareNode} (e : DiagonalEdge x y) :
  x ~{Square}~> y :=
  match e in DiagonalEdge a b return (a ~{Square}~> b) with
  | DS_side u => @pgen SquareQuiver (fe_rel SquareEqns) _ _ u
  | DS_j => square_diagonal
  end.

Definition diagonal_substitution :
  QuiverHomomorphism DiagonalQuiver (QuiverOfCat Square).
Proof.
  unshelve eapply Build_QuiverHomomorphism.
  - exact (fun x => x).
  - exact (@diagonal_subst).
  - intros x y u v H; exact (Square_Thin _ _ _ _).
Defined.

Definition erase_diagonal : SquareWithDiagonal ⟶ Square.
Proof.
  refine (@PresentedFunctor DiagonalQuiver (fe_rel DiagonalEqns)
            Square diagonal_substitution _).
  intros x y p q H; exact (Square_Thin _ _ _ _).
Defined.

Lemma diagonal_subst_round {x y : SquareNode} (e : DiagonalEdge x y) :
  fmap[include_square] (diagonal_subst e) ≈ diagonal_gen e.
Proof.
  destruct e as [x y e|].
  - reflexivity.
  - exact diagonal_via_B.
Qed.

Lemma diagonal_round {x y : SquareNode} (p : x ~{SquareWithDiagonal}~> y) :
  fmap[include_square] (fmap[erase_diagonal] p) ≈ p.
Proof.
  induction p as [|a b e p IH].
  - reflexivity.
  - transitivity (@compose SquareWithDiagonal _ _ _ p (diagonal_gen e)).
    + change (fmap[include_square] (fmap[erase_diagonal] p ∘ diagonal_subst e)
                ≈ @compose SquareWithDiagonal _ _ _ p (diagonal_gen e)).
      rewrite fmap_comp, IH, diagonal_subst_round; reflexivity.
    + apply cc_equiv; unfold diagonal_gen, pgen, tlist_singleton; simpl.
      now rewrite <- tlist_app_cons.
Qed.

Definition square_with_diagonal_presents_comm_square :
  SquareWithDiagonal ≅[StrictCat] Square.
Proof.
  refine (@Build_Isomorphism StrictCat SquareWithDiagonal Square
            erase_diagonal include_square _ _).
  - apply (strict_of_hom_cast (erase_diagonal ◯ include_square) (Id[Square])
             (fun _ => eq_refl)).
    intros x y p; exact (Square_Thin _ _ _ _).
  - apply (strict_of_hom_cast (include_square ◯ erase_diagonal)
             (Id[SquareWithDiagonal]) (fun _ => eq_refl)).
    intros x y p; exact (diagonal_round p).
Defined.

(** List the arrows in the presentation itself: four identities,
    the four original sides and j.  Both composites are accounted for
    by [diagonal_via_B] and [diagonal_via_C]. *)
Lemma SquareWithDiagonal_Thin : Thin SquareWithDiagonal.
Proof.
  intros x y p q; rewrite <- (diagonal_round p), <- (diagonal_round q).
  apply (@fmap_respects _ _ include_square x y); exact (Square_Thin _ _ _ _).
Qed.

Definition diagonal_nf {x y : SquareNode} (p : x ~{SquareWithDiagonal}~> y) :=
  comm_square_nf (fmap[erase_diagonal] p).

Definition diagonal_entry (x y : SquareNode) :
  Fin.t (wsq_homcount x y) → (x ~{SquareWithDiagonal}~> y).
Proof.
  destruct x, y; simpl; intro i;
    solve [ exact (Fin.case0 _ i) | exact tnil | exact diagonal_j
          | exact (diagonal_side Sq_f) | exact (diagonal_side Sq_g)
          | exact (diagonal_side Sq_h) | exact (diagonal_side Sq_k) ].
Defined.

Theorem square_with_diagonal_nine_morphisms :
  ((∀ x y, EnumeratesHom (@diagonal_nf x y) (diagonal_entry x y)) *
   SquareHomTotal wsq_homcount 9)%type.
Proof.
  split; [ | exact (snd comm_square_nine_morphisms) ].
  intros x y; split.
  - intro p; exact (SquareWithDiagonal_Thin _ _ _ _).
  - intros i j _; apply (snd (comm_square_enumeration x y));
      exact (Square_Thin _ _ _ _).
Qed.
