(** Seven Sketches 2.35, 2.36 and 2.94: exercise the projections of both
    quantale packages, not a parallel choice of operations. *)
Require Import Category.Lib.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Powerset.
Require Import Category.Instance.Powerset.
Require Import Category.Instance.Powerset.BooleanAlgebra.
Require Import Category.Instance.Powerset.Closed.
Require Import Category.Instance.Powerset.Heyting.
Require Import Category.Instance.Proset.Limit.
Require Import Category.Structure.Frame.
Require Import Category.Structure.Monoidal.Preorder.Weak.
Require Import Category.Structure.Monoidal.Preorder.
Require Import Category.Structure.Monoidal.Preorder.Closed.
Require Import Category.Structure.Quantale.
Require Import Category.Structure.Quantale.Cartesian.
Require Import Category.Instance.Powerset.Quantale.
Require Import Stdlib.Arith.PeanoNat.

Section Subsets.
Universe o.
Context {X : SetoidObject@{o o}}.
Local Abbreviation Subset := (carrier (Powerset_Prop_obj X)).
Local Abbreviation W := (@Powerset_WeakMeetQuantale X).
Local Abbreviation D := (wm_monoidal W).

Example p780_weak_structure : D = @Powerset_WeakMonoidalPreorder X := eq_refl.

Example p780_whole_not_empty (x : carrier X) :
  weak_unit D x /\ ~ (projT1 (wm_joins W _ (@empty_family Subset))) x.
Proof.
  split; [exact (proj2 (subset_top_at x) Logic.I)|exact (proj1 (subset_bot_at x))].
Qed.

Example p780_intersection (A B : Subset) (x : carrier X) :
  weak_tensor D A B x <-> A x /\ B x := subset_meet_at A B x.

Example p780_residuation (A B C : Subset) :
  subset_le (subset_meet A B) C <-> subset_le A (subset_impl B C) := wm_resid W A B C.

Example p780_material (A B : Subset) (dec : ∀ x, A x \/ ~ A x) :
  wm_hom W A B ≈ subset_join (subset_complement A) B :=
  snd (powerset_residual_complement_iff A) dec B.

(** Choosing the empty set as unit would already break the unit law
    at the whole set on every inhabited carrier. *)
Example p780_empty_not_unit (x : carrier X) :
  weak_tensor D subset_bot (weak_unit D) ≈ weak_unit D → False.
Proof.
  intro e. destruct (p780_whole_not_empty x) as [top not_bot].
  exact (not_bot (subset_meet_l _ _ x (proj2 (e x) top))).
Qed.

(** The setoid unit law is unconditional; only the strict upgrade uses [ext]. *)
Example p780_unit_equiv (A : Subset) : weak_tensor D (weak_unit D) A ≈ A :=
  fst (powerset_tensor_unit A).

Context (ext : ∀ A B : Subset, A ≈ B → A = B).
Local Abbreviation Q := (Powerset_Quantale ext).
Local Abbreviation M := (@q_monoidal _ _ _ Q).

Example p780_strict_structure : M = Powerset_MonoidalPreorder ext := eq_refl.
Example p780_strict_unit (A : Subset) : weak_tensor D (weak_unit D) A = A :=
  @smp_unit_left _ _ _ M A.
Example p780_strict_meet : QuantaleMeet Q := Powerset_Quantale_meet ext.
Example p780_strict_residual (A B : Subset) (x : carrier X) :
  @cmp_hom _ _ _ M (@q_closed _ _ _ Q) A B x <-> (A x → B x) :=
  powerset_residual_at A B x.

(** Both packages choose #685's union, even above the carrier universe. *)
Universe i.
Constraint o < i.
Context (I : Type@{i}) (f : I → Subset).
Example p780_union (x : carrier X) : projT1 (wm_joins W I f) x <-> ex (fun j => f j x).
Proof. reflexivity. Qed.
Example p780_frame_union : projT1 (wm_joins W I f) = lattice_sup powerset_joins f := eq_refl.
Example p780_strict_union : quantale_join Q f = lattice_sup powerset_joins f := eq_refl.
Example p780_distributivity (A : Subset) :
  @smp_tensor _ _ _ M A (quantale_join Q f) ≈
  quantale_join Q (fun j => @smp_tensor _ _ _ M A (f j)) := powerset_tensor_join A f.
End Subsets.

Section Predicates.
Local Open Scope nat_scope.
Local Abbreviation p := (fun n : nat => n + 2 = 5).
Local Abbreviation q := (fun n : nat => n = 3).
Local Abbreviation tensorN := (weak_tensor NatPredicates_WeakMonoidalPreorder).

Example p780_same_predicate :
  mutual_order subset_le (nat_predicate_subset p) (nat_predicate_subset q).
Proof.
  apply (proj2 (nat_predicate_mutual_iff p q)). intro n.
  exact (Nat.add_cancel_r n 3 2).
Qed.

Example p780_change_representatives :
  tensorN (nat_predicate_subset p) (nat_predicate_subset p) ≈
  tensorN (nat_predicate_subset q) (nat_predicate_subset q).
Proof.
  pose proof (proj1 (nat_predicate_mutual_iff p q) p780_same_predicate) as e.
  exact (nat_predicate_tensor_respects p p q q e e).
Qed.

Example p780_implication_direction :
  wm_hom Powerset_WeakMeetQuantale (nat_predicate_subset p) subset_bot 0 /\
  ~ wm_hom Powerset_WeakMeetQuantale (nat_predicate_subset p) subset_bot 3.
Proof.
  split.
  - apply (proj2 (powerset_residual_at _ _ _)). discriminate.
  - intro h. exact (proj1 (subset_bot_at _) (proj1 (powerset_residual_at _ _ _) h eq_refl)).
Qed.
End Predicates.
