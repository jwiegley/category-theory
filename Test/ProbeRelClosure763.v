(** * Boundaries of the free-preorder adjunction (#763) *)
Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Adjunction.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Proset.Monotone.
Require Import Category.Instance.Rel.
Require Import Category.Instance.Lambda.Multi.
Require Import Category.Instance.Poset.RelClosure.
From Stdlib Require Import Classes.Equivalence Relations.Relation_Definitions Lists.List.

Section Levels.
Context (S : Type) (R : S ~{Rel}~> S) (P : PosOn S).

(* An endorelation need not carry preorder laws. Paths have data;
   only their inhabitation is the object in the relation proset. *)
Check (R : RelOn S).
Check (multi R : crelation S).
Check (reachable R : relation S).
Check (Cl R : PosOn S).
Check (U P : RelOn S).
Check (closure_underlying_adjunction S : closure_functor S ⊣ underlying_functor S).

Example closure_on_objects (x y : S) :
  U (closure_functor S R) x y <-> inhabited (multi R x y).
Proof. reflexivity. Qed.

Example underlying_on_objects (x y : S) :
  underlying_functor S P x y <-> U P x y.
Proof. reflexivity. Qed.

(* Check both directions of the actual adjunction, not just the order law. *)
Definition restrict_closure :
  preorder_inclusion (Cl R) P → subrelation R (U P) :=
  to (@adj _ _ _ _ (closure_underlying_adjunction S) R P).

Definition extend_inclusion :
  subrelation R (U P) → preorder_inclusion (Cl R) P :=
  from (@adj _ _ _ _ (closure_underlying_adjunction S) R P).

Context (B : Type) (T : relation B) (order : PreOrder T).

Example extension_preserves_values (f : @MonotoneFun S R B T) (x : S) :
  to (free_preorder_map_iso R T order) f x = f x.
Proof. reflexivity. Qed.

Example restriction_preserves_values (g : @MonotoneFun S (reachable R) B T) (x : S) :
  from (free_preorder_map_iso R T order) g x = g x.
Proof. reflexivity. Qed.

End Levels.

(* Two paths at the same endpoints give different observable data
   before passing to inhabitation. *)
Definition has_step {S : Type} {R : relation S} {x y : S} (p : multi R x y) : bool :=
  match p with multi_refl _ _ => false | multi_step _ _ _ _ _ _ => true end.

Example path_data (S : Type) (R : relation S) (x : S) (h : R x x) :
  (has_step (multi_refl R x), has_step (multi_step R x x x h (multi_refl R x)))
    = (false,true).
Proof. reflexivity. Qed.

Section Diagram.
Import TwoRelations.

(* The enumerated order includes the diagonal and transitive pairs;
   the Hasse edges include neither. *)
Let empty : mask := ((false,false),(false,false)).
Let loop : mask := ((true,false),(false,false)).
Let diagonal : mask := ((true,false),(false,true)).

Example loop_cover : covers (decode empty) (decode loop).
Proof. apply coverb_spec; reflexivity. Qed.

Example diagonal_inclusion : subrelation (decode empty) (decode diagonal).
Proof. apply included_spec; reflexivity. Qed.

Example not_diagonal_cover : ~ covers (decode empty) (decode diagonal).
Proof. rewrite <- coverb_spec; discriminate. Qed.

(* Dropping decidability from completeness would decide every proposition. *)
Example all_masks_iff_excluded_middle :
  (∀ R : relation bool, exists m, In m vertices /\ (∀ x y, R x y <-> decode m x y))
  <-> (∀ A : Prop, A \/ ~ A).
Proof.
  split.
  - intros all A; destruct (all (fun _ _ => A)) as [m [_ E]].
    specialize (E false false); unfold decode in E.
    destruct (bit m false false); intuition discriminate.
  - intros em R; apply decode_complete; intros x y; apply em.
Qed.

End Diagram.

Section Three.
Import ThreeRelations.

Example generators_not_underlying :
  ~ (exists P : PosOn point, ∀ x y, Q x y <-> U P x y).
Proof.
  intros [P E].
  exact (proj2 (E one one) (@PreOrder_Reflexive _ _ (proj2_sig P) one)).
Qed.

Example generated_not_given : U (Cl Q) one three /\ ~ Q one three.
Proof.
  split.
  - exact (proj1 maps_in_converse_counterexample one three I).
  - exact (fun h => h).
Qed.

Example three_order_check :
  (Cl Q ~{PosOn point}~> chain) * ((Cl Q' ~{PosOn point}~> chain) → False).
Proof. exact (Cl_Q_below, Cl_Q'_not_below). Qed.

(* The two directions of Exercise 5.21 have different answers. *)
Check (no_maps_in_counterexample Q (U chain)).
Check maps_in_converse_counterexample.

End Three.
