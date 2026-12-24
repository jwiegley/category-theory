Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Structure.Terminal.
Require Import Category.Structure.Initial.
Require Import Category.Construction.Opposite.
Require Import Category.Lib.TList.
Require Import Category.Instance.Ordinal.
Require Import Category.Construction.Free.Quiver.
Require Import Category.Construction.Free.Quiver.Examples.
Require Import Stdlib.Arith.PeanoNat.

(** Seven Sketches, Exercise 6.6. In any nonempty finite chain the first
    vertex reaches every vertex, and thinness gives uniqueness of paths. *)
Definition linear_free_initial (n : nat) : @Initial (FreeOnQuiver (LinQuiver (S n))).
Proof.
  unshelve refine (@Build_Terminal ((FreeOnQuiver (LinQuiver (S n)))^op)%category
    (ord_at 0%nat (le_t_of_le (le_n_S _ _ (Nat.le_0_l n)))) _ _).
  - intro y. apply linear_path_of_le. apply Nat.le_0_l.
  - intros. apply linear_free_thin.
Defined.

Definition single_vertex_initial : @Initial (FreeOnQuiver (LinQuiver 1)) :=
  linear_free_initial 0.
Definition three_vertex_path_initial : @Initial (FreeOnQuiver (LinQuiver 3)) :=
  linear_free_initial 2.

Definition isolated_pair : Quiver :=
  Build_Quiver_Standard_Eq bool (fun _ _ => Empty_set).

Lemma isolated_path_endpoints (x y : FreeOnQuiver isolated_pair) (p : x ~> y) : x = y.
Proof. destruct p as [|i j e p]; [reflexivity | destruct e]. Qed.

Theorem isolated_pair_no_Initial : @Initial (FreeOnQuiver isolated_pair) → False.
Proof.
  apply no_Initial_of_forall. intros x H.
  pose proof (isolated_path_endpoints x (negb x)
    (@is_initial_zero (FreeOnQuiver isolated_pair) x H (negb x))) as E.
  destruct x; discriminate.
Qed.

(** The one-loop graph from Test/Issue138.v. The empty path and the
    generating edge have different lengths, invariant under path ≈. *)
Definition B138_loop : Quiver :=
  Build_Quiver_Standard_Eq Datatypes.unit (fun _ _ => Datatypes.unit).

Theorem loop_no_Initial : @Initial (FreeOnQuiver B138_loop) → False.
Proof.
  apply no_Initial_of_forall. intros [] H.
  pose proof (@is_initial_unique (FreeOnQuiver B138_loop) tt H tt
    tnil (tcons tt (tt : @edges B138_loop tt tt) tnil)) as E.
  pose proof (tlist'_equiv_lengths B138_loop tt tt tt _ _ eq_refl E) as L.
  discriminate L.
Qed.
