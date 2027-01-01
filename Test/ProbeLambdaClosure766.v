Require Import Category.Lib.
Require Import Category.Theory.Isomorphism.
Require Import Category.Instance.Lambda.Ty.
Require Import Category.Instance.Lambda.Exp.
Require Import Category.Instance.Lambda.Step.
Require Import Category.Instance.Lambda.Multi.
Require Import Category.Instance.Lambda.Norm.
Require Import Category.Instance.Proset.
Require Import Category.Instance.Proset.Monotone.
Require Import Category.Instance.Proset.Monad.
Require Import Category.Instance.Lambda.Closure.

(** * Seven Sketches, Example 1.121 (#766): the map and its laws *)

(* The two product cases from the warning in Eval.v. Both compute by
   conversion, without lemma rewriting or any bound on the step count. *)
Definition norm_pair :
  norm (Γ:=nil) (Pair (APP (LAM (VAR ZV)) EUnit) (APP (LAM (VAR ZV)) EUnit)) =
    Pair EUnit EUnit := eq_refl.

Definition norm_pair_argument :
  norm (Γ:=nil) (APP (LAM (Snd (VAR ZV)))
                     (Pair EUnit (LAM (dom:=TyUnit) (VAR ZV)))) =
    LAM (VAR ZV) := eq_refl.

Definition norm_higher_order :
  norm (Γ:=nil) (APP (LAM (APP (VAR ZV) EUnit)) (LAM (VAR ZV))) = EUnit := eq_refl.

Definition norm_open {Γ τ} (v : Var Γ τ) :
  norm (APP (LAM (VAR (SV v))) EUnit) = VAR v := eq_refl.

(* A variable is not a value. Even a beta redex on its right stays put. *)
Definition norm_blocked {Γ τ} (v : Var Γ τ) :
  norm (Pair (VAR v) (APP (LAM (VAR ZV)) EUnit)) =
    Pair (VAR v) (APP (LAM (VAR ZV)) EUnit) := eq_refl.

(* The laws provide actual paths, not just their propositional truncations. *)
Definition norm_paths {Γ τ} {e e' : Exp Γ τ} (p : e --->* e') :
  normal_form_of e (norm e) ∧ (e --->* norm e) ∧ (norm e --->* norm e') ∧
  (norm (norm e) = norm e) :=
  (norm_spec e, (norm_sound e, (norm_monotone e e' p, norm_idempotent e))).

(* The map in the #463 record is the same function, so its derived
   isomorphism states Definition 1.120(b) directly for [norm]. *)
Definition norm_readback {Γ τ} (e : Exp Γ τ) :
  cl_fun Norm_ClosureOperator e = norm e := eq_refl.

Definition norm_iso {Γ τ} (e : Exp Γ τ) :
  norm (norm e) ≅[Proset rewritable_PreOrder] norm e :=
  cl_idem Norm_ClosureOperator e.
