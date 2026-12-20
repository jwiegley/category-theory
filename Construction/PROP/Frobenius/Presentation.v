Require Import Category.Lib.
Require Import Category.Construction.PROP.Signature.
Require Import Category.Construction.PROP.Term.
Require Import Category.Construction.PROP.Presentation.
Local Open Scope nat_scope.

(** * The special commutative Frobenius presentation *)

(* Fong and Spivak, Seven Sketches, Definition 6.52 and Theorem 6.58
   (printed pp. 198–200, PDF pp. 210–212, arXiv:1803.05316v3).  The
   four indexed constructors record exactly the arities of [μ], [η],
   [δ] and [ε].  The nine equations are associativity, one unit law,
   commutativity, their three duals, the two equalities in the Frobenius
   law, and specialness.  The remaining unit/counit laws follow from
   commutativity/cocommutativity.  In particular there is NO extraspecial
   equation [ε ∘ η ≈ id]; an isolated internal cospan point must survive.

   [FrobPROP] is the existing [PresentedPROP] on this syntax and equation
   system.  This file builds the presentation only; a theorem equating it
   with finite cospans requires a separate interpretation and completeness
   proof, not merely the universal property of a presented PROP. *)

Inductive FrobeniusGen : nat -> nat -> Type :=
  | FG_mu : FrobeniusGen 2 1
  | FG_eta : FrobeniusGen 0 1
  | FG_delta : FrobeniusGen 1 2
  | FG_epsilon : FrobeniusGen 1 0.
Definition FrobSig : Signature := FrobeniusGen.
Definition tm_mu : Term FrobSig 2 1 := T_gen FG_mu.
Definition tm_eta : Term FrobSig 0 1 := T_gen FG_eta.
Definition tm_delta : Term FrobSig 1 2 := T_gen FG_delta.
Definition tm_epsilon : Term FrobSig 1 0 := T_gen FG_epsilon.
Definition tm_one : Term FrobSig 1 1 := T_id 1.
Definition tm_swap : Term FrobSig 2 2 := T_braid 1 1.

Inductive FrobEquation : forall {m n}, Term FrobSig m n -> Term FrobSig m n -> Prop :=
| FE_assoc : FrobEquation (T_comp tm_mu (T_tens tm_mu tm_one)) (T_comp tm_mu (T_tens tm_one tm_mu))
| FE_unit : FrobEquation (T_comp tm_mu (T_tens tm_eta tm_one)) tm_one
| FE_comm : FrobEquation (T_comp tm_mu tm_swap) tm_mu
| FE_coassoc : FrobEquation (T_comp (T_tens tm_delta tm_one) tm_delta) (T_comp (T_tens tm_one tm_delta) tm_delta)
| FE_counit : FrobEquation (T_comp (T_tens tm_epsilon tm_one) tm_delta) tm_one
| FE_cocomm : FrobEquation (T_comp tm_swap tm_delta) tm_delta
| FE_frob_left : FrobEquation (T_comp tm_delta tm_mu) (T_comp (T_tens tm_mu tm_one) (T_tens tm_one tm_delta))
| FE_frob_right : FrobEquation (T_comp tm_delta tm_mu) (T_comp (T_tens tm_one tm_mu) (T_tens tm_delta tm_one))
| FE_special : FrobEquation (T_comp tm_mu tm_delta) tm_one.
Definition FrobSMT : SMT := {| smt_sig := FrobSig; smt_eqs := fun m n f g => @FrobEquation m n f g |}.
Definition FrobPROP := PresentedPROP FrobSMT.
