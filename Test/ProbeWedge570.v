Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Theory.Dinatural.
Require Import Category.Construction.Opposite.
Require Import Category.Functor.Opposite.
Require Import Category.Functor.Diagonal.
Require Import Category.Functor.Hom.
Require Import Category.Structure.Terminal.
Require Import Category.Structure.Wedge.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Fun.
Require Import Category.Structure.Wedge.Examples.

Section Evaluation.
Context {A B X Y : Sets}.

Example evaluation_cowedge : Cowedge (eval_integrand A).
Proof. unfold Cowedge; typeclasses eauto. Qed.

Example evaluation_diagonal : @Dinatural Sets Sets (eval_integrand A) (Δ(A)).
Proof. typeclasses eauto. Qed.

Example mixed_action {U V : Sets} (f : U ~> X) (g : Y ~> V) (h : X ~> A) (y : Y) :
  @fmap _ _ (eval_integrand A) (X, Y) (U, V) (op f, g) (h, y) ≈ (h ∘ f, g y).
Proof. split; reflexivity. Qed.

Example evaluation_component (h : X ~> A) (x : X) :
  ditransform[eval_dinatural A] (x:=X) (h, x) ≈ h x.
Proof. reflexivity. Qed.

Example evaluation_parameter (k : A ~> B) (h : X ~> A) (x : X) :
  k (eval_leg A X (h, x)) ≈ eval_leg B X (k ∘ h, x).
Proof. exact (eval_natural k X (h, x)). Qed.
End Evaluation.

Section Identities.
Context (C : Category).

Example identities_wedge : Wedge (Hom C).
Proof. typeclasses eauto. Qed.

Example identities_diagonal :
  @Dinatural C Sets (Δ(@terminal_obj Sets Sets_Terminal)) (Hom C).
Proof. typeclasses eauto. Qed.

Example identity_component (x : C) :
  ditransform[identity_dinatural C] (x:=x) ttt ≈ @id C x.
Proof. reflexivity. Qed.
End Identities.

(** The same nonidentity arrow changes the input of evaluation
    contravariantly and transports the identity covariantly. *)
Example evaluate_at_true :
  eval_leg bool_setoid_object unit_setoid_object
    (@id Sets bool_setoid_object ∘ pick_true, ttt) ≈ true.
Proof. reflexivity. Qed.

Example transport_identity :
  @fmap _ _ (Hom Sets) (unit_setoid_object, unit_setoid_object)
    (unit_setoid_object, bool_setoid_object) (id, pick_true)
    (@wedge_map _ _ _ (identity_wedge Sets) unit_setoid_object ttt) ≈ pick_true.
Proof. reflexivity. Qed.
