Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Theory.Dinatural.
Require Import Category.Construction.Product.
Require Import Category.Construction.Opposite.
Require Import Category.Functor.Opposite.
Require Import Category.Functor.Diagonal.
Require Import Category.Functor.Hom.
Require Import Category.Structure.Terminal.
Require Import Category.Structure.Cartesian.
Require Import Category.Structure.Cartesian.Closed.
Require Import Category.Structure.Wedge.
Require Import Category.Structure.Coend.
Require Import Category.Instance.Fun.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Cartesian.
Require Import Category.Instance.Sets.Cartesian.Closed.
Require Import Category.Theory.Coend.Yoneda.

(** * Canonical wedges (Mac Lane, CWM §IX.4)

    Evaluation has a constant target, so its legs form a cowedge.
    The identity family has a constant source and forms a wedge. *)

(** ** Evaluation

    The co-Yoneda integrand at the identity functor is exactly
    [(X,Y) ↦ Hom(X,A) × Y]. Its legs are the cartesian closed evaluation
    maps [(h,x) ↦ h x]. We need only their cowedge law, not a coend
    indexed by all of [Sets]. *)
Definition eval_integrand (A : Sets) : Sets^op ∏ Sets ⟶ Sets := YoI Id A.

(* [Cowedge] is a definition, not a class. Register its unfolding. *)
#[export] Instance eval_cowedge (A : Sets) :
  @Wedge (Sets^op) (Sets^op) ((eval_integrand A)^op) :=
  covariant_cowedge (F:=eval_integrand A) A
    (fun X => @eval Sets Sets_Cartesian Sets_Closed X A) (coy_cowedge Id A).

Definition eval_leg (A X : Sets) : eval_integrand A (X, X) ~{Sets}~> A :=
  @wedge_map _ _ _ (eval_cowedge A) X.

(** Postcomposition changes the parameter, leaving the argument alone. *)
Definition eval_post {A B : Sets} (k : A ~> B) :
  eval_integrand A ⟹ eval_integrand B.
Proof.
  refine (@Build_Transform' _ _ (eval_integrand A) (eval_integrand B) (fun p =>
    @first Sets Sets_Cartesian _ _ (snd p)
      (@fmap _ _ (Hom Sets) (fst p, A) (fst p, B) (id, k))) _).
  intros p q f [h x]; split; reflexivity.
Defined.

#[export] Instance eval_post_respects {A B : Sets} :
  Proper (equiv ==> equiv) (@eval_post A B).
Proof.
  intros k l e p [h x]; split; [intro y; apply e|reflexivity].
Qed.

Lemma eval_natural {A B : Sets} (k : A ~> B) (X : Sets) :
  k ∘ eval_leg A X ≈ eval_leg B X ∘ transform[eval_post k] (X, X).
Proof. intros [h x]; reflexivity. Qed.

#[export] Instance eval_dinatural (A : Sets) :
  @Dinatural Sets Sets (eval_integrand A) (Δ(A)).
Proof.
  refine (@Build_Dinatural Sets Sets (eval_integrand A) (Δ(A)) (eval_leg A) _).
  intros X Y f.
  exact (@ump_wedges _ _ _ (eval_cowedge A) Y X (op f)).
Defined.

(** ** The identity family

    Each identity is a point of [Hom C (x,x)]. Transport along [f : x ~> y]
    gives [f ∘ id] on one side and [id ∘ f] on the other. *)
Section Identities.
Context (C : Category).

#[export] Instance identity_wedge : Wedge (Hom C).
Proof.
  unshelve refine (@Build_Wedge C Sets (Hom C) (@terminal_obj Sets Sets_Terminal)
    (fun x => {| morphism := fun _ => @id C x |}) _).
  - intros u v e; reflexivity.
  - intros x y f u; simpl; unfold op; now rewrite !id_left, !id_right.
Defined.

#[export] Instance identity_dinatural :
  @Dinatural C Sets (Δ(@terminal_obj Sets Sets_Terminal)) (Hom C).
Proof.
  refine (@Build_Dinatural C Sets (Δ(@terminal_obj Sets Sets_Terminal)) (Hom C)
    (@wedge_map _ _ _ identity_wedge) _).
  intros x y f; symmetry; exact (@ump_wedges _ _ _ identity_wedge x y f).
Defined.
End Identities.
