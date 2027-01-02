Require Import Category.Lib.
Require Import Category.Structure.Monoidal.Preorder.
Require Import Category.Structure.Quantale.
Require Import Category.Structure.Quantale.Hausdorff.
Require Import Category.Construction.Enriched.
Require Import Category.Instance.Proset.
Require Import Category.Instance.Proset.Order.
Require Import Category.Instance.Quantale.Bool.
Require Import Category.Instance.Quantale.BoolHausdorff.
Require Import Stdlib.Classes.RelationClasses.
Require Import Stdlib.Relations.Relation_Definitions.

(** Boundaries of #794: Seven Sketches Remark 2.97 and Exercise 2.52. *)

Section General.
Context {A : Type} {R : relation A} {P : PreOrder R} (Q : Quantale P).
Context (X : @Enriched (Proset P) (smp_monoidal (@q_monoidal _ _ P Q))).
Local Abbreviation pt := (@eobj _ (smp_monoidal (@q_monoidal _ _ P Q)) X).

(* A meet over U of joins over V, in that order. *)
Example p794_meet_of_joins (U V : pt -> Type) :
  hausdorff_hom Q X U V
    = quantale_meet Q (fun u : { u : pt & U u } =>
        quantale_join Q (fun v : { v : pt & V v } =>
          @ehom _ (smp_monoidal (@q_monoidal _ _ P Q)) X (projT1 u) (projT1 v)))
  := eq_refl.

Example p794_hom (U V : pt -> Type) :
  @ehom _ (smp_monoidal (@q_monoidal _ _ P Q)) (hausdorff_enriched Q X) U V
    = hausdorff_hom Q X U V := eq_refl.

(* From the empty subset the value is the top. *)
Example p794_from_empty (a : A) (V : pt -> Type) :
  R a (hausdorff_hom Q X (fun _ => False) V).
Proof. apply hausdorff_greatest; intros u []. Qed.

(* To the empty subset, from an inhabited one, it is the bottom. *)
Example p794_to_empty (a : A) (u : pt) (U : pt -> Type) :
  U u -> R (hausdorff_hom Q X U (fun _ => False)) a.
Proof.
  intro h; transitivity (hausdorff_to Q X u (fun _ => False)).
  - exact (hausdorff_lower Q X u U _ h).
  - apply hausdorff_to_least; intros v [].
Qed.
End General.

(* The order of the two operations matters.  On two points related only to
   themselves every point reaches some point, but no single point is reached
   from both. *)
Definition p794_discrete :
  @Enriched (Proset bool_PreOrder) (smp_monoidal bool_tensor).
Proof.
  unshelve refine (@Build_Enriched (Proset bool_PreOrder)
    (smp_monoidal bool_tensor) bool Bool.eqb _ _ _ _ _).
  - intros [] h; reflexivity.
  - intros [] [] [] h; cbn in *; congruence.
  - intros; apply (proset_thin bool_PreOrder).
  - intros; apply (proset_thin bool_PreOrder).
  - intros; apply (proset_thin bool_PreOrder).
Defined.

Example p794_order_matters (wlem : forall P : Prop, (~P) + (~~P)) :
  (hausdorff_hom (bool_quantale wlem) p794_discrete
     (fun _ => True) (fun _ => True) = true)
  * (ex (fun v : bool => forall u : bool, Bool.eqb u v = true) -> False).
Proof.
  split.
  - apply (proj2 (hausdorff_bool_reading_weak wlem p794_discrete
                    (fun _ => True) (fun _ => True))).
    intros u _ no; apply no; exists u; split; [ exact Logic.I | ].
    destruct u; reflexivity.
  - intros [[] h]; [ discriminate (h false) | discriminate (h true) ].
Qed.
