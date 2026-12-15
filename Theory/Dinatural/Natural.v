Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Theory.Dinatural.
Require Import Category.Construction.Opposite.
Require Import Category.Construction.Product.
Require Import Category.Functor.Bifunctor.

(** * Natural transformations are dinatural

    Restricting to the diagonal keeps just one component at each object.
    For [f : x ~> y], the two naturality squares into [(x,y)] reduce
    both paths in the hexagon to [τ(x,y) ∘ F(op f,f)]. This works in any
    target category, not just for set-valued profunctors (compare UniMath,
    [CategoryTheory/Profunctors/Core.v], [nat_trans_to_dinatural_transformation]). *)
Section Diagonal.
(* Keep the two hom levels distinct as parameters, as in [Dinatural]. *)
Universes o h d k.
Context {C : Category@{o h h}} {D : Category@{d k k}} {F G : C^op ∏ C ⟶ D}.

Definition Transform_Dinatural (τ : F ⟹ G) : @Dinatural C D F G.
Proof.
  refine (Build_Dinatural (fun x => τ (x, x)) _).
  intros x y f.
  transitivity (τ (x, y) ∘ bimap[F] (op f) f).
  - etransitivity.
    + apply compose_respects; [exact (naturality τ (y, y) (x, y) (op f, id))|reflexivity].
    + etransitivity; [apply comp_assoc_sym|].
      apply compose_respects; [reflexivity|exact (bimap_id_right_left (F:=F) (op f) f)].
  - symmetry. etransitivity.
    + apply compose_respects; [exact (naturality τ (x, x) (x, y) (id, f))|reflexivity].
    + etransitivity; [apply comp_assoc_sym|].
      apply compose_respects; [reflexivity|exact (bimap_id_left_right (F:=F) f (op f))].
Defined.

#[export] Instance Transform_Dinatural_respects :
  Proper (equiv ==> equiv) Transform_Dinatural.
Proof. intros σ τ e x; exact (e (x, x)). Qed.

End Diagonal.

(** The identity and vertical composite below use the common hom level
    of [nat_id] and [nat_compose]. Since [nat_id] acts by [fmap id],
    its diagonal is the identity up to [fmap_id]. *)
Section Components.
Context {C D : Category} {F G H : C^op ∏ C ⟶ D}.

Definition dinat_id : @Dinatural C D F F := Transform_Dinatural nat_id.

Lemma dinat_id_component (x : C) : ditransform[dinat_id] (x:=x) ≈ id.
Proof. apply fmap_id. Qed.

(** Only the natural transformations are composed here. *)
Lemma Transform_Dinatural_compose (τ : G ⟹ H) (σ : F ⟹ G) (x : C) :
  ditransform[Transform_Dinatural (τ ∙ σ)] (x:=x) ≈ τ (x, x) ∘ σ (x, x).
Proof. reflexivity. Qed.
End Components.
