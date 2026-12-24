Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Construction.Opposite.
Require Import Category.Functor.Opposite.
Require Import Category.Instance.Cat.
Require Import Category.Instance.Zero.
Require Import Category.Instance.One.
Require Import Category.Instance.Two.Discrete.
Require Import Category.Instance.Discrete.Reconstruct.
Require Import Category.Structure.Discrete.
Require Import Category.Structure.Initial.
Require Import Category.Structure.Terminal.
Require Import Category.Structure.Cocartesian.
Require Import Category.Structure.Cone.
Require Import Category.Structure.Limit.
Require Import Category.Structure.Limit.Preservation.
Require Import Category.Structure.Limit.Comparison.
Require Import Category.Structure.Limit.Terminal.
Require Import Category.Structure.Limit.Cartesian.
Require Import Category.Structure.Limit.Initial.
Require Import Category.Structure.Limit.Product.Finite.
Require Import Category.Structure.Limit.FromProducts.
Require Import Category.Structure.Limit.Finite.

(** * Seven Sketches, Examples 6.31, 6.39 and 6.40

    The shapes are not assumed definitionally equal to their opposites.
    For a discrete shape with decidable object equality, reconstruct both
    categories on the same object type. Both functors fix objects. *)

Definition discrete_opposite {J : Category} (D : Discrete J) : Discrete (J^op).
Proof.
  intros x y f. destruct (D y x f) as [e H].
  destruct e. exists eq_refl. exact H.
Defined.

Definition discrete_self_dual (J : Category) (D : Discrete J)
  (dec : ∀ x y : J, {x = y} + {x <> y}) : (J^op) ≅[Cat] J :=
  iso_compose (iso_sym (@Discrete_iso_Cat J D (DiscreteRigid_dec J dec)))
    (@Discrete_iso_Cat (J^op) (discrete_opposite D) (DiscreteRigid_dec (J^op) dec)).

Definition zero_discrete : Discrete _0.
Proof. intros []. Defined.
Definition one_discrete : Discrete _1.
Proof. intros [] [] []. exists eq_refl. reflexivity. Defined.
Definition pair_discrete : Discrete Two_Discrete.
Proof. intros x y f. destruct f; exists eq_refl; reflexivity. Defined.

Definition zero_dec : ∀ x y : _0, {x = y} + {x <> y}.
Proof. intros []. Defined.
Definition pair_dec : ∀ x y : Two_Discrete, {x = y} + {x <> y}.
Proof. decide equality. Defined.

Definition Zero_op_iso : (_0^op) ≅[Cat] _0 :=
  discrete_self_dual _0 zero_discrete zero_dec.
Definition One_op_iso : (_1^op) ≅[Cat] _1.
Proof. apply (discrete_self_dual _1 one_discrete). intros [] []. left; reflexivity. Defined.
Definition Two_Discrete_op_iso : (Two_Discrete^op) ≅[Cat] Two_Discrete :=
  discrete_self_dual Two_Discrete pair_discrete pair_dec.

Definition Zero_FiniteCategory : FiniteCategory _0 := {|
  fc_size := 0;
  fc_arr := fin0_rect (fun _ => @ArrowIx _0);
  fc_cover := fun x : Empty_set => match x with end
|}.

(** On a discrete shape, any family of legs is coherent. This supplies
    the reverse of restriction without transporting along functor equality. *)
Definition discrete_family {J C : Category} (D : Discrete J) (F : J ⟶ C)
  (c : C) (p : ∀ x : J, c ~{C}~> F x) : Cone F.
Proof.
  refine (@Build_Cone J C F c (@Build_ACone J C c F p _)).
  intros x y f. destruct (D x y f) as [e H]. destruct e.
  rewrite H, fmap_id. cat.
Defined.

Section Reindex.
Context {J C : Category} (D : Discrete J)
  (dec : ∀ x y : J, {x = y} + {x <> y}).
Let W := discrete_self_dual J D dec.

Definition discrete_op_limit (F : J^op ⟶ C) : Limit F ↔ Limit (F ◯ from W).
Proof.
  split; intro L.
  - refine (@Build_Limit _ _ _ (cone_reindex (from W) (@limit_cone _ _ _ L)) _).
    intro N. exact (@ump_limits _ _ _ L
      (discrete_family (discrete_opposite D) F vertex_obj[N] (cone_leg N))).
  - refine (@Build_Limit _ _ F (discrete_family (discrete_opposite D) F
      vertex_obj[@limit_cone _ _ _ L] (cone_leg (@limit_cone _ _ _ L))) _).
    intro N. exact (@ump_limits _ _ _ L (cone_reindex (from W) N)).
Defined.
End Reindex.

Definition Initial_Colimit (C : Category) (F : _0 ⟶ C) : Colimit F ↔ @Initial C.
Proof.
  pose (T := Terminal_Limit (C^op) (F^op ◯ from Zero_op_iso)).
  pose (R := discrete_op_limit zero_discrete zero_dec (F^op)).
  split; [intro L; exact (fst T (fst R L)) | intro I; exact (snd R (snd T I))].
Defined.

Definition Cocartesian_Colimit (C : Category) :
  (∀ F : Two_Discrete ⟶ C, Colimit F) ↔ @Cocartesian C.
Proof.
  split.
  - intro H. apply (fst (Cartesian_Limit (C^op))). intro G.
    pose (F := Opposite_Functor (G ◯ to Two_Discrete_op_iso)).
    pose (L := H F).
    refine (@Build_Limit _ _ G (discrete_family pair_discrete G
      vertex_obj[@limit_cone _ _ _ L] (cone_leg (@limit_cone _ _ _ L))) _).
    intro N. exact (@ump_limits _ _ _ L (cone_reindex (to Two_Discrete_op_iso) N)).
  - intros B F. apply (snd (discrete_op_limit pair_discrete pair_dec (F^op))).
    exact (snd (Cartesian_Limit (C^op)) B (F^op ◯ from Two_Discrete_op_iso)).
Defined.

(** The unique index is both initial and terminal. Evaluation there
    computes the apex on the nose in each variance. *)
Definition One_Terminal : @Terminal _1.
Proof.
  refine (@Build_Terminal _1 ttt (fun _ => ttt) _).
  intros x [] []; reflexivity.
Defined.

Definition One_Limit {C : Category} (F : _1 ⟶ C) : Limit F := point_Limit F.
Definition One_Colimit {C : Category} (F : _1 ⟶ C) : Colimit F :=
  @terminal_Colimit _1 C One_Terminal F.

Example One_Limit_apex {C : Category} (F : _1 ⟶ C) :
  vertex_obj[@limit_cone _ _ _ (One_Limit F)] = F ttt := eq_refl.
Example One_Colimit_apex {C : Category} (F : _1 ⟶ C) :
  colimit_apex (One_Colimit F) = F ttt := eq_refl.
