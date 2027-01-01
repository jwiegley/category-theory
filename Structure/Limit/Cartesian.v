Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Structure.Cartesian.
Require Import Category.Structure.Cone.
Require Import Category.Structure.Limit.
Require Import Category.Structure.Limit.Preservation.
Require Import Category.Structure.Terminal.
Require Import Category.Instance.Cones.
Require Import Category.Instance.Cones.Limit.
Require Import Category.Instance.Two.Discrete.

Generalizable All Variables.

(** * Binary products as limits of a discrete two-object diagram *)

(* nLab:      https://ncatlab.org/nlab/show/product
   Wikipedia: https://en.wikipedia.org/wiki/Product_(category_theory)

   A binary product is the limit of a diagram of shape [Two_Discrete], the
   discrete category with two objects and only identity morphisms (see
   [Instance/Two/Discrete.v]). A functor F : Two_Discrete ⟶ C picks out an
   ordered pair of objects (F TwoDX, F TwoDY); a cone over F is an apex with
   two legs into those objects, and the limit cone is exactly the product
   F TwoDX × F TwoDY with its projections exl, exr as legs. The terminal-cone
   universal property of the limit coincides with the product UMP
   ([ump_products] in [Structure/Cartesian.v]); the empty discrete diagram
   gives the nullary product, the terminal object (see [Structure/Limit/
   Terminal.v]).

   This theorem records the equivalence in both directions: C has a limit for
   every two-object discrete diagram iff C is cartesian (has all binary
   products).

       (∀ F : Two_Discrete ⟶ C, Limit F)  ↔  Cartesian C

   Left to right: a chosen pair of objects is presented as [Pick_Two x y], the
   limit's apex becomes the product object, and the limit legs become exl/exr;
   the limit's mediating morphism becomes the pairing [fork]. Right to left:
   the product object is the cone apex and exl/exr are its legs, with [fork]
   supplying the unique factorization. *)

(* Factor the argument through one diagram and one apex. In particular,
   the fixed-pair result below does not need products for any other pair.
   As in [Cartesian_Limit], the limit vocabulary shares the hom universe
   with the shape, which is [Set] for [Two_Discrete]. *)
Section TwoLimits.
Context {C : Category@{_ Set Set}} (F : Two_Discrete ⟶ C).

Definition two_acone {z : C} (f : z ~> F TwoDX) (g : z ~> F TwoDY) :
  ACone z F.
Proof.
  unshelve econstructor.
  - intros []; [exact f | exact g].
  - intros x y h. destruct h; now rewrite fmap_id, id_left.
Defined.

Definition product_IsALimit {z : C}
  (P : IsCartesianProduct (F TwoDX) (F TwoDY) z) : IsALimit F z.
Proof.
  refine (@Build_IsALimit _ _ F z (two_acone exl' exr') _).
  intro N. unshelve eexists.
  - exact (fork' (cone_leg N TwoDX) (cone_leg N TwoDY)).
  - intros []; [apply exl'_fork | apply exr'_fork].
  - intros h H. symmetry. apply ump_product. exact (H TwoDX, H TwoDY).
Defined.

Definition two_limit_IsCartesianProduct {z : C} (L : IsALimit F z) :
  IsCartesianProduct (F TwoDX) (F TwoDY) z.
Proof.
  pose (N := fun a (f : a ~> F TwoDX) (g : a ~> F TwoDY) =>
    @Build_Cone _ _ F a (two_acone f g)).
  refine (@Build_IsCartesianProduct C _ _ z
    (fun a f g => limit_med L (N a f g))
    (limit_leg L TwoDX) (limit_leg L TwoDY) _ _).
  - intros a f f' Hf g g' Hg. apply (limit_med_unique L (N a f g)). intros [].
    + transitivity f'; [exact (limit_med_commutes L (N a f' g') TwoDX) |].
      now symmetry.
    + transitivity g'; [exact (limit_med_commutes L (N a f' g') TwoDY) |].
      now symmetry.
  - intros a f g h. split.
    + intro H. split; rewrite H.
      * exact (limit_med_commutes L (N a f g) TwoDX).
      * exact (limit_med_commutes L (N a f g) TwoDY).
    + intros [Hf Hg]. symmetry. apply (limit_med_unique L (N a f g)).
      intros []; assumption.
Defined.

End TwoLimits.

(* Keep the original universe order of [Cartesian_Limit], including the
   auxiliary universe of [Two_Discrete], across the factorization. *)
Theorem Cartesian_Limit@{u aux j c} (C : Category@{c Set Set}) :
  iffT@{u c} (∀ F : Two_Discrete@{j aux} ⟶ C, Limit@{j j Set c} F) (@Cartesian C).
Proof.
  split.
  - intro L.
    pose (P := fun x y : C => two_limit_IsCartesianProduct (Pick_Two x y)
      (limit_is_alimit (L (Pick_Two x y)))).
    exact (@Build_Cartesian C (fun x y => vertex_obj[L (Pick_Two x y)])
      (fun a x y => @fork' C x y _ (P x y) a)
      (fun x y => @exl' C x y _ (P x y))
      (fun x y => @exr' C x y _ (P x y))
      (fun a x y => @fork'_respects C x y _ (P x y) a)
      (fun a x y => @ump_product C x y _ (P x y) a)).
  - intros K F.
    pose (P := @Build_IsCartesianProduct C (F TwoDX) (F TwoDY) (F TwoDX × F TwoDY)
      (fun _ => fork) exl exr (fun _ => fork_respects _ _ _) (fun _ => ump_products)).
    exact (limitcone_limit _ (isalimit_limitcone (product_IsALimit F P))).
Qed.

(** ** Seven Sketches §3.5.2, Exercise 3.91 *)

(* At a fixed apex the two projections are precisely the legs of the
   terminal cone. The equivalence is transparent in both directions. *)
Section ProductCone.
Context {C : Category@{_ Set Set}} (x y z : C).

Definition product_is_terminal_cone :
  IsCartesianProduct x y z ↔ { A : ACone z (Pick_Two x y) &
    @IsTerminalObj (Cones (Pick_Two x y)) (@Build_Cone _ _ _ z A) } :=
  (fun P => fst (is_a_limit_iff_terminal z) (product_IsALimit (Pick_Two x y) P),
   fun T => two_limit_IsCartesianProduct (Pick_Two x y)
              (snd (is_a_limit_iff_terminal z) T)).

Lemma product_terminal_cone_legs (P : IsCartesianProduct x y z) :
  let A := `1 (fst product_is_terminal_cone P) in
  (@vertex_map _ _ _ _ A TwoDX ≈ @exl' C x y z P) *
  (@vertex_map _ _ _ _ A TwoDY ≈ @exr' C x y z P).
Proof. split; reflexivity. Qed.

Lemma terminal_cone_product_projections (A : ACone z (Pick_Two x y))
  (T : @IsTerminalObj (Cones (Pick_Two x y)) (@Build_Cone _ _ _ z A)) :
  let P := snd product_is_terminal_cone (A; T) in
  (@exl' C x y z P ≈ @vertex_map _ _ _ _ A TwoDX) *
  (@exr' C x y z P ≈ @vertex_map _ _ _ _ A TwoDY).
Proof. split; reflexivity. Qed.

End ProductCone.

(* The family-level statement follows directly from [Cartesian_Limit]. *)
Theorem Cartesian_terminal_cones (C : Category) :
  (∀ F : Two_Discrete ⟶ C, @Terminal (Cones F)) ↔ @Cartesian C.
Proof.
  split.
  - intro T. exact (fst (Cartesian_Limit C) (fun F => @Limit_Cones _ _ F (T F))).
  - intros K F. exact (Cones_Limit F (snd (Cartesian_Limit C) K F)).
Qed.
