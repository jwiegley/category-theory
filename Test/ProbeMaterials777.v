Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Instance.Proset.
Require Import Category.Instance.Sets.
Require Import Category.Instance.CMon.
Require Import Category.Instance.CMon.Free.
Require Import Category.Structure.Monoidal.Strict.
Require Import Category.Structure.Monoidal.Symmetric.
Require Import Category.Structure.Monoidal.Preorder.
Require Import Category.Structure.Monoidal.Preorder.Closed.
Require Import Category.Structure.Monoidal.Preorder.Catalysis.
Require Import Category.Instance.Materials.
Require Import Stdlib.Classes.RelationClasses.
Require Import Stdlib.Lists.List.
Import ListNotations.
Local Open Scope nat_scope.
Local Infix "⊕" := mat_sum (at level 50, left associativity).

(** Formal sum computes even for gaps and repeated names. Use 7 for NaCl,
    8 for Ne, 9 for CH₄ and 10 for O₂ in the book's sample collections. *)
Example salt_single : material_of_bag [7] = mat_atom 7 := eq_refl.
Example methane_oxygen : mat_quantity (material_of_bag [9;10;10;10]) 10 = 3 := eq_refl.
Example water_neon : material_expand ((two_water ⊕ two_water) ⊕ material_of_bag [8;8;8;8;8;8])
  = [0;0;0;0;8;8;8;8;8;8] := eq_refl.
Example equal_bags : @perm_eq Substance [1;0;1;0] [0;0;1;1].
Proof. apply (proj1 (material_of_bag_eq _ _)). reflexivity. Qed.
Example unequal_multiplicities : material_of_bag [1;0;1;0] <> material_of_bag [0;1;1].
Proof. discriminate. Qed.

(** Target universe is not pinned to Set; standard-library recursor bounds remain. *)
Example extension_repeats@{o +} {L : CMonObject@{o o o}} (f : nat -> L) :
  material_extend f two_water ≈ cmon_plus L (f 0) (f 0).
Proof.
  transitivity (cmon_plus L (material_extend f water) (material_extend f water)).
  - exact (cmon_map_plus (material_extend f) water water).
  - unfold water. now rewrite material_extend_atom.
Qed.
Example extension_unique@{o +} {L : CMonObject@{o o o}} (g h : CMonHom MaterialMonoid L) :
  (forall i, g (mat_atom i) ≈ h (mat_atom i)) -> g ≈ h.
Proof.
  intro E. transitivity (material_extend (fun i => h (mat_atom i))).
  - now apply material_extend_unique.
  - symmetry. apply material_extend_unique. intro i. reflexivity.
Qed.

(** The strict and symmetric readings both use the reaction order. *)
Example chemistry_order (x y : Material) : Prop := reacts x y.
Example chemistry_strict : @StrictMonoidal (Proset (Mat_PreOrder chemistry)) :=
  smp_strict chemistry_monoidal.
Example chemistry_symmetric : @SymmetricMonoidal (Proset (Mat_PreOrder chemistry)) :=
  smp_symmetric chemistry_monoidal.
Example chemistry_unit : @smp_unit _ _ _ chemistry_monoidal = mat_empty := eq_refl.
Example chemistry_sum : @smp_tensor _ _ _ chemistry_monoidal = mat_sum := eq_refl.
Example reaction_arrow : (two_water ⊕ two_sodium) ~{Proset (Mat_PreOrder chemistry)}~> sodium_products :=
  water_sodium_reaction.

(** No reaction family, no conversions apart from identity. *)
Example empty_presentation (m n : Material) :
  mat_derives (fun _ _ => False) m n <-> m = n.
Proof.
  split.
  - refine (Mat_stuck (fun _ _ => False) m _ n). intros a b c F. destruct F.
  - intro E. subst n. apply Mat_refl.
Qed.

(** Non-closedness depends on the rules. With every reaction allowed,
    even the constant empty collection supplies all residuals. *)
Example all_reactions_closed :
  ClosedMonoidalPreorder (Mat_PreOrder (fun _ _ => True))
    (Mat_SymmetricMonoidalPreorder (fun _ _ => True)).
Proof.
  refine (closed_monoidal_preorder _ _ (fun _ _ => mat_empty) _).
  intros a c d. split; intro H; apply Mat_generator; constructor.
Defined.

Example spectator_neon :
  reacts (two_sodium ⊕ (two_water ⊕ mat_atom 8)) (sodium_products ⊕ mat_atom 8).
Proof.
  rewrite <- Mat_assoc, (Mat_comm two_sodium two_water).
  apply Mat_context. exact water_sodium_reaction.
Qed.
(** Leastness transports an invariant of the generators to every path. *)
Example neon_conserved (m n : Material) : reacts m n -> mat_quantity m 8 = mat_quantity n 8.
Proof.
  refine (Mat_least chemistry (fun x y => mat_quantity x 8 = mat_quantity y 8) _ _ _ m n).
  - constructor.
    + intro x. reflexivity.
    + intros x y z E F. exact (eq_trans E F).
  - intros x y r. destruct r; reflexivity.
  - intros x y c E. now rewrite !mat_quantity_sum, E.
Qed.
Example no_free_disposal : ~ reacts two_water mat_empty.
Proof.
  intro H. pose proof (sodium_free_stuck two_water eq_refl eq_refl eq_refl mat_empty H) as E.
  discriminate E.
Qed.

Example catalyst_returns : reacts ((hydrogen ⊕ peroxide) ⊕ two_sodium) (two_water ⊕ two_sodium) :=
  proj1 water_sodium_catalyst_example.
Example catalyst_necessary : ~ reacts (hydrogen ⊕ peroxide) two_water :=
  proj2 water_sodium_catalyst_example.

Example sodium_does_not_reflect :
  ~ (forall x y, reacts (x ⊕ two_sodium) (y ⊕ two_sodium) -> reacts x y) :=
  Mat_tensor_not_order_reflecting.

(** Example 2.86: directly test the printed counts and hom direction. *)
Example printed_reaction : reacts (material_of_bag [0;0;1;1]) (material_of_bag [2;2;3]) :=
  water_sodium_reaction.
Example printed_transpose
    (K : ClosedMonoidalPreorder (Mat_PreOrder chemistry) chemistry_monoidal) :
  reacts (material_of_bag [0;0])
    (@cmp_hom _ _ _ chemistry_monoidal K (material_of_bag [1;1]) (material_of_bag [2;2;3])) :=
  water_sodium_transpose K.
Example two_water_is_not_the_residual :
  (forall a, reacts (a ⊕ two_sodium) sodium_products -> reacts a two_water) -> False.
Proof. intro H. exact (catalyst_necessary (H _ peroxide_sodium_reaction)). Qed.
Example printed_pair_no_residual :
  ~ ex (fun r => forall a,
    reacts (a ⊕ material_of_bag [1;1]) (material_of_bag [2;2;3]) <-> reacts a r).
Proof. intros [r H]. exact (Mat_no_sodium_residual r H). Qed.
