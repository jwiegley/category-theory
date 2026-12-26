(** * Preorder reflection (#803): truncation, inclusion and path equations *)

Require Import Category.Lib.
Require Import Category.Lib.TList.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Adjunction.
Require Import Category.Construction.Subcategory.
Require Import Category.Construction.Quotient.
Require Import Category.Construction.PreorderReflection.
Require Import Category.Construction.Free.Quiver.
Require Import Category.Construction.Free.Quiver.Presented.
Require Import Category.Construction.Free.Quiver.Initial.
Require Import Category.Structure.Thin.
Require Import Category.Instance.Cat.
Require Import Category.Instance.StrictCat.
Require Import Category.Instance.One.
Require Import Category.Instance.Ord.
Require Import Category.Instance.Pos.
Require Import Category.Instance.Proset.
Require Import Category.Instance.Proset.Order.
Require Import Category.Instance.Square.
Require Import Category.Construction.PreorderReflection.Adjunction.
Require Import Category.Construction.PreorderReflection.Quiver.
Require Import Stdlib.Logic.Eqdep_dec.

(** The order lives in [Prop]; [HomChoice] supplies actual arrows. *)
Section Truncation.
Context (C : Category) (x y : C).

Definition reflected_order : Prop := thin_preorder C x y.

Definition repack_hom (h : reflected_order) : thin_preorder (PreorderReflect C) x y :=
  match h with inhabits f => inhabits (fmap[Reflect C] f) end.

Definition choose_hom (ch : HomChoice C) (h : reflected_order) :
  x ~{PreorderReflect C}~> y := ch x y h.

Example choice_from_comparison
  (i : PreorderReflect C ≅[Cat] Proset (thin_PreOrder C)) : HomChoice C :=
  fst (preorder_reflection_iso_iff C) i.

Example inclusion_on_right : PreorderReflector ⊣ Incl Cat Thin_Sub :=
  preorder_reflection_adjunction.

Example unit_at_C :
  @Category.Theory.Adjunction.unit _ _ _ _ preorder_reflection_adjunction C
    ≈ @QuotientProj C (TotalRel C) _ := preorder_reflection_unit C.

(** The Prop-level universal property applies to both structured donors. *)
Example factors_to_ord (P : OrdObject) (F : C ⟶ OrdAsCategory P) :
  ∃! G : Proset (thin_PreOrder C) ⟶ OrdAsCategory P,
    F ≈ G ◯ thin_to_Proset_Functor C :=
  proset_reflection_universal (ord_preorder P) F.

Example factors_to_pos (P : PosetObject) (F : C ⟶ PosetAsCategory P) :
  ∃! G : Proset (thin_PreOrder C) ⟶ PosetAsCategory P,
    F ≈ G ◯ thin_to_Proset_Functor C :=
  proset_reflection_universal (pos_preorder P) F.
End Truncation.

(** G₁: parallel generators are distinct before projection. *)
Definition g1_left : false ~{FreeOnQuiver G1}~> true := tlist_singleton G1_f.
Definition g1_right : false ~{FreeOnQuiver G1}~> true := tlist_singleton G1_g.

Example g1_distinct : g1_left ≈ g1_right → False.
Proof.
  intros [q H _].
  replace q with (@eq_refl bool true) in H by (apply UIP_dec; decide equality).
  discriminate H.
Qed.

Example g1_identified :
  fmap[Reflect (FreeOnQuiver G1)] g1_left ≈ fmap[Reflect (FreeOnQuiver G1)] g1_right :=
  reflect_parallel g1_left g1_right.

(** The loop is not already an identity, even though its reflection is
    the point. The second vertex of the issue variant stays isolated. *)
Example loop_nontrivial : Thin (FreeOnQuiver B138_loop) → False.
Proof.
  intro H.
  specialize (H tt tt tnil (tlist_singleton (B:=@edges B138_loop) tt)).
  pose proof (tlist'_equiv_lengths B138_loop tt tt tt _ _ eq_refl H) as L.
  discriminate L.
Qed.

Example loop_strict : PreorderReflect (FreeOnQuiver B138_loop) ≅[StrictCat] _1 :=
  loop_reflection_is_terminal.

Example g2_isolated (x y : G2) : quiver_reachability G2 x y → x = y.
Proof.
  intros H; apply (proj2 (free_reflection_is_reachability G2 x y)) in H.
  destruct H as [p]; induction p as [| i j e p IH]; [reflexivity |].
  destruct e; exact IH.
Qed.

(** G₃ has genuinely competing paths. G₄ loses precisely the bottom
    edge, not the composite along the top and right sides. *)
Example g3_distinct : square_diag_fh ≈ square_diag_gk → False :=
  free_square_diagonals_distinct.

Example g3_identified : CongClosure (fe_rel SquareEqns) Sq_A Sq_D
  square_diag_fh square_diag_gk :=
  snd G3_reachability Sq_A Sq_D square_diag_fh square_diag_gk.

Example g4_diagonal : quiver_reachability G4 Sq_A Sq_D.
Proof.
  apply (proj1 (free_reflection_is_reachability G4 Sq_A Sq_D)).
  exact (inhabits (tcons _ G4_f (tlist_singleton G4_h))).
Qed.

Example g4_missing_side : quiver_reachability G4 Sq_C Sq_D → False.
Proof.
  intro H; apply (proj2 (free_reflection_is_reachability G4 Sq_C Sq_D)) in H.
  destruct H as [p].
  remember Sq_C as x; induction p as [| i j e p IH]; [discriminate |].
  destruct e; discriminate.
Qed.

Example g4_free_thin : Thin (FreeOnQuiver G4).
Proof.
  intros x y p q.
  refine (@cc_least (FreeOnQuiver G4) (fun _ _ _ _ => False)
    (fun _ _ f g => f ≈ g) (AmbientCong _) _ x y p q
    (snd G4_reachability x y p q)).
  intros a b f g H; contradiction.
Qed.
