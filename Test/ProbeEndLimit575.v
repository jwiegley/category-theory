Require Import Category.Lib.
Require Import Category.Lib.TList.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Theory.Isomorphism.
Require Import Category.Construction.Product.
Require Import Category.Construction.Opposite.
Require Import Category.Construction.Free.Quiver.
Require Import Category.Functor.Bifunctor.
Require Import Category.Functor.Hom.
Require Import Category.Instance.Fun.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Complete.
Require Import Category.Instance.Two.
Require Import Category.Structure.Cone.
Require Import Category.Structure.Limit.
Require Import Category.Structure.Limit.Preservation.
Require Import Category.Structure.Wedge.
Require Import Category.Structure.End.
Require Import Category.Structure.End.Limit.
Require Import Category.Construction.Arrow.Squares.
Require Import Category.Instance.Fun.TransformLimit.

(** An identity still has two incidences. Distinguish them in the
    hom-setoid, not merely by looking at the edge constructors. *)
Section Incidences.
Context {C : Category} (x : C).
Definition is_source {i j} (e : Incidence C i j) : bool :=
  match e with sub_source _ => true | sub_target _ => false end.

Lemma incidences_distinct :
  @equiv _ (@homset (Subdivision C) (sub_point x) (sub_arrow id[x]))
    (tlist_singleton (sub_source id[x])) (tlist_singleton (sub_target id[x])) → False.
Proof.
  intros [p h _].
  simpl in h.
  assert (keep : ∀ j (q : sub_arrow id[x] = j),
    is_source (Logic.transport (fun t => Incidence C (sub_point x) t) q (sub_source id[x])) = true).
  { intros j q; destruct q; reflexivity. }
  specialize (keep _ p); rewrite h in keep; discriminate.
Qed.
End Incidences.

Section Legs.
Context {C B : Category} (S : C^op ∏ C ⟶ B) (E : End S).
Local Abbreviation W := (@end_wedge _ _ _ E).
Context {x y : C} (f : x ~> y).

Example subdivision_arrow_leg (L : Limit (SubdivisionFunctor S)) :
  cone_leg (@limit_cone _ _ _ L) (sub_arrow f) ∘ to (end_is_limit S E L) ≈
  bimap[S] (op f) id ∘ @wedge_map _ _ _ W y.
Proof.
  etransitivity; [exact (end_limit_iso_legs (subdivision_end_diagram S) E L (sub_arrow f))|].
  exact (@ump_wedges _ _ _ W _ _ f).
Qed.

Example twisted_arrow_leg (L : Limit (S ◯ twisted_projection C)) :
  cone_leg (@limit_cone _ _ _ L) (twisted_object f) ∘ to (end_is_twisted_limit S E L) ≈
  bimap[S] id f ∘ @wedge_map _ _ _ W x.
Proof. exact (end_limit_iso_legs (twisted_end_diagram S) E L (twisted_object f)). Qed.

Example projection_leg (T : C ⟶ B) (L : Limit T) (A : End (T ◯ @Snd (C^op) C)) :
  cone_leg (@limit_cone _ _ _ L) x ∘ from (limit_is_end T L A) ≈
  @wedge_map _ _ _ (@end_wedge _ _ _ A) x.
Proof. exact (end_limit_iso_legs (projection_end_diagram T) A L x). Qed.
End Legs.

(** With one nonidentity arrow, compare the two directions:
    the map to [TwoXY] from the identity at its codomain goes backwards
    at the domain. In the ordinary square the domain goes forwards. *)
Local Abbreviation f := (TwoXY : TwoX ~{_2}~> TwoY).
Local Abbreviation i := (@id _2 TwoY).
Example twisted_domain :
  fst (fmap[twisted_projection _2] (twisted_target f)) ≈ f.
Proof. reflexivity. Qed.

Definition ordinary_square : carrier (square_set f i).
Proof. refine ((f,i);_); reflexivity. Defined.
Example ordinary_domain : square_domain f i ordinary_square ≈ f.
Proof. reflexivity. Qed.
Example ordinary_codomain : square_codomain f i ordinary_square ≈ i.
Proof. reflexivity. Qed.

(** Instantiate with the independently constructed limit in Sets, for
    arbitrary locally small C (not assumed to have small objects). *)
Section SmallLimit.
Universes o h d.
Constraint o <= h.
Context {J : Category@{o h h}} {C : Category@{d h h}} (F G : J ⟶ C).
Local Abbreviation L := (Sets_Limit (transformation_diagram F G)).
Example nat_limit : [[[J,C]]](F,G) ≅[Sets] vertex_obj[@limit_cone _ _ _ L] :=
  transformation_limit_iso F G L.
Example nat_component (t : F ⟹ G) (x : J) :
  cone_leg (@limit_cone _ _ _ L) (sub_point x) (to nat_limit t) ≈ transform[t] x :=
  transformation_limit_component F G L t x.
End SmallLimit.
