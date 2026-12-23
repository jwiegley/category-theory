Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Functor.Opposite.
Require Import Category.Construction.Opposite.
Require Import Category.Functor.Bifunctor.
Require Import Category.Structure.Monoidal.
Require Import Category.Structure.Monoidal.Braided.
Require Import Category.Structure.Monoidal.Symmetric.
Require Import Category.Structure.Monoidal.Braided.Proofs.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Fun.
Require Import Category.Structure.Monoidal.StarAutonomous.
Require Import Category.Structure.Monoidal.CompactClosed.
Require Import Category.Theory.Bicategory.
Require Import Category.Theory.Bicategory.OneObject.
Require Import Category.Theory.Bicategory.Adjunction.
Require Import Category.Theory.Bicategory.Mates.

(** * Compact duals (Seven Sketches, Proposition 4.60)

    A compact dual comes with a cup and cap satisfying the snakes.
    StarAutonomous instead starts with internal hom and a dualizing
    object d, takes [x,d] as dual and assumes a double-dual isomorphism.
    Here neither closedness nor reflexivity is assumed. *)
Section Deloop.
Context {C : Category} `{M : @Monoidal C}.
Local Abbreviation B := (@Monoidal_OneObject_Bicategory C M).
Local Abbreviation Adj := (@BicatAdjunction B tt tt).

Record DualPair (x d : C) := {
  cup : I ~> d ⨂ x;
  cap : x ⨂ d ~> I;
  zig : to unit_left ∘ (cap ⨂ id[x]) ∘ tensor_assoc⁻¹ ∘ (id[x] ⨂ cup) ∘ unit_right⁻¹ ≈ id[x];
  zag : to unit_right ∘ (id[d] ⨂ cap) ∘ to tensor_assoc ∘ (cup ⨂ id[d]) ∘ unit_left⁻¹ ≈ id[d]
}.

Definition dual_iff_bicat_adjunction (x d : C) : DualPair x d ↔ Adj x d.
Proof.
  split.
  - intros [u e l r]. exact (@Build_BicatAdjunction B tt tt x d u e l r).
  - intros [u e l r]. exact (Build_DualPair x d u e l r).
Defined.

Definition as_adj {x d : C} (A : DualPair x d) : Adj x d :=
  fst (dual_iff_bicat_adjunction x d) A.

Definition dual_unique {x a b : C} (A : DualPair x a) (D : DualPair x b) : a ≅[C] b :=
  adjoint_unique (as_adj A) (as_adj D).
End Deloop.

Arguments cup {C M x d} _.
Arguments cap {C M x d} _.

Section Consequences.
Context {C : Category} `{S : @SymmetricMonoidal C}.
Local Abbreviation B := (@Monoidal_OneObject_Bicategory C S).
Context `{K : @CompactClosed C S}.

Definition chosen (x : C) : DualPair x (dual x) :=
  {| cup := cc_unit x; cap := cc_counit x; zig := snake_left x; zag := snake_right x |}.

(** The delooping adjunction tensors y on the left. Braid the
    input once to match the library's right-argument convention.
    [precomp_to] inserts the cup; [precomp_from] contracts the cap. *)
Definition bend {x y z : C} (f : x ⨂ y ~> z) : x ~> dual y ⨂ z :=
  @precomp_to B tt tt y (dual y) (as_adj (chosen y)) tt x z (f ∘ braid).
Definition unbend {x y z : C} (g : x ~> dual y ⨂ z) : x ⨂ y ~> z :=
  @precomp_from B tt tt y (dual y) (as_adj (chosen y)) tt x z g ∘[C] braid.

Lemma unbend_bend {x y z : C} (f : x ⨂ y ~> z) : unbend (bend f) ≈ f.
Proof.
  transitivity (f ∘ braid ∘ braid); [|now rewrite <- comp_assoc, braid_invol, id_right].
  apply compose_respects; [|reflexivity].
  exact (@precomp_left B tt tt y (dual y) (as_adj (chosen y)) tt x z (f ∘ braid)).
Qed.

#[local] Instance bend_proper {x y z : C} : Proper (equiv ==> equiv) (@bend x y z).
Proof.
  intros f g E. exact (@precomp_to_Proper B tt tt y (dual y) (as_adj (chosen y)) tt x z
    (f ∘ braid) (g ∘ braid) (compose_respects _ _ E _ _ (reflexivity braid))).
Qed.

#[local] Instance unbend_proper {x y z : C} : Proper (equiv ==> equiv) (@unbend x y z).
Proof.
  intros f g E. unfold unbend. apply compose_respects; [|reflexivity].
  exact (@precomp_from_Proper B tt tt y (dual y) (as_adj (chosen y)) tt x z f g E).
Qed.

Lemma bend_unbend {x y z : C} (g : x ~> dual y ⨂ z) : bend (unbend g) ≈ g.
Proof.
  etransitivity; [|exact (@precomp_right B tt tt y (dual y) (as_adj (chosen y)) tt x z g)].
  unfold bend, unbend. refine (@precomp_to_Proper B tt tt y (dual y)
    (as_adj (chosen y)) tt x z _ _ _).
  now rewrite <- comp_assoc, braid_invol, id_right.
Qed.

Lemma unbend_natural {w x y z : C} (g : x ~> dual y ⨂ z) (k : w ~> x) :
  unbend (g ∘ k) ≈ unbend g ∘ (k ⨂ id[y]).
Proof.
  change (to unit_left ∘ (cc_counit y ⨂ id[z]) ∘ tensor_assoc⁻¹ ∘
    (id[y] ⨂ (g ∘ k)) ∘ braid ≈
    to unit_left ∘ (cc_counit y ⨂ id[z]) ∘ tensor_assoc⁻¹ ∘
    (id[y] ⨂ g) ∘ braid ∘ (k ⨂ id[y])).
  rewrite bimap_comp_id_left, <- !comp_assoc, bimap_braid. reflexivity.
Qed.

Lemma bend_natural {w x y z : C} (f : x ⨂ y ~> z) (k : w ~> x) :
  bend (f ∘ (k ⨂ id[y])) ≈ bend f ∘ k.
Proof.
  rewrite <- (bend_unbend (bend f ∘ k)), unbend_natural, unbend_bend. reflexivity.
Qed.

Lemma bend_target {x y z w : C} (f : x ⨂ y ~> z) (k : z ~> w) :
  bend (k ∘ f) ≈ (id[dual y] ⨂ k) ∘ bend f.
Proof.
  change ((id[dual y] ⨂ ((k ∘ f) ∘ braid)) ∘
    (to tensor_assoc ∘ (cc_unit y ⨂ id[x]) ∘ unit_left⁻¹) ≈
    (id[dual y] ⨂ k) ∘ ((id[dual y] ⨂ (f ∘ braid)) ∘
    (to tensor_assoc ∘ (cc_unit y ⨂ id[x]) ∘ unit_left⁻¹))).
  rewrite <- comp_assoc, bimap_comp_id_left, !comp_assoc. reflexivity.
Qed.

Definition compact_exp (x y z : C) : x ⨂ y ~> z ≊ x ~> dual y ⨂ z.
Proof.
  refine (@Build_Isomorphism Sets {| carrier := x ⨂ y ~> z |} {| carrier := x ~> dual y ⨂ z |}
    {| morphism := @bend x y z; proper_morphism := bend_proper |}
             {| morphism := @unbend x y z; proper_morphism := unbend_proper |} _ _).
  - intro g. apply bend_unbend.
  - intro f. apply unbend_bend.
Defined.

#[export] Instance compact_closed_SymMonClosed : @SymMonClosed C.
Proof using C S K.
  refine (@Build_SymMonClosed C S (fun y z => (dual y ⨂ z)%object) compact_exp _).
  intros x y z f. refine {| unique_obj := bend f |}.
  - change (f ≈ unbend id ∘ (bend f ⨂ id[y])).
    rewrite <- unbend_natural, id_left, unbend_bend. reflexivity.
  - intros v E. change (f ≈ unbend id ∘ (v ⨂ id[y])) in E.
    rewrite <- unbend_natural, id_left in E. rewrite E, bend_unbend. reflexivity.
Defined.
End Consequences.

(** The symmetry step for double duality: move both ends of
    a snake across the braid. The middle equality uses the rotated
    hexagon; the outside braids cancel against the unitors. *)
Section Rotation.
Context {C : Category} `{S : @SymmetricMonoidal C}.

Lemma rotate_middle (x y z : C) :
  (@braid C _ x z ⨂ id[y]) ∘ tensor_assoc⁻¹ ∘ (id[x] ⨂ @braid C _ y z)
  ≈ braid ∘ to tensor_assoc ∘ braid.
Proof.
  apply (iso_to_monic tensor_assoc).
  rewrite !comp_assoc, hexagon_identity.
  rewrite <- (comp_assoc _ (braid ⨂ id) braid), bimap_braid.
  rewrite !comp_assoc, <- hexagon_rotated. reflexivity.
Qed.

Lemma rotate_snake {x d : C} (u : I ~> d ⨂ x) (e : x ⨂ d ~> I) :
  to unit_left ∘ ((e ∘ braid) ⨂ id[d]) ∘ tensor_assoc⁻¹ ∘ (id[d] ⨂ (braid ∘ u)) ∘ unit_right⁻¹
  ≈ to unit_right ∘ (id[d] ⨂ e) ∘ to tensor_assoc ∘ (u ⨂ id[d]) ∘ unit_left⁻¹.
Proof.
  rewrite bimap_comp_id_left, bimap_comp_id_right.
  rewrite <- !comp_assoc.
  rewrite (comp_assoc (braid ⨂ id) _ _), (comp_assoc _ (id ⨂ braid) _).
  rewrite rotate_middle.
  rewrite <- !comp_assoc.
  rewrite (comp_assoc braid (id ⨂ u) _), <- (bimap_braid id u).
  rewrite braid_I_right, <- !comp_assoc, iso_to_from, id_right.
  rewrite !comp_assoc, <- (comp_assoc unit_left _ braid), bimap_braid, comp_assoc, braid_unit_left.
  reflexivity.
Qed.

Definition swapped {x d : C} (A : DualPair x d) : DualPair d x.
Proof using S.
  refine {| cup := braid ∘ cup A; cap := cap A ∘ braid |}.
  - etransitivity; [apply rotate_snake|exact (zag _ _ A)].
  - rewrite <- rotate_snake, !comp_assoc, braid_invol, id_left.
    rewrite <- (comp_assoc (cap A) _ _), braid_invol, id_right. exact (zig _ _ A).
Defined.
End Rotation.

(** Naming uses only the monoidal structure. The postcomposition
    adjunction at I identifies maps out of d with cups into b ⨂ x. *)
Section Naming.
Context {C : Category} `{M : @Monoidal C}.
Local Abbreviation B := (@Monoidal_OneObject_Bicategory C M).
Context {x d : C} (A : DualPair x d).

Definition name_dual {b : C} (k : d ~> b) : I ~> b ⨂ x :=
  (k ⨂ id[x]) ∘ cup A.

Definition read_dual {b : C} (v : I ~> b ⨂ x) : d ~> b :=
  @postcomp_to B tt tt x d (as_adj A) tt I b v ∘[C] unit_left⁻¹.

#[local] Instance read_proper {b : C} : Proper (equiv ==> equiv) (@read_dual b).
Proof.
  intros v w E. unfold read_dual. apply compose_respects; [|reflexivity].
  exact (@postcomp_to_Proper B tt tt x d (as_adj A) tt I b v w E).
Qed.

Lemma name_post {b : C} (k : d ~> b) :
  @postcomp_from B tt tt x d (as_adj A) tt I b (k ∘ unit_left) ≈[C] name_dual k.
Proof.
  change (((k ∘ unit_left) ⨂ id[x]) ∘
    (tensor_assoc⁻¹ ∘ (id[I] ⨂ cup A) ∘ unit_right⁻¹) ≈ name_dual k).
  rewrite <- unit_identity_from, <- comp_assoc, from_unit_left_natural.
  rewrite <- triangle_inverse_left, !comp_assoc.
  rewrite <- (comp_assoc _ tensor_assoc⁻¹ tensor_assoc), iso_from_to, id_right.
  unfold name_dual. rewrite <- bimap_comp, <- comp_assoc, iso_to_from, id_right, id_left. reflexivity.
Qed.

Lemma read_name {b : C} (k : d ~> b) : read_dual (name_dual k) ≈ k.
Proof.
  rewrite <- name_post. unfold read_dual.
  transitivity (k ∘ unit_left ∘ unit_left⁻¹).
  - apply compose_respects; [|reflexivity].
    exact (@postcomp_right B tt tt x d (as_adj A) tt I b (k ∘ unit_left)).
  - rewrite <- comp_assoc, iso_to_from, id_right. reflexivity.
Qed.

Lemma name_read {b : C} (v : I ~> b ⨂ x) : name_dual (read_dual v) ≈ v.
Proof.
  rewrite <- name_post. etransitivity; [|exact (@postcomp_left B tt tt x d (as_adj A) tt I b v)].
  refine (@postcomp_from_Proper B tt tt x d (as_adj A) tt I b _ _ _).
  unfold read_dual. rewrite <- comp_assoc, iso_from_to, id_right. reflexivity.
Qed.

Lemma name_inj {b : C} (k h : d ~> b) : name_dual k ≈ name_dual h → k ≈ h.
Proof.
  intro E. rewrite <- (read_name k), <- (read_name h), E. reflexivity.
Qed.
End Naming.

Section Functoriality.
Context {C : Category} `{S : @SymmetricMonoidal C} `{K : @CompactClosed C S}.

Definition bend_map {x y : C} (f : x ~> y) : dual y ~> dual x :=
  read_dual (chosen y) ((id[dual x] ⨂ f) ∘ cc_unit x).

Lemma cup_slide {x y : C} (f : x ~> y) :
  (bend_map f ⨂ id[y]) ∘ cc_unit y ≈ (id[dual x] ⨂ f) ∘ cc_unit x.
Proof. exact (name_read (chosen y) ((id[dual x] ⨂ f) ∘ cc_unit x)). Qed.

Lemma exchange {a b c d : C} (f : a ~> b) (g : c ~> d) :
  (f ⨂ id[d]) ∘ (id[a] ⨂ g) ≈ (id[b] ⨂ g) ∘ (f ⨂ id[c]).
Proof. rewrite <- !bimap_comp, !id_left, !id_right. reflexivity. Qed.

Definition dual_functor : C^op ⟶ C.
Proof using C S K.
  refine (@Build_Functor (C^op) C (fun x => @CompactClosed.dual C S K x)
    (fun x y f => @bend_map y x f) _ _ _).
  - intros x y f g E. unfold bend_map. apply read_proper. change (f ≈[C] g) in E. now rewrite E.
  - intro x. change (@obj C) in x. apply (name_inj (@chosen C S K x)).
    unfold name_dual. cbn [chosen cup].
    change ((bend_map (@id C x) ⨂ id[x]) ∘ cc_unit x ≈ (id[dual x] ⨂ id[x]) ∘ cc_unit x).
    rewrite cup_slide. reflexivity.
  - intros x y z g f. change (@obj C) in x,y,z. apply (name_inj (@chosen C S K x)).
    unfold name_dual. cbn [chosen cup].
    change ((bend_map (f ∘[C] g) ⨂ id[x]) ∘ cc_unit x ≈
      ((bend_map g ∘ bend_map f) ⨂ id[x]) ∘ cc_unit x).
    rewrite cup_slide, bimap_comp_id_right, <- comp_assoc, cup_slide.
    rewrite comp_assoc, exchange, <- comp_assoc, cup_slide, comp_assoc, <- bimap_comp_id_left.
    reflexivity.
Defined.

Definition double_dual_iso (x : C) : x ≅[C] dual (dual x) :=
  dual_unique (swapped (chosen x)) (chosen (dual x)).
Definition compact_double : C ⟶ C := dual_functor ◯ (dual_functor)^op.

Lemma swapped_slide {x y : C} (f : x ~> y) :
  (f ⨂ id[dual x]) ∘ cup (swapped (chosen x)) ≈
  (id[y] ⨂ bend_map f) ∘ cup (swapped (chosen y)).
Proof.
  cbn [cup swapped chosen].
  rewrite !comp_assoc, !bimap_braid, <- !comp_assoc, cup_slide. reflexivity.
Qed.

Lemma double_dual_cup (x : C) :
  (to (double_dual_iso x) ⨂ id[dual x]) ∘ cup (swapped (chosen x)) ≈ cc_unit (dual x).
Proof.
  exact (mate_unit_compat (as_adj (swapped (chosen x))) (as_adj (chosen (dual x)))).
Qed.

Lemma double_dual_natural {x y : C} (f : x ~> y) :
  fmap[compact_double] f ∘ to (double_dual_iso x) ≈ to (double_dual_iso y) ∘ f.
Proof.
  apply (name_inj (swapped (chosen x))).
  change (((bend_map (bend_map f) ∘ to (double_dual_iso x)) ⨂ id[dual x])
    ∘ cup (swapped (chosen x)) ≈ ((to (double_dual_iso y) ∘ f) ⨂ id[dual x])
    ∘ cup (swapped (chosen x))).
  rewrite !bimap_comp_id_right, <- !comp_assoc, double_dual_cup, cup_slide, swapped_slide.
  rewrite (comp_assoc (to (double_dual_iso y) ⨂ id) _ _), exchange, <- comp_assoc, double_dual_cup.
  reflexivity.
Qed.

Definition double_dual_nat_iso : Id[C] ≅[Fun] compact_double.
Proof.
  unshelve refine (@Build_Isomorphism (@Fun C C) Id[C] compact_double
    (@Build_Transform' C C Id[C] compact_double
      (fun x => to (double_dual_iso x)) (@double_dual_natural))
    (@Build_Transform' C C compact_double Id[C]
      (fun x => from (double_dual_iso x)) _) _ _).
  - intros x y f. cbn [Id fmap].
    apply (iso_to_monic (double_dual_iso y)).
    rewrite !comp_assoc, iso_to_from, id_left, <- double_dual_natural.
    rewrite <- comp_assoc, iso_to_from, id_right. reflexivity.
  - intro x. etransitivity; [exact (iso_to_from (double_dual_iso x))|].
    symmetry. exact (@fmap_id _ _ compact_double x).
  - intro x. exact (iso_from_to (double_dual_iso x)).
Defined.
End Functoriality.
