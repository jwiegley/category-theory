Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Construction.Product.
Require Import Category.Construction.Opposite.
Require Import Category.Construction.Product.Limit.
Require Import Category.Functor.Construction.Product.
Require Import Category.Functor.Opposite.
Require Import Category.Functor.Bifunctor.
Require Import Category.Instance.Fun.
Require Import Category.Instance.Sets.
Require Import Category.Structure.Monoidal.
Require Import Category.Structure.Complete.
Require Import Category.Structure.End.
Require Import Category.Structure.End.Existence.
Require Import Category.Structure.Coend.
Require Import Category.Structure.End.Functorial.
Require Import Category.Structure.Limit.Power.SetoidCopower.

(** * The tensor product of functors (Mac Lane §IX.6)

    Unlike the pointwise tensor, this pairs functors of opposite
    variance and then identifies the two actions of each arrow of P.
    A monoidal structure alone need not supply the coend. *)
Section MonoidalTensor.
Context {P B : Category} {M : @Monoidal B} (T : P^op ⟶ B) (S : P ⟶ B).
Definition tensor_integrand : P^op ∏ P ⟶ B := tensor ◯ (T ∏⟶ S).
Definition functor_tensor (E : Coend tensor_integrand) : B := coend_obj E.
Definition functor_tensor_inj (E : Coend tensor_integrand) (p : P) :
  (T p ⨂ S p)%object ~> functor_tensor E := @coend_inj _ _ _ E p.

Lemma functor_tensor_balance (E : Coend tensor_integrand) {p q : P} (f : p ~> q) :
  functor_tensor_inj E p ∘ (fmap[T] (op f) ⨂ id) ≈
  functor_tensor_inj E q ∘ (id ⨂ fmap[S] f).
Proof.
  pose proof (coend_cowedge E f) as e.
  unfold tensor_integrand in e.
  change (functor_tensor_inj E p ∘ (fmap[T] (op f) ⨂ fmap[S] id) ≈
          functor_tensor_inj E q ∘ (fmap[T] id ⨂ fmap[S] f)) in e.
  now rewrite !fmap_id in e.
Qed.
End MonoidalTensor.

(** Small coends from cocompleteness, by duality. *)
Definition cocomplete_has_coends@{o h d +} {D : Category@{d h h}}
  (H : @Cocomplete@{h h h d} D) {C : Category@{o h h}} (F : C^op ∏ C ⟶ D) : Coend F :=
  @complete_has_ends (D^op) (Complete_op_of_Cocomplete H) (C^op) (F^op).

(** ** Functoriality for any pairing

    The same argument works for the tensor of a monoidal category
    and the copower action of Sets. No coherence or preservation of
    colimits by the pairing is needed. *)
Section Pairing.
Context {C A B D : Category} (K : A ∏ B ⟶ D).
Local Abbreviation Inputs := ([C^op, A] ∏ [C, B])%category.
Definition paired_diagram (p : Inputs) : C^op ∏ C ⟶ D :=
  K ◯ ((fst p) ∏⟶ (snd p)).
Context (E : ∀ p, Coend (paired_diagram p)).
Local Abbreviation inj p c := (@coend_inj _ _ _ (E p) c).
Section Arrow.
Context {p q : Inputs} (a : p ~> q).
Definition paired_component (x y : C) :
  paired_diagram p (x, y) ~> paired_diagram q (x, y) :=
  bimap[K] (transform[fst a] x) (transform[snd a] y).

Lemma paired_natural {x y u v : C} (f : x ~{C^op}~> u) (g : y ~> v) :
  paired_component u v ∘ bimap[paired_diagram p] f g ≈
  bimap[paired_diagram q] f g ∘ paired_component x y.
Proof.
  change (paired_component u v ∘ bimap[K] (fmap[fst p] f) (fmap[snd p] g) ≈
          bimap[K] (fmap[fst q] f) (fmap[snd q] g) ∘ paired_component x y).
  unfold paired_component.
  etransitivity; [symmetry; apply (@bimap_comp _ _ _ K)|].
  etransitivity; [|apply (@bimap_comp _ _ _ K)].
  apply (@bimap_respects _ _ _ K); apply naturality_sym.
Qed.

Definition paired_transform : paired_diagram p ⟹ paired_diagram q.
Proof using Type a.
  refine (Build_Transform' (F := paired_diagram p) (G := paired_diagram q)
    (fun xy => paired_component (fst xy) (snd xy)) _).
  intros [x y] [u v] [f g]; exact (symmetry (paired_natural f g)).
Defined.

Lemma paired_cowedge : Cowedge_cond (paired_diagram p) (coend_obj (E q))
  (fun c => inj q c ∘ paired_component c c).
Proof. exact (coend_fmap_cowedge paired_transform (E q)). Qed.
Definition paired_map : coend_obj (E p) ~> coend_obj (E q) :=
  coend_fmap paired_transform (E p) (E q).
Lemma paired_map_inj (c : C) : paired_map ∘ inj p c ≈ inj q c ∘ paired_component c c.
Proof. exact (coend_fmap_inj paired_transform (E p) (E q) c). Qed.
End Arrow.

Local Obligation Tactic := idtac.
Program Definition CoendPairing : Inputs ⟶ D := {|
  fobj := fun p => coend_obj (E p);
  fmap := fun _ _ a => paired_map a
|}.
Next Obligation.
  intros p q a b [ef eg]; unfold paired_map.
  apply (coend_fmap_respects (E p) (E q)); intros [x y].
  apply (@bimap_respects _ _ _ K); [exact (ef x)|exact (eg y)].
Qed.
Next Obligation.
  intro p; unfold paired_map.
  transitivity (coend_fmap nat_id (E p) (E p)); [|exact (coend_fmap_id (E p))].
  apply (coend_fmap_respects (E p) (E p)); intros [x y].
  reflexivity.
Qed.
Next Obligation.
  intros p q r a b; unfold paired_map.
  transitivity (coend_fmap (nat_compose (paired_transform a) (paired_transform b)) (E p) (E r)).
  - apply (coend_fmap_respects (E p) (E r)); intros [x y].
    change (paired_component (a ∘ b) x y ≈ paired_component a x y ∘ paired_component b x y).
    exact (@bimap_comp _ _ _ K _ _ _ _ _ _
      (transform[fst a] x) (transform[fst b] x) (transform[snd a] y) (transform[snd b] y)).
  - exact (coend_fmap_comp (E p) (E q) (E r) (paired_transform b) (paired_transform a)).
Qed.
End Pairing.

(** ** Exercise 5. The two diagrams vary covariantly.

    Take C small at the shared hom level h, and D cocomplete for
    shapes at h. Objects of D need not fit in h. *)
Section CopowerTensor.
Context {C D : Category} (H : @Cocomplete D).
Local Abbreviation Inputs := ([C^op, Sets] ∏ [C, D])%category.
Definition copower_coend (p : Inputs) : Coend (paired_diagram (SetoidCopower H) p) :=
  cocomplete_has_coends H _.
Definition CopowerTensor : Inputs ⟶ D := CoendPairing (SetoidCopower H) copower_coend.
Definition copower_tensor_leg (p : Inputs) (c : C) (s : fst p c) :
  snd p c ~> CopowerTensor p :=
  @coend_inj _ _ _ (copower_coend p) c ∘ setoid_inj H (fst p c) (snd p c) s.

Lemma copower_tensor_action {p q : Inputs} (a : p ~> q) (c : C) (s : fst p c) :
  fmap[CopowerTensor] a ∘ copower_tensor_leg p c s ≈
  copower_tensor_leg q c (transform[fst a] c s) ∘ transform[snd a] c.
Proof.
  unfold copower_tensor_leg; rewrite comp_assoc.
  rewrite (paired_map_inj (SetoidCopower H) copower_coend a c), <- !comp_assoc.
  apply compose_respects; [reflexivity|].
  exact (setoid_copower_map_inj H (transform[fst a] c) (transform[snd a] c) s).
Qed.

Lemma copower_tensor_balance (p : Inputs) {c d : C} (f : c ~> d) (s : fst p d) :
  copower_tensor_leg p c (fmap[fst p] (op f) s) ≈
  copower_tensor_leg p d s ∘ fmap[snd p] f.
Proof.
  pose proof (coend_cowedge (copower_coend p) f) as e.
  change (@coend_inj _ _ _ (copower_coend p) c ∘
            bimap[SetoidCopower H] (fmap[fst p] (op f)) (fmap[snd p] id) ≈
          @coend_inj _ _ _ (copower_coend p) d ∘
            bimap[SetoidCopower H] (fmap[fst p] id) (fmap[snd p] f)) in e.
  rewrite !fmap_id in e.
  transitivity ((@coend_inj _ _ _ (copower_coend p) c ∘
    bimap[SetoidCopower H] (fmap[fst p] (op f)) id) ∘ setoid_inj H (fst p d) (snd p c) s).
  - rewrite <- comp_assoc; apply compose_respects; [reflexivity|].
    symmetry; etransitivity; [apply (setoid_copower_map_inj H _ _ s)|apply id_right].
  - unfold copower_tensor_leg; rewrite e, <- !comp_assoc; apply compose_respects; [reflexivity|].
    exact (setoid_copower_map_inj H id (fmap[snd p] f) s).
Qed.
End CopowerTensor.
