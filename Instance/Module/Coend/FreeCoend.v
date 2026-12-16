Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Algebra.Rig.
Require Import Category.Construction.Product.
Require Import Category.Construction.Opposite.
Require Import Category.Construction.FunctorTensor.
Require Import Category.Functor.Opposite.
Require Import Category.Functor.Bifunctor.
Require Import Category.Functor.Hom.Limit.
Require Import Category.Instance.Fun.
Require Import Category.Instance.Sets.
Require Import Category.Instance.CMon.
Require Import Category.Instance.Ab.
Require Import Category.Instance.Mod.
Require Import Category.Instance.Mod.Free.
Require Import Category.Instance.Mod.FreeMonad.
Require Import Category.Instance.Mod.Colimit.
Require Import Category.Structure.Complete.
Require Import Category.Structure.End.
Require Import Category.Structure.Coend.
Require Import Category.Structure.Limit.Power.SetoidCopower.

(** * Evaluating labelled finite free modules (Mac Lane §IX.6, Exercise 4)

    First keep the arities abstract: a diagram J of sets with a point
    from which we can select each index by a constant map. This is the
    only property of the finite ordinals used in proving the isomorphism.
    The labels of an arity c are maps Jc → X; they act on formal sums
    by relabelling the generators.

    Use [RMod_Cocomplete_via_GAFT] at its small-shape pin: the
    common carrier and hom level h is strictly above Set. *)

Lemma setoid_copower_ext {D : Category} (H : @Cocomplete D) (S : Sets) (A Z : D)
  (f g : setoid_copower H S A ~> Z)
  (e : ∀ s, f ∘ setoid_inj H S A s ≈ g ∘ setoid_inj H S A s) : f ≈ g.
Proof.
  assert (h : Proper (equiv ==> equiv) (fun s => g ∘ setoid_inj H S A s)).
  { intros x y p; apply (@compose_respects D); [reflexivity|exact (setoid_inj_respects H S A x y p)]. }
  pose (m := setoid_copower_ump H S A _ h).
  transitivity (unique_obj m); [symmetry; exact (uniqueness m f e)|].
  exact (uniqueness m g (fun _ => reflexivity _)).
Qed.

Section Relabelling.
Universes o h so.
Constraint Set < h.
Constraint o <= h.
Constraint h < so.
Context (R : RingObject@{h h h}) {C : Category@{o h h}} (J : C ⟶ Sets@{h so}) (X : Sets@{h so}).
Local Abbreviation D := (RMod R).
Local Abbreviation F := (FreeMod R).
Local Abbreviation H := (RMod_Cocomplete_via_GAFT R).
Definition labelled_input : ([C^op, Sets] ∏ [C, D])%category :=
  (HomTo X ◯ J^op, F ◯ J).
Definition labelled_coend := copower_coend H labelled_input.
Definition labelled_leg (c : C) (s : J c ~{Sets}~> X) : F (J c) ~{D}~> coend_obj labelled_coend :=
  copower_tensor_leg H labelled_input c s.
Local Abbreviation K := (paired_diagram (SetoidCopower H) labelled_input).
Local Abbreviation labels c := (HomTo X (J c)).

Definition evaluate_arity (c : C) : K (c,c) ~{D}~> F X.
Proof.
  refine (unique_obj (setoid_copower_ump H (labels c) (F (J c))
    (fun s => fmap[F] s) _)).
  exact (@fmap_respects _ _ F (J c) X).
Defined.
Lemma evaluate_arity_at (c : C) (s : J c ~{Sets}~> X) :
  evaluate_arity c ∘ setoid_inj H (labels c) (F (J c)) s ≈ fmap[F] s.
Proof. exact (unique_property (setoid_copower_ump H (labels c) (F (J c)) _ _) s). Qed.

Lemma evaluate_component (c d t : C) (f : d ~> t) (g : c ~> d) (s : J t ~{Sets}~> X) :
  (evaluate_arity d ∘ bimap[K] (op f) g) ∘ setoid_inj H (labels t) (F (J c)) s ≈
  fmap[F] (s ∘[Sets] fmap[J] f) ∘ fmap[F] (fmap[J] g).
Proof.
  rewrite <- comp_assoc.
  transitivity (evaluate_arity d ∘
    (setoid_inj H (labels d) (F (J d)) (s ∘[Sets] fmap[J] f) ∘ fmap[F] (fmap[J] g))).
  - apply (@compose_respects D); [reflexivity|].
    exact (setoid_copower_map_inj H (fmap[fst labelled_input] (op f))
      (fmap[snd labelled_input] g) s).
  - rewrite comp_assoc; apply (@compose_respects D); [apply evaluate_arity_at|reflexivity].
Qed.
Lemma evaluate_cowedge : Cowedge_cond K (F X) evaluate_arity.
Proof.
  intros c d f; apply (setoid_copower_ext H (labels d) (F (J c)) (F X)); intro s.
  etransitivity; [exact (evaluate_component c c d f id s)|].
  etransitivity; [|symmetry; exact (evaluate_component c d d id f s)].
  rewrite !fmap_id, !id_right; apply fmap_comp.
Qed.

Definition evaluate_labels : coend_obj labelled_coend ~{D}~> F X :=
  coend_med labelled_coend (F X) evaluate_arity evaluate_cowedge.
Lemma evaluate_leg (c : C) (s : J c ~{Sets}~> X) :
  evaluate_labels ∘ labelled_leg c s ≈ fmap[F] s.
Proof.
  unfold evaluate_labels, labelled_leg, copower_tensor_leg.
  rewrite comp_assoc, (coend_med_inj labelled_coend _ _ evaluate_cowedge c).
  exact (evaluate_arity_at c s).
Qed.

Lemma evaluate_sum (c : C) (s : J c ~{Sets}~> X) (l : list (fv_pair R (J c))) :
  fv_eq (cmon_map (rm_hom evaluate_labels) (cmon_map (rm_hom (labelled_leg c s)) (fv_lc l)))
        (fv_lc (fv_lc_map R s l)).
Proof. exact (fe_trans (evaluate_leg c s (fv_lc l)) (TR_map_lc R s l)). Qed.

(** One chosen input point suffices. Each label at each generator can
    be moved along the corresponding constant map into this arity. *)
Context (u : C) (j : J u)
  (select : ∀ (c : C) (i : J c), { f : u ~> c & ∀ k : J u, fmap[J] f k ≈ i }).
Definition repeat_label (x : X) : J u ~{Sets}~> X.
Proof.
  unshelve notypeclasses refine {| morphism := fun _ => x |}.
  intros a b e; reflexivity.
Defined.
Lemma labelled_leg_respects (c : C) (s t : J c ~{Sets}~> X) (e : s ≈ t) :
  labelled_leg c s ≈ labelled_leg c t.
Proof.
  apply (@compose_respects D); [reflexivity|].
  exact (setoid_inj_respects H (labels c) (F (J c)) s t e).
Qed.
Definition insert_label : X ~{Sets}~> RMod_Forget R (coend_obj labelled_coend).
Proof using Type u j.
  unshelve notypeclasses refine {| morphism := fun x =>
    cmon_map (rm_hom (labelled_leg u (repeat_label x))) (fv_gen j) |}.
  intros x y e.
  exact (labelled_leg_respects u (repeat_label x) (repeat_label y) (fun _ => e) (fv_gen j)).
Defined.
Definition insert_labels : F X ~{D}~> coend_obj labelled_coend := fv_extend insert_label.

Lemma move_label (c : C) (s : J c ~{Sets}~> X) (i : J c) :
  insert_label (s i) ≈ cmon_map (rm_hom (labelled_leg c s)) (fv_gen i).
Proof using Type select.
  destruct (select c i) as [f ef].
  refine (transitivity
    (labelled_leg_respects u (repeat_label (s i)) (s ∘[Sets] fmap[J] f) _ (fv_gen j)) _).
  - intro k; symmetry; exact (proper_morphism s _ _ (ef k)).
  - refine (transitivity (copower_tensor_balance H labelled_input f s (fv_gen j)) _).
    apply (proper_morphism (cmon_map (rm_hom (labelled_leg c s)))).
    exact (fe_trans (free_module_fmap_generators (R:=R) (fmap[J] f) j) (fe_gen (ef j))).
Qed.

Lemma free_generators_ext {Y : Sets@{h so}} {W : D} (f g : F Y ~{D}~> W)
  (e : ∀ y : Y, cmon_map (rm_hom f) (fv_gen y) ≈ cmon_map (rm_hom g) (fv_gen y)) :
  f ≈ g.
Proof.
  intro t; exact (transitivity (fv_extend_unique W (fv_transpose g) f e t)
    (fv_extend_transpose R g t)).
Qed.

Definition labelled_iso : coend_obj labelled_coend ≅[D] F X.
Proof using Type u j select.
  refine {| to := evaluate_labels; from := insert_labels |}.
  - apply free_generators_ext; intro x.
    exact (fe_trans (evaluate_leg u (repeat_label x) (fv_gen j))
      (free_module_fmap_generators (R:=R) (repeat_label x) j)).
  - apply (coend_med_eq labelled_coend _ (fun c => @coend_inj _ _ _ labelled_coend c)
      (fun c d f => coend_cowedge labelled_coend f)).
    + intro c; apply (setoid_copower_ext H (labels c) (F (J c)) _); intro s.
      rewrite <- !comp_assoc.
      change (insert_labels ∘ (evaluate_labels ∘ labelled_leg c s) ≈ labelled_leg c s).
      rewrite evaluate_leg.
      apply free_generators_ext.
      intro i; refine (transitivity (proper_morphism (cmon_map (rm_hom insert_labels)) _ _
        (free_module_fmap_generators (R:=R) s i)) _).
      exact (move_label c s i).
    + intro c; apply id_left.
Defined.
End Relabelling.
