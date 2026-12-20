Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Morphisms.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Theory.Equivalence.
Require Import Category.Theory.Equivalence.FullFaithful.
Require Import Category.Theory.Equivalence.Adjoint.
Require Import Category.Construction.Product.
Require Import Category.Functor.Bifunctor.
Require Import Category.Functor.Construction.Product.
Require Import Category.Instance.Fun.
Require Import Category.Structure.Monoidal.
Require Import Category.Structure.Monoidal.Braided.
Require Import Category.Structure.Monoidal.Symmetric.
Require Import Category.Functor.Structure.Monoidal.
Require Import Category.Functor.Structure.Monoidal.Braided.

Generalizable All Variables.

(** * Symmetric monoidal equivalences

    A strong symmetric monoidal functor F is a symmetric monoidal
    equivalence precisely when its underlying functor is an equivalence.
    The symmetric monoidal structure on the chosen quasi-inverse G is a
    consequence, not a third field. No instance chooses an equivalence.

    Use the hom-isomorphism of [equiv_adjunction]: the mate of a map
    h : a ~> G x is ε_x ∘ F h, with ε the given counit. Transpose the
    inverse unit comparison of F and the composites

      F (G x ⨂ G y) ── μ⁻¹ ──> F (G x) ⨂ F (G y) ── ε ⨂ ε ──> x ⨂ y.

    These transposes are invertible by full faithfulness. Check coherence
    on mates, cancelling the comparisons of F. This uses no triangle
    identities for the originally supplied pair of natural isomorphisms. *)

Section SymmetricMonoidalEquivalence.

Context {C D : Category}.
Context `{SC : @SymmetricMonoidal C} `{SD : @SymmetricMonoidal D}.

Record SymmetricMonoidalEquivalence (F : C ⟶ D) : Type := {
  sme_functor : SymmetricMonoidalFunctor F;
  sme_equivalence : EquivalenceOfCategories F
}.

Context {F : C ⟶ D} (M : SymmetricMonoidalEquivalence F).

Let B : BraidedMonoidalFunctor F := sme_functor F M.
Let E := sme_equivalence F M.
Local Notation "'G'" := (@quasi_inverse C D F E).
Local Notation "'eps'" := (@equivalence_counit_at C D F E).
Let mu := @ap_iso C D _ _ F B.
Let eta := @pure_iso C D _ _ F B.

Local Definition tensor_iso {A : Category} `{MA : @Monoidal A}
  {a b c d : A} (i : a ≅ b) (j : c ≅ d) : a ⨂ c ≅ b ⨂ d :=
  @bifunctor_respects A A A (@tensor A MA) (a, c) (b, d) (i, j).

(* Transposition across the equivalence takes isomorphisms to isomorphisms.
   The section of fmap used by FullyFaithful is exactly the one used by
   equiv_adj_to, so the computation rule is the hom-isomorphism law. *)
Local Definition transpose_iso {a : C} {x : D} (i : F a ≅ x) : a ≅ G x :=
  @FullyFaithful C D F (Equivalence_Full E) (Equivalence_Faithful E) a (G x)
    (iso_compose (iso_sym (eps x)) i).

Local Lemma transpose_iso_spec {a : C} {x : D} (i : F a ≅ x) :
  equiv_adj_from E (to (transpose_iso i)) ≈ to i.
Proof. exact (equiv_adj_from_to E (to i)). Qed.

Local Lemma mate_inj {a : C} {x : D} (f g : a ~> G x) :
  equiv_adj_from E f ≈ equiv_adj_from E g → f ≈ g.
Proof.
  intro H.
  apply (fmap_inj (Faithful := Equivalence_Faithful E)).
  apply (monic (Monic := iso_to_monic (eps x))).
  exact H.
Qed.

Local Lemma mate_pre {a b : C} {x : D} (f : b ~> G x) (g : a ~> b) :
  equiv_adj_from E (f ∘ g) ≈ equiv_adj_from E f ∘ fmap[F] g.
Proof. unfold equiv_adj_from; now rewrite fmap_comp, comp_assoc. Qed.

Local Lemma mate_post {a : C} {x y : D} (f : x ~> y) (g : a ~> G x) :
  equiv_adj_from E (fmap[G] f ∘ g) ≈ f ∘ equiv_adj_from E g.
Proof.
  unfold equiv_adj_from.
  rewrite fmap_comp, !comp_assoc.
  now rewrite (equivalence_counit_to_natural (E := E) f).
Qed.

Local Lemma mate_id (x : D) : equiv_adj_from E (id[G x]) ≈ to (eps x).
Proof. unfold equiv_adj_from; now rewrite fmap_id, id_right. Qed.

Local Lemma mu_natural {a b c d : C} (f : a ~> b) (g : c ~> d) :
  fmap[F] (bimap f g) ∘ to (mu a c)
    ≈ to (mu b d) ∘ bimap (fmap[F] f) (fmap[F] g).
Proof.
  exact (@naturality _ _ _ _ (to (@ap_functor_iso C D _ _ F B))
           (a, c) (b, d) (f, g)).
Qed.

Local Definition inverse_pure : I ≅ G I := transpose_iso (iso_sym eta).

Local Definition inverse_ap (x y : D) : G x ⨂ G y ≅ G (x ⨂ y) :=
  transpose_iso (iso_compose (tensor_iso (eps x) (eps y))
                             (iso_sym (mu (G x) (G y)))).

Local Lemma mate_pure : equiv_adj_from E (to inverse_pure) ∘ to eta ≈ id.
Proof.
  unfold inverse_pure.
  rewrite transpose_iso_spec.
  apply iso_from_to.
Qed.

Local Lemma mate_ap (x y : D) :
  equiv_adj_from E (to (inverse_ap x y)) ∘ to (mu (G x) (G y))
    ≈ bimap (to (eps x)) (to (eps y)).
Proof.
  unfold inverse_ap.
  rewrite transpose_iso_spec.
  change ((bimap (to (eps x)) (to (eps y)) ∘ from (mu (G x) (G y)))
             ∘ to (mu (G x) (G y)) ≈ bimap (to (eps x)) (to (eps y))).
  now rewrite <- comp_assoc, iso_from_to, id_right.
Qed.

(* Transposing a tensor of arrows into G amounts to tensoring the
   transposes, once the domain is identified by F's tensor comparison. *)
Local Lemma mate_tensor {a b : C} {x y : D} (f : a ~> G x) (g : b ~> G y) :
  equiv_adj_from E (to (inverse_ap x y) ∘ bimap f g) ∘ to (mu a b)
    ≈ bimap (equiv_adj_from E f) (equiv_adj_from E g).
Proof.
  unfold equiv_adj_from.
  rewrite fmap_comp, <- !comp_assoc, mu_natural, !comp_assoc.
  rewrite (mate_ap x y).
  now rewrite <- bimap_comp.
Qed.

Local Lemma inverse_ap_natural {x x' y y' : D} (f : x ~> x') (g : y ~> y') :
  fmap[G] (bimap f g) ∘ to (inverse_ap x y)
    ≈ to (inverse_ap x' y') ∘ bimap (fmap[G] f) (fmap[G] g).
Proof.
  apply mate_inj.
  apply (epic (Epic := iso_to_epic (mu (G x) (G y)))).
  rewrite mate_post, <- comp_assoc, mate_ap, mate_tensor.
  unfold equiv_adj_from.
  now rewrite !equivalence_counit_to_natural, bimap_comp.
Qed.

Local Definition inverse_ap_functor_iso :
  (⨂) ◯ G ∏⟶ G ≅[[D ∏ D, C]] G ◯ (⨂).
Proof.
  apply equiv_iso.
  unshelve eexists; [intros [x y]; exact (inverse_ap x y)|].
  intros [x y] [x' y'] [f g].
  change (bimap (fmap[G] f) (fmap[G] g)
    ≈ from (inverse_ap x' y') ∘ fmap[G] (bimap f g) ∘ to (inverse_ap x y)).
  rewrite <- comp_assoc, inverse_ap_natural, comp_assoc.
  now rewrite iso_from_to, id_left.
Defined.

Local Lemma cancel_tensor {a b c d t : D} (i : a ≅ b) (j : c ≅ d)
  (f g : b ⨂ d ~> t) :
  f ∘ bimap (to i) (to j) ≈ g ∘ bimap (to i) (to j) → f ≈ g.
Proof. apply (epic (Epic := iso_to_epic (tensor_iso i j))). Qed.

Local Lemma inverse_unit_left (x : D) :
  to unit_left ≈ fmap[G] (to unit_left) ∘ to (inverse_ap I x)
                   ∘ bimap (to inverse_pure) (id[G x]).
Proof.
  rewrite <- comp_assoc.
  apply mate_inj.
  apply (epic (Epic := iso_to_epic (mu I (G x)))).
  apply (cancel_tensor eta iso_id).
  rewrite mate_post, <- (comp_assoc (to unit_left)), mate_tensor, mate_id.
  unfold equiv_adj_from at 1.
  change (to (@iso_id D (F (G x)))) with (id[F (G x)]).
  rewrite <- !comp_assoc, <- bimap_comp, mate_pure, id_right.
  rewrite (comp_assoc (fmap[F] _)), <- to_unit_left_natural.
  apply compose_respects; [reflexivity|].
  symmetry; exact (@monoidal_unit_left C D _ _ F B (G x)).
Qed.

Local Lemma inverse_unit_right (x : D) :
  to unit_right ≈ fmap[G] (to unit_right) ∘ to (inverse_ap x I)
                   ∘ bimap (id[G x]) (to inverse_pure).
Proof.
  rewrite <- comp_assoc.
  apply mate_inj.
  apply (epic (Epic := iso_to_epic (mu (G x) I))).
  apply (cancel_tensor iso_id eta).
  rewrite mate_post, <- (comp_assoc (to unit_right)), mate_tensor, mate_id.
  unfold equiv_adj_from at 1.
  change (to (@iso_id D (F (G x)))) with (id[F (G x)]).
  rewrite <- !comp_assoc, <- bimap_comp, mate_pure, id_right.
  rewrite (comp_assoc (fmap[F] _)), <- to_unit_right_natural.
  apply compose_respects; [reflexivity|].
  symmetry; exact (@monoidal_unit_right C D _ _ F B (G x)).
Qed.

Local Lemma mu_assoc (a b c : C) :
  fmap[F] (to tensor_assoc) ∘ to (mu (a ⨂ b) c) ∘ bimap (to (mu a b)) id
    ≈ to (mu a (b ⨂ c)) ∘ bimap id (to (mu b c)) ∘ to tensor_assoc.
Proof. exact (@monoidal_assoc C D _ _ F B a b c). Qed.

Local Lemma inverse_assoc (x y z : D) :
  fmap[G] (to tensor_assoc) ∘ to (inverse_ap (x ⨂ y) z)
    ∘ bimap (to (inverse_ap x y)) id
  ≈ to (inverse_ap x (y ⨂ z)) ∘ bimap id (to (inverse_ap y z)) ∘ to tensor_assoc.
Proof.
  rewrite <- (comp_assoc (fmap[G] _)).
  apply mate_inj.
  apply (epic (Epic := iso_to_epic (mu (G x ⨂ G y) (G z)))).
  apply (cancel_tensor (mu (G x) (G y)) iso_id).
  change (to (@iso_id D (F (G z)))) with (id[F (G z)]).
  rewrite mate_post, (mate_pre _ (to tensor_assoc)).
  rewrite <- (comp_assoc (to tensor_assoc)), mate_tensor, mate_id.
  rewrite <- !comp_assoc, <- bimap_comp, mate_ap, id_right.
  rewrite (comp_assoc (fmap[F] _)), mu_assoc, !comp_assoc.
  rewrite mate_tensor, mate_id.
  rewrite <- bimap_comp, mate_ap, id_right.
  symmetry; apply to_tensor_assoc_natural.
Qed.

Local Lemma mu_braid (a b : C) :
  fmap[F] braid ∘ to (mu a b) ≈ to (mu b a) ∘ braid.
Proof. exact (@braid_compat C D _ _ F B a b). Qed.

Local Lemma inverse_braid (x y : D) :
  fmap[G] braid ∘ to (inverse_ap x y) ≈ to (inverse_ap y x) ∘ braid.
Proof.
  apply mate_inj.
  apply (epic (Epic := iso_to_epic (mu (G x) (G y)))).
  rewrite mate_post, (mate_pre _ braid), <- !comp_assoc.
  rewrite mate_ap, mu_braid, comp_assoc, mate_ap.
  spose (braid_natural _ _ (to (eps x)) _ _ (to (eps y))) as H.
  rewrite <- (comp_assoc braid), <- !bimap_comp, !id_left, !id_right in H.
  symmetry; exact H.
Qed.

Local Definition inverse_monoidal : MonoidalFunctor G.
Proof.
  refine {| pure_iso := inverse_pure;
            ap_functor_iso := inverse_ap_functor_iso;
            pure_iso_left := fun x => iso_compose (inverse_ap I x)
              (tensor_iso inverse_pure iso_id);
            pure_iso_right := fun x => iso_compose (inverse_ap x I)
              (tensor_iso iso_id inverse_pure);
            ap_iso_assoc := fun x y z => iso_compose (inverse_ap x (y ⨂ z))
              (iso_compose (tensor_iso iso_id (inverse_ap y z)) tensor_assoc)
         |}.
  - exact inverse_unit_left.
  - exact inverse_unit_right.
  - exact inverse_assoc.
Defined.

Definition sme_quasi_inverse : SymmetricMonoidalFunctor G :=
  {| braided_is_strong := inverse_monoidal;
     braid_compat := inverse_braid |}.

(* The original counit F ◯ G ⇒ Id is monoidal for the derived structure. *)
Lemma sme_counit_unit :
  to (eps I) ∘ fmap[F] (to (@pure_iso D C _ _ G sme_quasi_inverse))
    ∘ to eta ≈ id.
Proof. exact mate_pure. Qed.

Lemma sme_counit_tensor (x y : D) :
  to (eps (x ⨂ y)) ∘ fmap[F] (to (@ap_iso D C _ _ G sme_quasi_inverse x y))
    ∘ to (mu (G x) (G y)) ≈ bimap (to (eps x)) (to (eps y)).
Proof. exact (mate_ap x y). Qed.

End SymmetricMonoidalEquivalence.

Arguments sme_functor {C D SC SD F} _.
Arguments sme_equivalence {C D SC SD F} _.
