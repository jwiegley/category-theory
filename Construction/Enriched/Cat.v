Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Structure.Monoidal.
Require Import Category.Structure.Thin.
Require Import Category.Construction.Enriched.
Require Import Category.Construction.Enriched.Compose.

Generalizable All Variables.

(** The ordinary category of K-enriched categories and K-enriched functors.
    Unlike [Enriched_Fun], the source and target of a functor vary here.
    As in [StrictCat], equality of object maps is pointwise. One family of
    paths transports every hom component, including both ends of each
    endomorphism. No uniqueness of those paths is assumed. *)

Section EnrichedFunctorSetoid.
  Context {K : Category} `{@Monoidal K}.

  Definition efmap_transport {D : Enriched K} {a : K} {x y x' y' : D}
      (p : x = x') (q : y = y') (f : a ~> (x ⟿ y)) : a ~> (x' ⟿ y').
  Proof. destruct p, q; exact f. Defined.

  (* Eliminate paths directly to keep the object universe unrestricted. *)
  Local Definition reverse_path {A : Type} {x y : A} (p : x = y) : y = x.
  Proof. destruct p; reflexivity. Defined.

  Local Definition join_paths {A : Type} {x y z : A} (p : x = y) (q : y = z) : x = z.
  Proof. destruct q; exact p. Defined.

  Local Lemma efmap_transport_sym {D : Enriched K} {a : K} {x y x' y' : D}
      (p : x = x') (q : y = y') (f : a ~> (x ⟿ y)) (g : a ~> (x' ⟿ y')) :
    efmap_transport p q f ≈ g →
    efmap_transport (reverse_path p) (reverse_path q) g ≈ f.
  Proof. destruct p, q; intro Hfg; symmetry; exact Hfg. Qed.

  Local Lemma efmap_transport_trans {D : Enriched K} {a : K} {x y x' y' x'' y'' : D}
      {p : x = x'} {q : y = y'} {r : x' = x''} {s : y' = y''}
      {f : a ~> (x ⟿ y)} {g : a ~> (x' ⟿ y')} {h : a ~> (x'' ⟿ y'')} :
    efmap_transport p q f ≈ g → efmap_transport r s g ≈ h →
    efmap_transport (join_paths p r) (join_paths q s) f ≈ h.
  Proof. destruct r, s; intros Hfg Hgh; now transitivity g. Qed.

  Definition EnrichedFunctor_Setoid (C D : Enriched K) : Setoid (EnrichedFunctor K C D).
  Proof.
    refine {| equiv := fun F G =>
      { p : ∀ x : C, @efobj _ _ _ _ F x = @efobj _ _ _ _ G x
        & ∀ x y : C, efmap_transport (p x) (p y) (@efmap _ _ _ _ F x y) ≈
                     @efmap _ _ _ _ G x y } |}.
    constructor.
    - intro F; exists (fun _ => eq_refl); intros x y; reflexivity.
    - intros F G [p Hp]; exists (fun x => reverse_path (p x)); intros x y.
      now apply efmap_transport_sym.
    - intros F G J [p Hp] [q Hq]; exists (fun x => join_paths (p x) (q x)); intros x y.
      exact (efmap_transport_trans (Hp x y) (Hq x y)).
  Defined.

  Local Definition composite_path {D E : Enriched K} (G : EnrichedFunctor K D E)
      {x x' : D} {z : E} (p : x = x') (r : @efobj _ _ _ _ G x' = z) :
    @efobj _ _ _ _ G x = z.
  Proof. destruct p; exact r. Defined.

  (* First align the inputs to G, then the outputs. With all four paths
     reflexive the assertion is precisely respectfulness in K. *)
  Local Lemma efmap_transport_comp {D E : Enriched K} (G : EnrichedFunctor K D E)
      {a : K} {x y x' y' : D} {z w : E} {p : x = x'} {q : y = y'}
      {r : @efobj _ _ _ _ G x' = z} {s : @efobj _ _ _ _ G y' = w}
      {f : a ~> (x ⟿ y)} {f' : a ~> (x' ⟿ y')} {g' : (x' ⟿ y') ~> (z ⟿ w)} :
    efmap_transport r s (@efmap _ _ _ _ G x' y') ≈ g' →
    efmap_transport p q f ≈ f' →
    efmap_transport (composite_path G p r) (composite_path G q s)
      (@efmap _ _ _ _ G x y ∘ f) ≈ g' ∘ f'.
  Proof. destruct p, q, r, s; intros Hg Hf; now apply compose_respects. Qed.
End EnrichedFunctorSetoid.

Definition VCat (K : Category) `{@Monoidal K} : Category.
Proof.
  refine {| obj := Enriched K;
            hom := EnrichedFunctor K;
            homset := EnrichedFunctor_Setoid;
            id := EnrichedId;
            compose := @EnrichedCompose K _ |}.
  - intros C D E G G' [q Hq] F F' [p Hp].
    exists (fun x => composite_path G (p x) (q (@efobj _ _ _ _ F' x))).
    intros x y.
    exact (efmap_transport_comp G (Hq _ _) (Hp x y)).
  - intros C D F; exists (fun _ => eq_refl); intros x y; apply id_left.
  - intros C D F; exists (fun _ => eq_refl); intros x y; apply id_right.
  - intros A B C D F G J; exists (fun _ => eq_refl); intros x y; apply comp_assoc.
  - intros A B C D F G J; exists (fun _ => eq_refl); intros x y; apply comp_assoc_sym.
Defined.

Section VCatEquiv.
  Context {K : Category} `{@Monoidal K} {C D : Enriched K}
          {F G : EnrichedFunctor K C D}.

  Lemma VCat_equiv_obj (Hfg : F ≈[VCat K] G) :
    ∀ x : C, @efobj _ _ _ _ F x = @efobj _ _ _ _ G x.
  Proof. destruct Hfg as [p _]; exact p. Qed.

  Lemma VCat_equiv_of_thin (thin : Thin K)
      (p : ∀ x : C, @efobj _ _ _ _ F x = @efobj _ _ _ _ G x) :
    F ≈[VCat K] G.
  Proof. exists p; intros x y; apply thin. Qed.
End VCatEquiv.
