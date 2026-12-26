Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Construction.Opposite.
Require Import Category.Functor.Opposite.
Require Import Category.Construction.Quotient.
Require Import Category.Construction.Comma.Diagram.
Require Import Category.Construction.Elements.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Fun.
Require Import Category.Instance.StrictCat.

Generalizable All Variables.

(** * Discrete left and right fibrations (#809)

    Riehl, Category Theory in Context, Definition 2.4.13, in the setoid
    presentation of Construction/Elements.v (#345). The left variance
    fixes the domain; the right variance fixes the codomain. A lift here
    is unique up to the equality of the fibre SETOID, not Leibniz equality
    of representatives. Indeed, even over a point, two equivalent elements
    need not be equal. We require a vertical comparison, unique among ALL
    vertical arrows, and equality of the compared lifts. In particular
    parallel lifts agree. Merely having (op)cartesian lifts as in
    Theory/Fibration.v is strictly weaker: any category projects to the
    point with identity lifts, even one with nontrivial automorphisms.

    We consume the direct elements construction and its chosen lift. The
    converse uses strict object fibres with the equality witnesses retained;
    there is no UIP assumption. We give both round trips, not a 2-categorical
    equivalence. For P : E ⟶ D the object fibres must fit in the carrier
    universe of Sets, here the common hom universe. Accordingly the fibre
    functor requires E's objects at most hom-sized; the natural isomorphism
    recovering I requires D's objects at most hom-sized. Packaging the total
    round trip in StrictCat identifies E's object and hom levels, with D's
    objects no higher (About the three declarations, including constraints).
    See Endpoint.v for the relative diagonal formulation and Pullback.v for
    the distinction between restriction and a cospan limit. *)

Section Lifts.
Context {E D : Category} (P : E ⟶ D).

Definition ObjectFibre (a : D) := ∃ x : E, P x = a.

Definition fibre_image {a b : D} (x : ObjectFibre a) (y : ObjectFibre b)
    (g : `1 x ~{E}~> `1 y) : a ~> b :=
  hom_cast (`2 x) (`2 y) (fmap[P] g).

Definition FibreArrow {a b : D} (x : ObjectFibre a) (y : ObjectFibre b)
    (f : a ~> b) := ∃ g : `1 x ~{E}~> `1 y, fibre_image x y g ≈ f.

Lemma fibre_image_id {a : D} (x : ObjectFibre a) : fibre_image x x id ≈ id.
Proof. unfold fibre_image; rewrite fmap_id; apply hom_cast_id. Qed.

Lemma fibre_image_comp {a b c : D} (x : ObjectFibre a) (y : ObjectFibre b)
    (z : ObjectFibre c) (g : `1 y ~{E}~> `1 z) (f : `1 x ~{E}~> `1 y) :
  fibre_image x z (g ∘ f) ≈ fibre_image y z g ∘ fibre_image x y f.
Proof. unfold fibre_image; rewrite fmap_comp; symmetry; apply hom_cast_comp. Qed.

Definition fibre_identity {a : D} (x : ObjectFibre a) : FibreArrow x x id :=
  (id{E}; fibre_image_id x).

Definition fibre_comp {a b c : D} {x : ObjectFibre a} {y : ObjectFibre b}
    {z : ObjectFibre c} {g : b ~> c} {f : a ~> b} {h : a ~> c}
    (v : FibreArrow y z g) (u : FibreArrow x y f) (e : g ∘ f ≈ h) :
  FibreArrow x z h.
Proof.
  exists (`1 v ∘ `1 u).
  rewrite (fibre_image_comp x y z), (`2 v), (`2 u); exact e.
Defined.

Lemma faithful_lifts (H : Faithful P) {a b : D} {x : ObjectFibre a} {y : ObjectFibre b}
    {f : a ~> b} (u v : FibreArrow x y f) : `1 u ≈ `1 v.
Proof.
  apply (fmap_inj (F:=P)).
  destruct x as [x p], y as [y q]; destruct p, q.
  transitivity f; [exact (`2 u) | symmetry; exact (`2 v)].
Qed.

Record SameLift {a b : D} {x : ObjectFibre a} {y z : ObjectFibre b}
    {f : a ~> b} (u : FibreArrow x y f) (v : FibreArrow x z f) := {
  lift_vertical : FibreArrow y z id;
  lift_triangle : `1 lift_vertical ∘ `1 u ≈ `1 v;
  lift_vertical_unique : ∀ w : FibreArrow y z id, `1 lift_vertical ≈ `1 w
}.

Record IsDiscreteOpfibration := {
  discrete_lift : ∀ {a b : D} (x : ObjectFibre a) (f : a ~> b),
    ∃ y : ObjectFibre b, FibreArrow x y f;
  discrete_unique : ∀ {a b : D} {x : ObjectFibre a} {y z : ObjectFibre b}
    {f : a ~> b} (u : FibreArrow x y f) (v : FibreArrow x z f), SameLift u v
}.

Context (H : IsDiscreteOpfibration).

Lemma parallel_lifts {a b : D} {x : ObjectFibre a} {y : ObjectFibre b}
    {f : a ~> b} (u v : FibreArrow x y f) : `1 u ≈ `1 v.
Proof using H.
  pose (s := discrete_unique H u v).
  rewrite <- (lift_triangle _ _ s), (lift_vertical_unique _ _ s (fibre_identity y)).
  simpl; now rewrite id_left.
Qed.

Definition discrete_opfibration_faithful : Faithful P.
Proof using H.
  constructor; intros x y g h e.
  refine (@parallel_lifts (P x) (P y) (x; eq_refl) (y; eq_refl)
           (fmap[P] h) (g; e) (h; _)); reflexivity.
Defined.

(* Comparison is invertible, not just a one-way factorization. *)
Definition lift_vertical_iso {a b : D} {x : ObjectFibre a} {y z : ObjectFibre b}
    {f : a ~> b} (u : FibreArrow x y f) (v : FibreArrow x z f) : `1 y ≅ `1 z.
Proof using H.
  pose (w := lift_vertical u v (discrete_unique H u v)).
  pose (r := lift_vertical v u (discrete_unique H v u)).
  refine (@Build_Isomorphism E _ _ (`1 w) (`1 r) _ _).
  - exact (parallel_lifts (fibre_comp w r (id_left id)) (fibre_identity z)).
  - exact (parallel_lifts (fibre_comp r w (id_left id)) (fibre_identity y)).
Defined.

End Lifts.

Arguments discrete_lift {E D P} _ {a b} x f.
Arguments discrete_unique {E D P} _ {a b x y z f} u v.
Arguments lift_vertical {E D P a b x y z f u v} _.
Arguments lift_triangle {E D P a b x y z f u v} _.
Arguments lift_vertical_unique {E D P a b x y z f u v} _ w.

Definition IsDiscreteFibration {E D : Category} (P : E ⟶ D) :=
  IsDiscreteOpfibration (P^op).

Section ElementsLifts.
Context {D : Category} (I : D ⟶ Sets).
Local Abbreviation π := (Elements_proj I).

Definition fibre_value {a : D} (x : ObjectFibre π a) : I a.
Proof. destruct x as [[d t] e]; simpl in e; destruct e; exact t. Defined.

Lemma fibre_value_over {a b : D} {x : ObjectFibre π a} {y : ObjectFibre π b}
    {f : a ~> b} (u : FibreArrow π x y f) :
  fmap[I] f (fibre_value x) ≈ fibre_value y.
Proof.
  destruct x as [[a' t] e], y as [[b' s] p]; simpl in e, p; destruct e, p.
  destruct u as [[g Hg] H]; simpl in *; unfold fibre_image in H; simpl in H.
  etransitivity; [apply elements_respects_cond; symmetry; exact H | exact Hg].
Qed.

Definition fibre_value_arrow {a b : D} (x : ObjectFibre π a) (y : ObjectFibre π b)
    (f : a ~> b) (H : fmap[I] f (fibre_value x) ≈ fibre_value y) :
  FibreArrow π x y f.
Proof.
  destruct x as [[a' t] e], y as [[b' s] p]; simpl in e, p; destruct e, p.
  exists (f; H); reflexivity.
Defined.

Definition elements_proj_discrete_opfibration : IsDiscreteOpfibration π.
Proof.
  constructor.
  - intros a b [[d t] e] f; simpl in e; destruct e.
    exists ((b; fmap[I] f t); eq_refl), (Elements_lift I t f).
    apply Elements_lift_over.
  - intros a b x y z f u v.
    assert (e : fmap[I] id (fibre_value y) ≈ fibre_value z).
    { rewrite elements_id_cond, <- (fibre_value_over u). exact (fibre_value_over v). }
    refine {| lift_vertical := fibre_value_arrow y z id e |}.
    + exact (faithful_lifts π (Elements_proj_Faithful I)
               (fibre_comp π (fibre_value_arrow y z id e) u (id_left f)) v).
    + intro w; apply faithful_lifts; apply Elements_proj_Faithful.
Defined.

End ElementsLifts.

(* The two projections have the same data after reversing arrows, but
   #345 builds PElements_proj with its own functor-law fields. *)
Definition pelements_proj_discrete_fibration {C : Category} (I : C^op ⟶ Sets) :
  IsDiscreteFibration (PElements_proj I).
Proof.
  constructor.
  - exact (@discrete_lift _ _ _ (elements_proj_discrete_opfibration I)).
  - intros a b x y z f u v.
    destruct (discrete_unique (elements_proj_discrete_opfibration I) u v) as [w t r].
    exact (@Build_SameLift _ _ ((PElements_proj I)^op)%functor a b x y z f u v w t r).
Defined.

Section Reconstruction.
Context {E D : Category} {P : E ⟶ D} (H : IsDiscreteOpfibration P).

Definition discrete_fibre (a : D) : Sets.
Proof using H.
  refine {| carrier := ObjectFibre P a;
            is_setoid := {| equiv := fun x y => FibreArrow P x y id |} |}.
  constructor.
  - intro x; apply fibre_identity.
  - intros x y u. exact (lift_vertical (discrete_unique H u (fibre_identity P x))).
  - intros x y z u v; exact (fibre_comp P v u (id_left id)).
Defined.

Definition fibre_action {a b : D} (f : a ~> b) (x : discrete_fibre a) :=
  `1 (discrete_lift H x f).

Lemma fibre_action_over {a b : D} {f : a ~> b}
    {x : discrete_fibre a} {y : discrete_fibre b} (u : FibreArrow P x y f) :
  FibreArrow P (fibre_action f x) y id.
Proof. exact (lift_vertical (discrete_unique H (`2 (discrete_lift H x f)) u)). Qed.

Definition discrete_opfibration_functor : D ⟶ Sets.
Proof using H.
  unshelve refine {| fobj := discrete_fibre;
    fmap := fun a b f => {| morphism := fibre_action f |} |}.
  - intros x y u. apply fibre_action_over.
    exact (fibre_comp P (`2 (discrete_lift H y f)) u (id_right f)).
  - intros a b f g e x; apply fibre_action_over.
    pose (v := `2 (discrete_lift H x g)).
    exists (`1 v); transitivity g; [exact (`2 v) | now symmetry].
  - intros a x; apply fibre_action_over; apply fibre_identity.
  - intros a b c f g x; apply fibre_action_over.
    exact (fibre_comp P (`2 (discrete_lift H (fibre_action g x) f))
                        (`2 (discrete_lift H x g)) (reflexivity _)).
Defined.

End Reconstruction.

(* The right variance is reconstruction over D^op. In particular, for H
   below, [opfibration_round_trip H] gives the corresponding isomorphism
   E^op ≅[StrictCat] Elements (discrete_fibration_presheaf H) over D^op. *)
Definition discrete_fibration_presheaf@{e d h s | e <= h, h < s +}
    {E : Category@{e h h}} {D : Category@{d h h}} {P : E ⟶ D}
    (H : IsDiscreteFibration P) : D^op ⟶ Sets@{h s} :=
  @discrete_opfibration_functor (E^op) (D^op) (P^op) H.

Section FunctorRoundTrip.
Context {D : Category} (I : D ⟶ Sets).
Local Abbreviation H := (elements_proj_discrete_opfibration I).

Definition elements_fibre_iso (a : D) : discrete_fibre H a ≅[Sets] I a.
Proof.
  unshelve refine (@Build_Isomorphism Sets (discrete_fibre H a) (I a)
    {| morphism := @fibre_value D I a |}
    {| morphism := fun t => ((a; t); eq_refl) |} _ _).
  - intros x y u. rewrite <- (elements_id_cond I (fibre_value I x)).
    exact (fibre_value_over I u).
  - intros s t e. apply fibre_value_arrow. simpl. now rewrite elements_id_cond.
  - intro t; reflexivity.
  - intro x; apply fibre_value_arrow; simpl; apply elements_id_cond.
Defined.

Definition elements_functor_round_trip :
    discrete_opfibration_functor H ≅[[D, Sets]] I.
Proof.
  apply equiv_iso. exists elements_fibre_iso.
  intros a b f x. apply fibre_value_arrow. simpl.
  rewrite elements_id_cond. symmetry.
  exact (fibre_value_over I (`2 (discrete_lift H x f))).
Defined.

End FunctorRoundTrip.

Section TotalRoundTrip.
Context {E D : Category} {P : E ⟶ D} (H : IsDiscreteOpfibration P).
Local Abbreviation K := (discrete_opfibration_functor H).

Definition into_elements : E ⟶ Elements K.
Proof.
  unshelve refine (@Build_Functor E (Elements K) (fun x => (P x; (x; eq_refl)))
                     (fun x y f => (fmap[P] f; _)) _ _ _).
  - apply fibre_action_over. exists f; reflexivity.
  - intros x y f g e; exact (@fmap_respects _ _ P _ _ f g e).
  - intro x; apply fmap_id.
  - intros x y z f g; apply fmap_comp.
Defined.

Definition out_of_elements_arrow {x y : Elements K} (f : x ~> y) :
    FibreArrow P (`2 x) (`2 y) (`1 f) :=
  fibre_comp P (`2 f) (`2 (discrete_lift H (`2 x) (`1 f))) (id_left _).

Definition out_of_elements : Elements K ⟶ E.
Proof.
  unshelve refine (@Build_Functor (Elements K) E (fun x => `1 (`2 x))
                     (fun x y f => `1 (out_of_elements_arrow f)) _ _ _).
  - intros x y f g e.
    refine (parallel_lifts P H (out_of_elements_arrow f)
             (`1 (out_of_elements_arrow g); _)).
    transitivity (`1 g); [exact (`2 (out_of_elements_arrow g)) | now symmetry].
  - intro x. exact (parallel_lifts P H (out_of_elements_arrow id) (fibre_identity P (`2 x))).
  - intros x y z f g.
    refine (parallel_lifts P H (out_of_elements_arrow (f ∘ g))
              (fibre_comp P (out_of_elements_arrow f) (out_of_elements_arrow g) _)).
    reflexivity.
Defined.

(* Use StrictCat's relation directly: packaging the triangles in StrictCat
   would unnecessarily identify the object universes of E and D. *)
Definition into_elements_over :
    @equiv _ Functor_StrictEq_Setoid (Elements_proj K ◯ into_elements) P.
Proof.
  refine (@Build_strict_eq E D (Elements_proj K ◯ into_elements) P
            (fun _ => eq_refl) _); intros; reflexivity.
Defined.

Definition out_of_elements_over :
    @equiv _ Functor_StrictEq_Setoid (P ◯ out_of_elements) (Elements_proj K).
Proof.
  refine (@Build_strict_eq (Elements K) D (P ◯ out_of_elements) (Elements_proj K)
            (fun x => `2 (`2 x)) _).
  intros x y f; exact (`2 (out_of_elements_arrow f)).
Defined.

Definition opfibration_round_trip : E ≅[StrictCat] Elements K.
Proof.
  refine (@Build_Isomorphism StrictCat E (Elements K) into_elements out_of_elements _ _).
  - unshelve refine (@Build_strict_eq (Elements K) (Elements K)
            (into_elements ◯ out_of_elements) Id _ _).
    + intros [a [x e]]; simpl in e; destruct e; reflexivity.
    + intros [a [x e]] [b [y p]] f; simpl in e, p; destruct e, p.
      exact (`2 (out_of_elements_arrow f)).
  - refine (@Build_strict_eq E E (out_of_elements ◯ into_elements) Id
              (fun _ => eq_refl) _).
    intros x y f. apply (fmap_inj (F:=P) (Faithful:=discrete_opfibration_faithful P H)).
    exact (`2 (out_of_elements_arrow (fmap[into_elements] f))).
Defined.

End TotalRoundTrip.
