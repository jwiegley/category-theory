Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Structure.Initial.
Require Import Category.Structure.Cocartesian.
Require Import Category.Structure.Monoidal.
Require Import Category.Structure.Monoidal.Braided.
Require Import Category.Structure.Monoidal.Symmetric.
Require Import Category.Structure.Monoidal.Internal.Product.
Require Import Category.Construction.Cospan.Category.
Require Import Category.Construction.Cospan.Hypergraph.
Require Import Category.Construction.Cospan.Symmetric.
Require Import Category.Construction.DecoratedCospan.
Require Import Category.Instance.FinSet.
Require Import Category.Instance.FinSet.Monoidal.
Require Import Category.Instance.FinSet.Pushout.
Require Import Category.Instance.FinSet.Cospan.Operad.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Cartesian.
Require Import Category.Instance.Circuit.Decoration.

Local Open Scope nat_scope.
Local Abbreviation cart := (@CC_Monoidal Sets Sets_Cartesian Sets_Terminal).
Local Abbreviation together := (@cospan_tensor FinSet FinSet_Cocartesian _ _ _ _).

(** * Terminals are markings, not the entire vertex set

    Seven Sketches §6.5.3, Example 6.100.  A filler at t is a decorated
    cospan [0 → n ← t]: the right leg marks t terminals on n vertices,
    with no injectivity or surjectivity requirement.  Its decoration is
    exactly §6.4.3's [Circ n].  In particular a closed circuit need not
    be edgeless, whereas [Circ 0] has no possible edge endpoints.
    We inherit decorated-cospan equivalence: rename vertices compatibly
    with the markings, transporting the graph up to [CircuitIso]. *)
Definition CircuitCospan := @DecoratedCospanArrow FinSet Sets cart Circ.

Definition MarkedCirc (t : nat) : Sets :=
  {| carrier := CircuitCospan 0 t;
     is_setoid := @DecoratedCospanArrow_Setoid FinSet Sets cart Circ 0 t |}.

Definition mark_circuit {t n : nat} (p : t ~{FinSet}~> n) (G : Circuits n) :
    MarkedCirc t.
Proof.
  unshelve refine (@Build_DecoratedCospanArrow FinSet Sets cart Circ 0 t
    (@Build_CospanArrow FinSet 0 t n (fun i => Fin.case0 _ i) p) _).
  unshelve refine {| morphism := fun _ => G |}.
  intros _ _ _; reflexivity.
Defined.

Definition vertices {t} (x : MarkedCirc t) := cospan_apex (dc_cospan x).
Definition terminals {t} (x : MarkedCirc t) := cospan_in2 (dc_cospan x).
Definition circuitry {t} (x : MarkedCirc t) := dc_decoration x ttt.

Lemma marked_equiv {t} (x y : MarkedCirc t)
    (i : vertices x ≅[FinSet] vertices y)
    (Hp : to i ∘ terminals x ≈ terminals y)
    (HG : fmap[Circ] (to i) (circuitry x) ≈ circuitry y) : x ≈ y.
Proof.
  unshelve econstructor.
  - exists i; split; [apply zero_unique|exact Hp].
  - intros []; exact HG.
Qed.

Lemma mark_respects {t n} (p : t ~{FinSet}~> n) (G H : Circuits n) :
    G ≈ H → mark_circuit p G ≈ mark_circuit p H.
Proof.
  intro E. apply (marked_equiv (mark_circuit p G) (mark_circuit p H)
                   (@iso_id FinSet n)); [reflexivity|].
  transitivity G; [exact (@fmap_id FinSet Sets Circ n G)|exact E].
Qed.

(** Keep the vertices of the input graph as the *left* boundary until
    after wiring. A cospan equivalence must then intertwine exactly the
    map used to push that graph forward. Thus ordinary cospan laws suffice
    even when the final circuit has no terminals. *)
Definition present_circuit {n t} (f : n ~{FinSetCospan}~> t) (G : Circuits n) :
    MarkedCirc t := mark_circuit (cospan_in2 f) (fmap[Circ] (cospan_in1 f) G).

Definition marking_cospan {t} (x : MarkedCirc t) : vertices x ~{FinSetCospan}~> t :=
  @Build_CospanArrow FinSet _ _ _ (@id FinSet (vertices x)) (terminals x).

Definition wire_circuit {t u} (f : t ~{FinSetCospan}~> u) (x : MarkedCirc t) :
    MarkedCirc u := present_circuit (f ∘ marking_cospan x) (circuitry x).

Lemma present_respects {n t} (f g : n ~{FinSetCospan}~> t) (G : Circuits n) :
    f ≈ g → present_circuit f G ≈ present_circuit g G.
Proof.
  intros [i [H K]]; apply (marked_equiv (present_circuit f G) (present_circuit g G) i K).
  transitivity (fmap[Circ] (to i ∘ cospan_in1 f) G).
  - symmetry; exact (@fmap_comp FinSet Sets Circ _ _ _ (to i) (cospan_in1 f) G).
  - exact (@fmap_respects FinSet Sets Circ _ _ _ _ H G).
Qed.

Lemma wire_present {n t u} (f : t ~{FinSetCospan}~> u)
    (g : n ~{FinSetCospan}~> t) (G : Circuits n) :
    wire_circuit f (present_circuit g G) ≈ present_circuit (f ∘ g) G.
Proof.
  unfold wire_circuit, present_circuit; apply mark_respects.
  symmetry; exact (@fmap_comp FinSet Sets Circ _ _ _ _ (cospan_in1 g) G).
Qed.

Lemma wire_respects {t u} (f g : t ~{FinSetCospan}~> u)
    (x y : MarkedCirc t) : f ≈ g → x ≈ y → wire_circuit f x ≈ wire_circuit g y.
Proof.
  intros H [[i [L0 K]] E].
  pose (r := @Build_CospanArrow FinSet (vertices x) t (vertices y) (to i) (terminals y)).
  transitivity (present_circuit (g ∘ r) (circuitry x)).
  - apply present_respects, cospan_compose_respects_aux; [|exact H].
    exists i; split; [reflexivity|exact K].
  - transitivity (wire_circuit g (present_circuit r (circuitry x))).
    + symmetry; apply wire_present.
    + unfold wire_circuit, present_circuit; apply mark_respects.
      apply proper_morphism; exact (E ttt).
Qed.

Lemma present_marking {t} (x : MarkedCirc t) :
    present_circuit (marking_cospan x) (circuitry x) ≈ x.
Proof.
  apply (marked_equiv (present_circuit (marking_cospan x) (circuitry x)) x
           (@iso_id FinSet (vertices x))); [reflexivity|].
  transitivity (fmap[Circ] (@id FinSet (vertices x)) (circuitry x));
    exact (@fmap_id FinSet Sets Circ _ _).
Qed.

Lemma wire_id {t} (x : MarkedCirc t) : wire_circuit (@id FinSetCospan t) x ≈ x.
Proof.
  transitivity (present_circuit (marking_cospan x) (circuitry x)).
  - apply present_respects, cospan_id_left.
  - apply present_marking.
Qed.

Lemma wire_comp {s t u} (f : t ~{FinSetCospan}~> u)
    (g : s ~{FinSetCospan}~> t) (x : MarkedCirc s) :
    wire_circuit (f ∘ g) x ≈ wire_circuit f (wire_circuit g x).
Proof.
  transitivity (present_circuit (f ∘ (g ∘ marking_cospan x)) (circuitry x)).
  - apply present_respects, cospan_compose_assoc_sym.
  - symmetry; apply wire_present.
Qed.

(** Parallel assembly uses the laxator (6.81) on the internal vertices,
    and the coproduct of the two markings on the external terminals. *)
Definition parallel_circuits {s t} (x : MarkedCirc s) (y : MarkedCirc t) :
    MarkedCirc (s + t) :=
  mark_circuit (@cover FinSet FinSet_Cocartesian _ _ _ _ (terminals x) (terminals y))
    (Circ_psi (vertices x) (vertices y) (circuitry x, circuitry y)).

Lemma present_tensor {m n s t} (f : m ~{FinSetCospan}~> s)
    (g : n ~{FinSetCospan}~> t) (G : Circuits m) (H : Circuits n) :
    present_circuit (together f g) (Circ_psi m n (G,H)) ≈
    parallel_circuits (present_circuit f G) (present_circuit g H).
Proof.
  apply mark_respects.
  exact (naturality Circ_psi_nat (m,n) (cospan_apex f,cospan_apex g)
            (cospan_in1 f,cospan_in1 g) (G,H)).
Qed.

Lemma parallel_respects {s t} (x x' : MarkedCirc s) (y y' : MarkedCirc t) :
    x ≈ x' → y ≈ y' → parallel_circuits x y ≈ parallel_circuits x' y'.
Proof.
  intros [[i [L0 L]] G] [[j [R0 R]] H].
  apply (marked_equiv (parallel_circuits x y) (parallel_circuits x' y')
           (@coprod_respects_iso FinSet FinSet_Cocartesian _ _ i _ _ j)).
  - etransitivity.
    + exact (@cover_comp FinSet FinSet_Cocartesian _ _ _ _ _ _
              (to i) (terminals x) (to j) (terminals y)).
    + exact (@cover_respects FinSet FinSet_Cocartesian _ _ _ _ _ _ L _ _ R).
  - transitivity (Circ_psi (vertices x') (vertices y')
      (fmap[Circ] (to i) (circuitry x), fmap[Circ] (to j) (circuitry y))).
    + exact (naturality Circ_psi_nat (vertices x,vertices y) (vertices x',vertices y')
               (to i,to j) (circuitry x,circuitry y)).
    + apply proper_morphism; split; [exact (G ttt)|exact (H ttt)].
Qed.

Lemma wire_tensor {s t u v} (f : s ~{FinSetCospan}~> u)
    (g : t ~{FinSetCospan}~> v) (x : MarkedCirc s) (y : MarkedCirc t) :
    wire_circuit (together f g) (parallel_circuits x y) ≈ parallel_circuits (wire_circuit f x) (wire_circuit g y).
Proof.
  pose (h := together (marking_cospan x) (marking_cospan y)).
  pose (G := Circ_psi (vertices x) (vertices y) (circuitry x,circuitry y)).
  transitivity (wire_circuit (together f g) (present_circuit h G)).
  - apply wire_respects; [reflexivity|]. symmetry.
    etransitivity; [apply present_tensor|].
    apply parallel_respects; apply present_marking.
  - etransitivity; [apply wire_present|].
    transitivity (present_circuit (together (f ∘ marking_cospan x) (g ∘ marking_cospan y)) G).
    + apply present_respects; symmetry; apply cospan_tensor_compose_compat.
    + apply present_tensor.
Qed.

(** The associators, unitors and braiding in the cospan operad are
    ordinary finite-set isomorphisms viewed as cospans. *)
Lemma wire_iso {s t} (e : s ≅[FinSet] t) (x : MarkedCirc s) (y : MarkedCirc t)
    (i : vertices x ≅[FinSet] vertices y)
    (Hp : terminals y ∘ to e ≈ to i ∘ terminals x)
    (HG : fmap[Circ] (to i) (circuitry x) ≈ circuitry y) :
    wire_circuit (mor_as_cospan (to e)) x ≈ y.
Proof.
  pose (r := @Build_CospanArrow FinSet (vertices x) t (vertices x)
    (@id FinSet (vertices x)) (terminals x ∘ from e)).
  transitivity (present_circuit r (circuitry x)).
  - apply present_respects.
    exact (@cospan_compose_mor_iso_left FinSet FinSet_HasPushouts _ _ _ (marking_cospan x) e).
  - apply (marked_equiv (present_circuit r (circuitry x)) y i).
    + change (to i ∘ (terminals x ∘ from e) ≈ terminals y).
      rewrite comp_assoc, <- Hp, <- comp_assoc, iso_to_from; apply id_right.
    + transitivity (fmap[Circ] (to i) (circuitry x)); [|exact HG].
      apply proper_morphism; exact (@fmap_id FinSet Sets Circ _ _).
Qed.

Local Abbreviation M := FinSetCospan_Symmetric.
Definition empty_marked := mark_circuit (@id FinSet 0) empty_circuit.

Lemma wire_inverse {s t} (i : s ≅[FinSetCospan] t) (x : MarkedCirc s) (y : MarkedCirc t) :
    wire_circuit (to i) x ≈ y → wire_circuit (from i) y ≈ x.
Proof.
  intro H.
  transitivity (wire_circuit (from i) (wire_circuit (to i) x)).
  - apply wire_respects; [reflexivity|symmetry; exact H].
  - transitivity (wire_circuit (from i ∘ to i) x); [symmetry; apply wire_comp|].
    transitivity (wire_circuit (@id FinSetCospan s) x); [|apply wire_id].
    apply wire_respects; [exact (iso_from_to i)|reflexivity].
Qed.

Lemma wire_unit_left {t} (x : MarkedCirc t) :
    wire_circuit (to (@unit_left FinSetCospan M t)) (parallel_circuits empty_marked x) ≈ x.
Proof.
  apply (wire_iso (@unit_left FinSet FinSet_Monoidal t) (parallel_circuits empty_marked x) x
           (@unit_left FinSet FinSet_Monoidal (vertices x))).
  - exact (@to_unit_left_natural FinSet FinSet_Monoidal _ _ (terminals x)).
  - symmetry; apply Circ_unit_left.
Qed.

Lemma wire_unit_right {t} (x : MarkedCirc t) :
    wire_circuit (to (@unit_right FinSetCospan M t)) (parallel_circuits x empty_marked) ≈ x.
Proof.
  apply (wire_iso (@unit_right FinSet FinSet_Monoidal t) (parallel_circuits x empty_marked) x
           (@unit_right FinSet FinSet_Monoidal (vertices x))).
  - exact (@to_unit_right_natural FinSet FinSet_Monoidal _ _ (terminals x)).
  - symmetry; apply Circ_unit_right.
Qed.

Lemma wire_assoc {s t u} (x : MarkedCirc s) (y : MarkedCirc t) (z : MarkedCirc u) :
    wire_circuit (to (@tensor_assoc FinSetCospan M s t u))
      (parallel_circuits (parallel_circuits x y) z) ≈
    parallel_circuits x (parallel_circuits y z).
Proof.
  apply (wire_iso (@tensor_assoc FinSet FinSet_Monoidal s t u)
           (parallel_circuits (parallel_circuits x y) z) (parallel_circuits x (parallel_circuits y z))
           (@tensor_assoc FinSet FinSet_Monoidal (vertices x) (vertices y) (vertices z))).
  - exact (@to_tensor_assoc_natural FinSet FinSet_Monoidal _ _ _ _ _ _
            (terminals x) (terminals y) (terminals z)).
  - apply Circ_assoc.
Qed.

Lemma wire_braid {s t} (x : MarkedCirc s) (y : MarkedCirc t) :
    wire_circuit (@braid FinSetCospan FinSetCospan_Symmetric s t) (parallel_circuits x y) ≈
      parallel_circuits y x.
Proof.
  apply (wire_iso (@coprod_comm FinSet FinSet_Cocartesian s t)
           (parallel_circuits x y) (parallel_circuits y x)
           (@coprod_comm FinSet FinSet_Cocartesian (vertices x) (vertices y))).
  - exact (@bimap_braid FinSet FinSet_SymmetricMonoidal _ _ _ _ (terminals x) (terminals y)).
  - apply Circ_braid.
Qed.

(** ** Comparison with §6.4.3

    Give the wiring diagram the empty decoration at its apex. Fong's
    composition first adds that empty graph, then pushes along the copair
    of the pushout maps. By naturality and the right unit law this is just
    transport along the first pushout map. No [DecCospan_Coherent]
    premise or claim about the full decorated category is needed here. *)
Definition empty_wiring {s t} (f : s ~{FinSetCospan}~> t) : CircuitCospan s t :=
  @Build_DecoratedCospanArrow FinSet Sets cart Circ s t f
    (fmap[Circ] (@zero FinSet FinSet_Initial (cospan_apex f)) ∘ Circ_pure).

Definition circuit_compose {s t u} :=
  @dec_cospan_compose FinSet FinSet_HasPushouts FinSet_Monoidal Sets cart Circ
    Circ_LaxMonoidalFunctor FinSet_Cocartesian (fun m n => @id FinSet (m+n)) s t u.

Lemma merge_empty_circuit {m n p} (j : m ~{FinSet}~> p) (k : n ~{FinSet}~> p)
    (G : Circuits m) :
    @equiv _ (Circuits p) (fmap[Circ] (@merge FinSet FinSet_Cocartesian p m n j k)
      (fmap[Circ] (@id FinSet (m+n)) (Circ_psi m n
        (G, fmap[Circ] (@zero FinSet FinSet_Initial n) empty_circuit))))
    (fmap[Circ] j G).
Proof.
  pose (z := @zero FinSet FinSet_Initial n).
  pose (r := @merge FinSet FinSet_Cocartesian p m n j k).
  pose (h := @cover FinSet FinSet_Cocartesian _ _ _ _ (@id FinSet m) z).
  pose (u := to (@unit_right FinSet FinSet_Monoidal m)).
  assert (E : r ∘ h ≈ j ∘ u).
  { unfold r, h. rewrite merge_cover_compose.
    change ((j ∘ id) ▽ (k ∘ z) ≈ j ∘ (id ▽ zero)).
    rewrite <- merge_comp. apply merge_respects; [reflexivity|apply zero_unique]. }
  pose (D := Circ_psi m 0 (G,empty_circuit)).
  transitivity (fmap[Circ] r (fmap[Circ] h D)).
  - apply proper_morphism.
    transitivity (Circ_psi m n (G, fmap[Circ] z empty_circuit));
      [exact (@fmap_id FinSet Sets Circ _ _)|].
    transitivity (Circ_psi m n (fmap[Circ] (@id FinSet m) G, fmap[Circ] z empty_circuit)).
    + apply proper_morphism; split; [symmetry; exact (@fmap_id FinSet Sets Circ m G)|reflexivity].
    + symmetry; exact (naturality Circ_psi_nat (m,0) (m,n) (@id FinSet m,z) (G,empty_circuit)).
  - transitivity (fmap[Circ] (r ∘ h) D); [symmetry; exact (@fmap_comp FinSet Sets Circ _ _ _ r h D)|].
    transitivity (fmap[Circ] (j ∘ u) D); [exact (@fmap_respects FinSet Sets Circ _ _ _ _ E D)|].
    transitivity (fmap[Circ] j (fmap[Circ] u D)); [exact (@fmap_comp FinSet Sets Circ _ _ _ j u D)|].
    apply proper_morphism; symmetry; apply Circ_unit_right.
Qed.

Theorem wire_decorated {s t} (f : s ~{FinSetCospan}~> t) (x : MarkedCirc s) :
    circuit_compose (empty_wiring f) x ≈ wire_circuit f x.
Proof.
  unshelve econstructor.
  - exists (@iso_id FinSet (vertices (wire_circuit f x))); split.
    + apply zero_unique.
    + reflexivity.
  - intros [].
    transitivity (circuitry (circuit_compose (empty_wiring f) x));
      [exact (@fmap_id FinSet Sets Circ _ _)|].
    apply merge_empty_circuit.
Qed.
