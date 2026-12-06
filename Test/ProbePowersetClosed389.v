(** Mac Lane IV.6 Exercise 1, Awodey §6.3, and Riehl's predicate example.
    Test the chosen categorical structures, not only their order lemmas. *)
Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Structure.Terminal.
Require Import Category.Structure.Cartesian.
Require Import Category.Structure.Cartesian.Closed.
Require Import Category.Structure.Lattice.
Require Import Category.Structure.Lattice.Category.
Require Import Category.Structure.BooleanAlgebra.
Require Import Category.Structure.BooleanAlgebra.Closed.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Powerset.
Require Import Category.Instance.Powerset.
Require Import Category.Instance.Powerset.BooleanAlgebra.
Require Import Category.Instance.Powerset.Closed.
Require Import Category.Instance.Two.
Require Import Category.Instance.Two.Monoidal.
Require Import Category.Instance.Two.Closed.
Require Import Category.Instance.Discrete.
Require Import Category.Instance.Fun.
Require Import Category.Instance.Fun.Cartesian.
Require Import Category.Instance.Fun.Terminal.
Require Import Category.Instance.Two.Predicates.

Section Algebra.
Context (B : BooleanAlgebra).
Local Abbreviation C := (LatticeCategory B).
Local Abbreviation P := (Lattice_Cartesian B).
Local Abbreviation E := (Boolean_Closed B).

Example p389_algebra_objects (a b : carrier B) :
  (@terminal_obj C (Lattice_Terminal B), @product_obj C P a b, @exponent_obj C P E a b) =
  (sl_top B, sl_meet B a b, sl_join B (ba_compl B a) b) := eq_refl.

Example p389_algebra_eval (a b : carrier B) :
  lattice_le B (sl_meet B (sl_join B (ba_compl B a) b) a) b := @eval C P E a b.

Example p389_algebra_transpose (x a b : carrier B) :
  lattice_le B (sl_meet B x a) b ↔ lattice_le B x (sl_join B (ba_compl B a) b) :=
  (@curry C P E x a b, @uncurry C P E x a b).
End Algebra.

(** No identification of object and hom universes, nor any upper bound on
    the lattice's proof level beyond what the result type itself requires. *)
Example p389_algebra_levels@{o p q s | o <= p, p <= q, p < s}
  (B : BooleanAlgebra@{o p q}) :
  @Closed@{o p s} (LatticeCategory B) (Lattice_Cartesian B) := Boolean_Closed B.

Section Subsets.
Context {X : SetoidObject}.
Local Abbreviation U := (Subsets X).
Local Abbreviation S := (carrier (Powerset_Prop_obj X)).
Local Abbreviation C := (@Subsets_Cartesian X).
Local Abbreviation E := (@Powerset_Closed X).

Example p389_whole_set (x : carrier X) : (@terminal_obj U (@Subsets_Terminal X)) x.
Proof. apply (proj2 (subset_top_at x)); exact I. Qed.

Example p389_intersection (P Q : S) (x : carrier X) :
  (@product_obj U C P Q) x <-> P x /\ Q x := subset_meet_at P Q x.

(** The universal image consumes the witness at [x] in the fiber over [y],
    without assuming that the two representatives are Leibniz equal. *)
Example p389_curry_across_fiber (P Q R : S) (h : subset_le (subset_meet P Q) R)
  (x y : carrier X) (e : x ≈ y) (py : P y) (qx : Q x) : R x :=
  @curry U C E P Q R h y py (existT Q x qx) e.

Example p389_uncurry_at (P Q R : S) (h : ∀ x, P x → Q x → R x)
  (x : carrier X) (px : P x) (qx : Q x) : R x :=
  @uncurry U C E P Q R (fun y py => proj2 (subset_impl_at Q R y) (h y py))
    x (proj2 (subset_meet_at P Q x) (conj px qx)).

Example p389_apply (Q R : S) (x : carrier X) (h : Q x → R x) (qx : Q x) : R x :=
  @eval U C E Q R x (proj2 (subset_meet_at (subset_impl Q R) Q x)
    (conj (proj2 (subset_impl_at Q R x) h) qx)).

(** Only the comparison with complement/union takes excluded middle. *)
Example p389_classical_comparison (em : ∀ A : Prop, A \/ ~ A) (Q R : S) :
  @exponent_obj U C E Q R ≈ subset_join (subset_complement Q) R :=
  powerset_boolean_impl em Q R.
End Subsets.

Example p389_subsets_raised_homs@{o u + | o < u +} (X : SetoidObject@{o o}) :
  @Closed (Subsets@{o u} X) (@Subsets_Cartesian X) := @Powerset_Closed X.

Example p389_two_truth_table (a b : TwoObj) :
  @exponent_obj _2 Two_Cartesian Two_Closed a b = TwoX <-> a = TwoY /\ b = TwoX.
Proof. destruct a,b; cbn; intuition discriminate. Qed.

(** The application arrow for false ⇒ true has distinct endpoints. *)
Example p389_two_eval : @eval _2 Two_Cartesian Two_Closed TwoX TwoY ≈ TwoXY.
Proof. apply Two_thin. Qed.

Section Families.
Context (X : Type).
Local Abbreviation D := ([DiscreteCat X, _2]).
Local Abbreviation C := (Functor_Category_Cartesian (DiscreteCat X) _2 Two_Cartesian).
Local Abbreviation E := (Two_predicates_Closed X).

Example p389_family_truth (x : X) :
  (@terminal_obj D (@Functor_Category_Terminal (DiscreteCat X) _2 Two_Terminal)) x = TwoY := eq_refl.

Example p389_family_curry (p q r : D) (f : @product_obj D C p q ~{D}~> r) (x : X) :
  TwoHom (p x) (two_impl (q x) (r x)) := transform (@curry D C E p q r f) x.

Example p389_family_uncurry (p q r : D) (f : p ~{D}~> @exponent_obj D C E q r) (x : X) :
  TwoHom (two_meet (p x) (q x)) (r x) := transform (@uncurry D C E p q r f) x.
End Families.

Section InfiniteFamily.
Local Abbreviation D := ([DiscreteCat nat, _2]).
Local Abbreviation C := (Functor_Category_Cartesian (DiscreteCat nat) _2 Two_Cartesian).
Let q : D := @DiscreteCat_Functor nat _2 (fun n => match n with O => TwoY | S _ => TwoX end).
Let r : D := @DiscreteCat_Functor nat _2 (fun _ => TwoX).
Let e := @exponent_obj D C (Two_predicates_Closed nat) q r.

Example p389_asymmetric_arrows : (r ~{D}~> q) * ((q ~{D}~> r) → False).
Proof.
  destruct (two_truth_set_order r q) as [_ back].
  destruct (two_truth_set_order q r) as [forth _].
  split.
  - apply back; intros n h; discriminate h.
  - intro f; discriminate (forth f O eq_refl).
Qed.

Example p389_varying_exponent (n : nat) : (e O, e (S n)) = (TwoX, TwoY) := eq_refl.

Example p389_quantified_exponent (n : nat) :
  subset_impl (two_truth_set q) (two_truth_set r) (S n) /\
  ~ subset_impl (two_truth_set q) (two_truth_set r) O.
Proof.
  split; [apply (proj1 (two_exponent_forall q r (S n))); reflexivity|].
  intro h; discriminate (proj2 (two_exponent_forall q r O) h).
Qed.

Example p389_quantified_product :
  subset_exists_restrict (two_truth_set q) (two_truth_set q) O /\
  ~ subset_exists_restrict (two_truth_set r) (two_truth_set q) O.
Proof.
  split; [apply (proj1 (two_product_exists q q O)); reflexivity|].
  intro h; discriminate (proj2 (two_product_exists q r O) h).
Qed.

(** Fix the comprehension at [q], which holds at zero, but restrict the
    empty predicate [r]. Restricting [q] instead would contain zero. *)
Example p389_quantified_product_operand :
  ~ subset_exists_restrict (two_truth_set q) (two_truth_set r) O.
Proof.
  intro h; refine (h False _). intros [[x qx] [rx _]]. discriminate rx.
Qed.
End InfiniteFamily.
