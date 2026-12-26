(** * Reachability and path equations

    Fong and Spivak, Seven Sketches in Compositionality, §3.2.3,
    Exercises 3.21–3.22 and Remark 3.23. The paths in [FreeOnQuiver]
    are typed lists. Reachability below is defined independently, by
    reflexive transitive closure of the existence of an edge. *)

Require Import Category.Lib.
Require Import Category.Lib.TList.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Construction.Quotient.
Require Import Category.Construction.PreorderReflection.
Require Import Category.Construction.Free.Quiver.
Require Import Category.Construction.Free.Quiver.Presented.
Require Import Category.Construction.Free.Quiver.Initial.
Require Import Category.Structure.Thin.
Require Import Category.Functor.Diagonal.
Require Import Category.Instance.Cat.
Require Import Category.Instance.StrictCat.
Require Import Category.Instance.StrictCat.ToCat.
Require Import Category.Instance.One.
Require Import Category.Instance.Square.
Require Import Stdlib.Classes.RelationClasses.
Require Import Stdlib.Relations.Relation_Operators.

(** ** Exercise 3.21 *)
Section Reachability.
Context (G : Quiver).

Definition quiver_reachability : G → G → Prop :=
  clos_refl_trans G (fun x y => inhabited (@edges G x y)).

Definition reachability_PreOrder : PreOrder quiver_reachability.
Proof.
  split.
  - intro x; apply rt_refl.
  - intros x y z; exact (rt_trans _ _ x y z).
Defined.

Theorem free_reflection_is_reachability (x y : G) :
  thin_preorder (PreorderReflect (FreeOnQuiver G)) x y <->
  quiver_reachability x y.
Proof.
  split.
  - intros [p]; induction p as [| i j e p IH].
    + apply rt_refl.
    + eapply rt_trans; [apply rt_step; exact (inhabits e) | exact IH].
  - intro H; induction H as [x y [e] | x | x y z _ IH _ IH'].
    + exact (inhabits (tlist_singleton (B:=@edges G) e)).
    + exact (inhabits (@id (FreeOnQuiver G) x)).
    + destruct IH as [p], IH' as [q].
      exact (inhabits (@compose (FreeOnQuiver G) x y z q p)).
Qed.

(** The equations change only the path setoids, never reachability. Thus
    the only work for a smaller generating list of equations is to show
    that it already identifies all parallel paths. *)
Definition PresentsReachability (R : PathRel G) : Type :=
  (∀ x y : G, thin_preorder (PresentedQuiver G R) x y <->
              quiver_reachability x y) ∧ Thin (PresentedQuiver G R).

Lemma reachability_presentation (R : PathRel G) :
  Thin (PresentedQuiver G R) → PresentsReachability R.
Proof. intro H; split; [exact free_reflection_is_reachability | exact H]. Qed.

Theorem all_parallel_paths_present_reachability :
  PresentsReachability (TotalRel (FreeOnQuiver G)).
Proof.
  apply reachability_presentation; intros x y p q.
  apply presented_relations_hold; exact I.
Qed.
End Reachability.

(** A small generating set suffices if one can give at most one normal
    path per pair of vertices, covering identities and closed under
    prepending a generator up to the presented equivalence. *)
Section NormalPaths.
Context (G : Quiver) (R : PathRel G).
Local Abbreviation D := (PresentedQuiver G R).
Context (normal : ∀ x y : G, option (x ~{D}~> y)).

Local Definition normalizes {x y : G} (p : x ~{D}~> y) : Type :=
  match normal x y with Some q => p ≈ q | None => False end.

Local Lemma normal_paths_present_reachability
  (empty : ∀ x : G, normalizes (@id D x))
  (step : ∀ (x y z : G) (e : @edges G x y),
    match normal y z with
    | Some q => normalizes (q ∘ @pgen G R x y e)
    | None => True
    end) : PresentsReachability G R.
Proof.
  assert (H : ∀ (x y : G) (p : x ~{D}~> y), normalizes p).
  { intros x y p; induction p as [| i j e p IH].
    - apply empty.
    - specialize (step i j y e).
      unfold normalizes in *.
      destruct (normal j y) as [q|]; [| contradiction].
      destruct (normal i y) as [r|]; [| contradiction].
      transitivity (q ∘ @pgen G R i j e); [| exact step].
      transitivity (@compose D i j y p (@pgen G R i j e)).
      + unfold pgen, tlist_singleton; apply cc_equiv; simpl.
        now rewrite <- tlist_app_cons.
      + apply compose_respects; [exact IH | reflexivity]. }
  apply reachability_presentation; intros x y p q.
  pose proof (H x y p) as Hp; pose proof (H x y q) as Hq.
  unfold normalizes in Hp, Hq; destruct (normal x y) as [r|]; [| contradiction].
  transitivity r; [exact Hp | symmetry; exact Hq].
Qed.
End NormalPaths.

(** G₁: identify the two edges f and g. *)
Inductive G1Edge : bool → bool → Set :=
  | G1_f : G1Edge false true
  | G1_g : G1Edge false true.
Definition G1 : Quiver := Build_Quiver_Standard_Eq bool G1Edge.

Inductive G1Equation : ∀ x y : G1,
  (x ~{FreeOnQuiver G1}~> y) → (x ~{FreeOnQuiver G1}~> y) → Prop :=
  | G1_fg : G1Equation false true (tlist_singleton G1_f) (tlist_singleton G1_g).

Local Definition G1_normal (x y : G1) : option (x ~{FreeOnQuiver G1}~> y).
Proof.
  destruct x, y; try exact (Some tnil);
    try exact (Some (tlist_singleton G1_g)); exact None.
Defined.

Theorem G1_reachability : PresentsReachability G1 G1Equation.
Proof.
  apply (normal_paths_present_reachability G1 G1Equation G1_normal).
  - intros []; apply cc_refl.
  - intros x y z e; destruct e, z; try exact I; try apply cc_refl.
    apply presented_relations_hold; exact G1_fg.
Qed.

(** The printed G₂ (p. 86) has one dot and one loop. Identify the
    generating loop with the empty path. *)
Inductive G2PrintedEquation : ∀ x y : B138_loop,
  (x ~{FreeOnQuiver B138_loop}~> y) → (x ~{FreeOnQuiver B138_loop}~> y) → Prop :=
  | G2_printed_f_id : G2PrintedEquation tt tt
      (tlist_singleton (B:=@edges B138_loop) tt) tnil.

Theorem G2_printed_reachability :
  PresentsReachability B138_loop G2PrintedEquation.
Proof.
  apply (normal_paths_present_reachability B138_loop G2PrintedEquation
    (fun x y => match x, y with tt, tt => Some tnil end)).
  - intros []; apply cc_refl.
  - intros [] [] [] []; apply presented_relations_hold; exact G2_printed_f_id.
Qed.

(** Issue #803 describes G₂ with a second, isolated vertex. The same
    single equation suffices in this variant. *)
Inductive G2Edge : bool → bool → Set := G2_f : G2Edge true true.
Definition G2 : Quiver := Build_Quiver_Standard_Eq bool G2Edge.

Inductive G2Equation : ∀ x y : G2,
  (x ~{FreeOnQuiver G2}~> y) → (x ~{FreeOnQuiver G2}~> y) → Prop :=
  | G2_f_id : G2Equation true true (tlist_singleton G2_f) tnil.

Local Definition G2_normal (x y : G2) : option (x ~{FreeOnQuiver G2}~> y).
Proof. destruct x, y; try exact (Some tnil); exact None. Defined.

Theorem G2_isolated_reachability : PresentsReachability G2 G2Equation.
Proof.
  apply (normal_paths_present_reachability G2 G2Equation G2_normal).
  - intros []; apply cc_refl.
  - intros x y z e; destruct e, z; try exact I.
    apply presented_relations_hold; exact G2_f_id.
Qed.

(** G₃: the square of Instance/Square.v. Its [Sq_k] is the book's i;
    [SquareEqns] imposes h ∘ f ≈ i ∘ g. *)
Theorem G3_reachability : PresentsReachability SquareQuiver (fe_rel SquareEqns).
Proof. apply reachability_presentation; exact Square_Thin. Qed.

(** G₄: delete i, leaving no competing paths and no equations. *)
Inductive G4Edge : SquareNode → SquareNode → Set :=
  | G4_f : G4Edge Sq_A Sq_B
  | G4_g : G4Edge Sq_A Sq_C
  | G4_h : G4Edge Sq_B Sq_D.
Definition G4 : Quiver := Build_Quiver_Standard_Eq SquareNode G4Edge.

Local Definition G4_normal (x y : G4) : option (x ~{FreeOnQuiver G4}~> y).
Proof.
  destruct x, y; try exact (Some tnil);
    try exact (Some (tlist_singleton G4_f));
    try exact (Some (tlist_singleton G4_g));
    try exact (Some (tlist_singleton G4_h));
    try exact (Some (tcons _ G4_f (tlist_singleton G4_h))); exact None.
Defined.

Theorem G4_reachability : PresentsReachability G4 (fun _ _ _ _ => False).
Proof.
  apply (normal_paths_present_reachability G4 _ G4_normal).
  - intros []; apply cc_refl.
  - intros x y z e; destruct e, z; first [exact I | apply cc_refl].
Qed.

(** ** Exercise 3.22

    No description of loop powers is needed: the result holds for any
    category with a single object, whatever its endomorphisms. *)
Program Definition one_object_reflection_is_terminal
  (C : Category) (c : C) (only : ∀ x : C, c = x) :
  PreorderReflect C ≅[StrictCat] _1 := {|
  to := Erase (PreorderReflect C);
  from := @Diagonal (PreorderReflect C) _1 c
|}.
Next Obligation.
  exists (fun x => match x with ttt => eq_refl end).
  intros [] [] []; reflexivity.
Qed.
Next Obligation. exists only; intros; exact I. Qed.

Definition loop_reflection_is_terminal :
  PreorderReflect (FreeOnQuiver B138_loop) ≅[StrictCat] _1 :=
  one_object_reflection_is_terminal (FreeOnQuiver B138_loop) tt
    (fun x => match x with tt => eq_refl end).

Definition loop_reflection_is_terminal_Cat :
  PreorderReflect (FreeOnQuiver B138_loop) ≅[Cat] _1 :=
  let i := loop_reflection_is_terminal in
  @Build_Isomorphism Cat _ _ (to i) (from i)
    (strict_equiv_implies_fun_equiv _ _ (iso_to_from i))
    (strict_equiv_implies_fun_equiv _ _ (iso_from_to i)).

(** ** Remark 3.23

    [HomRel] is Prop-valued. The generated congruences used by
    [PresentedQuiver] live in [HomRelT], so prove both versions. *)
Section Interval.
Context (G : Quiver).
Local Abbreviation C := (FreeOnQuiver G).

Theorem congruence_intervalT (R : HomRelT C) (H : @HomCongruence C R) :
  (∀ x y (p q : x ~{C}~> y), p ≈ q → R x y p q) ∧
  (∀ x y (p q : x ~{C}~> y), R x y p q → TotalRel C x y p q).
Proof. split; [exact (@cong_incl C R H) | intros; exact I]. Qed.

Corollary congruence_interval (R : HomRel C) (H : @HomCongruence C R) :
  (∀ x y (p q : x ~{C}~> y), p ≈ q → R x y p q) ∧
  (∀ x y (p q : x ~{C}~> y), R x y p q → TotalRel C x y p q).
Proof. exact (congruence_intervalT R H). Qed.

Corollary presentation_interval (R : PathRel G) :
  (∀ x y (p q : x ~{C}~> y), p ≈ q → CongClosure R x y p q) ∧
  (∀ x y (p q : x ~{C}~> y), CongClosure R x y p q → TotalRel C x y p q).
Proof. exact (congruence_intervalT (CongClosure R) (CongClosure_Congruence R)). Qed.
End Interval.
