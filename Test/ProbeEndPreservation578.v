Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Construction.Product.
Require Import Category.Construction.Opposite.
Require Import Category.Functor.Diagonal.
Require Import Category.Functor.Opposite.
Require Import Category.Functor.Hom.Limit.
Require Import Category.Instance.One.
Require Import Category.Instance.Two.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.End.
Require Import Category.Instance.Sets.Coend.
Require Import Category.Structure.Wedge.
Require Import Category.Structure.End.
Require Import Category.Structure.Coend.
Require Import Category.Structure.End.Preservation.

(** Every wedge in the terminal category lifts through the identity,
    and every such lift is universal. *)
Section Terminal.
Context {C : Category} (S : C^op ∏ C ⟶ _1).

Definition one_wedge : Wedge S.
Proof.
  refine (@Build_Wedge _ _ S ttt (fun c => ttt) _).
  intros; reflexivity.
Defined.

Definition one_lift (V : Wedge (Id ◯ S)) : WedgeLift S Id V.
Proof.
  unshelve refine (Build_WedgeLift S Id V one_wedge _ _).
  - destruct V as [[] l e]; reflexivity.
  - intros c; destruct V as [[] l e]; simpl; destruct (l c); reflexivity.
Defined.

Definition one_creates : CreatesEnd S Id.
Proof.
  refine (Build_CreatesEnd S Id one_lift _ _).
  - intros V W; refine (Build_Unique _ _ _ ttt _ _).
    + intro c; destruct W as [w l e]; simpl; destruct (l c); reflexivity.
    + intros [] h; reflexivity.
  - intros V L; unshelve eexists.
    + destruct L as [[[] l e] p h]; reflexivity.
    + intro c; destruct L as [[[] l e] p h]; simpl; destruct (l c); reflexivity.
Defined.
End Terminal.

(** The every-wedge clause is essential: the identity of the walking
    arrow cannot lift the wedge at X over the constant Y diagram to
    an end. Such an end would require a mediator Y → X. *)
Section NotCreated.
Local Abbreviation S := (@Diagonal _2 (_1^op ∏ _1) TwoY).
Definition low_wedge : Wedge (Id ◯ S).
Proof. refine (@Build_Wedge _1 _2 (Id ◯ S) TwoX (fun _ => TwoXY) _); intros; apply Two_thin. Defined.
Definition high_wedge : Wedge S.
Proof. refine (@Build_Wedge _1 _2 S TwoY (fun _ => TwoIdY) _); intros; apply Two_thin. Defined.
Lemma not_created : CreatesEnd S Id → False.
Proof.
  intro cr; pose (L := create_wedge S Id cr low_wedge).
  pose (f := unique_obj (created_is_end S Id cr low_wedge high_wedge)).
  pose proof (lifted_apex S Id low_wedge L) as p.
  change (Wedge_to_obj S (lifted_wedge S Id low_wedge L) = TwoX) in p.
  apply TwoHom_Y_X_absurd; rewrite <- p; exact f.
Qed.
End NotCreated.

Section HomLegs.
Universes o h d.
Constraint o < h.
Constraint h < d.
Context {C : Category@{o h h}} {X : Category@{d h h}} (S : C^op ∏ C ⟶ X) (x : X).
Example covariant (E : End S) (c : C) (u : x ~> Wedge_to_obj S (@end_wedge _ _ S E)) :
  `1 (to (hom_preserves_end S x E) u) c ≈ @wedge_map _ _ S (@end_wedge _ _ S E) c ∘ u :=
  hom_preserves_end_at S x E u c.
Example contravariant (E : Coend S) (c : C) (u : coend_obj E ~> x) :
  `1 (to (hom_coend_to_end S x E) u) c ≈ u ∘ @coend_inj _ _ S E c :=
  hom_coend_to_end_at S x E u c.
End HomLegs.

(** Read both comparisons on the constant Boolean diagram. The universal
    property of [Sets_End] is opaque; use the leg equations. *)
Local Abbreviation B := bool_setoid_object.
Local Abbreviation D := (@Diagonal Sets (_1^op ∏ _1) B).
Definition bool_family (b : bool) : end_family D.
Proof. refine (fun _ => b; _); intros; reflexivity. Defined.

Definition neg_family : B ~{Sets}~> Sets_End_obj D.
Proof.
  unshelve notypeclasses refine {| morphism := fun b => bool_family (negb b) |}.
  intros b b' e; change (b = b') in e; destruct e; reflexivity.
Defined.
Example postcompose_bool (b : bool) :
  `1 (to (hom_preserves_end D B (Sets_End D)) neg_family) ttt b ≈ negb b.
Proof. exact (hom_preserves_end_at D B (Sets_End D) neg_family ttt b). Qed.

Definition negate : B ~{Sets}~> B.
Proof.
  unshelve notypeclasses refine {| morphism := negb |}.
  intros b b' e; change (b = b') in e; destruct e; reflexivity.
Defined.
Lemma neg_cowedge : @Cowedge_cond _ _ D B (fun _ => negate).
Proof. intros x y f b; reflexivity. Qed.
Local Abbreviation descend := (coend_med (SetsCoend D) B (fun _ => negate) neg_cowedge).
Example precompose_bool (b : bool) :
  `1 (to (hom_coend_to_end D B (SetsCoend D)) descend) ttt b ≈ negb b.
Proof.
  etransitivity; [exact (hom_coend_to_end_at D B (SetsCoend D) descend ttt b)|].
  exact (coend_med_inj (SetsCoend D) B (fun _ => negate) neg_cowedge ttt b).
Qed.
