Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Theory.Kan.Extension.
Require Import Category.Functor.Hom.
Require Import Category.Instance.Discrete.
Require Import Category.Instance.Two.
Require Import Category.Instance.Two.Predicates.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Powerset.
Require Import Category.Instance.Powerset.Quantifier.
Require Import Category.Instance.Sets.Kan.
Require Import Category.Instance.Sets.Kan.SubsetKan.
Require Import Category.Instance.Sets.Kan.RepresentableLan.
Require Import Category.Instance.Sets.Kan.DiscreteObstruction.

(** #592: the fibre over false contains a member and a nonmember, and
    the fibre over true is empty. No classical decisions in this test. *)
Definition collapse (_ : bool) := false.
Section Images.
Universe o.
Constraint Set < o.
Local Abbreviation B := (DiscreteCat@{o Set Set} bool).
Local Abbreviation K := (@DiscreteCat_Functor bool B collapse).
Definition table : B ⟶ _2 :=
  @DiscreteCat_Functor bool _2 (fun b => if b then TwoY else TwoX).
Local Abbreviation image := (Powerset_Prop_image (kan_set_map collapse) (two_truth_set table)).
Local Abbreviation dual := (Powerset_Prop_dual (kan_set_map collapse) (two_truth_set table)).

Definition decide_image (b : bool) : {image b} + {~ image b}.
Proof.
  destruct b.
  - right; intro h; apply h; intros [x [_ e]]; discriminate e.
  - left; apply Powerset_squash_intro; exists true; split; reflexivity.
Defined.
Definition decide_dual (b : bool) : {dual b} + {~ dual b}.
Proof.
  destruct b.
  - left; intros x e; discriminate e.
  - right; intro h; discriminate (h false eq_refl).
Defined.
Local Abbreviation L := (@LocalLan _ _ K _2 table (two_direct_image_lan collapse table decide_image)).
Local Abbreviation R := (@LocalRan _ _ K _2 table (two_dual_image_ran collapse table decide_dual)).
Example mixed_fibre : (L false = TwoY) /\ (R false = TwoX).
Proof. split; reflexivity. Qed.
Example empty_fibre : (L true = TwoX) /\ (R true = TwoY).
Proof. split; reflexivity. Qed.
Example image_truth : two_truth_set L ≈ image := two_lan_is_direct_image collapse table decide_image.
Example dual_truth : two_truth_set R ≈ dual := two_ran_is_dual_image collapse table decide_dual.
End Images.

(** The same missing point, but now the codomain is discrete. *)
Section Missing.
Local Abbreviation B := (DiscreteCat bool).
Local Abbreviation K := (@DiscreteCat_Functor bool B collapse).
Lemma miss : ∀ m, collapse m <> true.
Proof. discriminate. Qed.
Definition at_true (b : bool) : {b = true} + {b <> true}.
Proof. decide equality. Defined.
Lemma distinct : false <> true.
Proof. discriminate. Qed.
Example no_lan : LocalLeftKan K K → False :=
  discrete_left_kan_missing_point collapse K true miss at_true false true distinct.
Example no_ran : LocalRightKan K K → False :=
  discrete_right_kan_missing_point collapse K true miss at_true false true distinct.
End Missing.

(** Preserve a nonidentity arrow under the unit, and evaluate the
    Yoneda filler on an arrow other than the identity. *)
Local Abbreviation C := (_2@{Set Set}).
Example representable_unit :
  transform[@lan_transform _ _ Id[C] Sets _ (covariant_representable_lan Id[C] TwoX)] TwoY TwoXY
    ≈ (TwoXY : TwoX ~{C}~> TwoY).
Proof. change ((TwoXY : TwoX ~{C}~> TwoY) ≈ (TwoXY : TwoX ~{C}~> TwoY)); reflexivity. Qed.
Local Abbreviation P := (@Curried_Hom C TwoX : C ⟶ Sets).
Example filler_on_arrow :
  transform[from (@point_kan_fillers C TwoX P) (@id C TwoX)] TwoY TwoXY ≈ (TwoXY : TwoX ~{C}~> TwoY).
Proof. change ((TwoXY : TwoX ~{C}~> TwoY) ≈ (TwoXY : TwoX ~{C}~> TwoY)); reflexivity. Qed.
Check (lan_covariant_representables Id[C] (sets_left_kan Id[C])).
Check (@point_lan_mediator_is_yoneda C TwoX P).
Check (@point_lan_mediator_at_element C TwoX P (@id C TwoX)).
Check (two_table_roundtrip bool table (two_truth_set_decidable bool table)).
Check (two_powerset_equivalence bool).
