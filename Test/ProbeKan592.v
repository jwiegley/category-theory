Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Theory.Kan.Extension.
Require Import Category.Functor.Hom.
Require Import Category.Functor.Opposite.
Require Import Category.Functor.Diagonal.
Require Import Category.Construction.Deloop.
Require Import Category.Construction.Opposite.
Require Import Category.Instance.One.
Require Import Category.Instance.Fun.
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

(** Definitional smoke tests in a thin category: preserve a nonidentity
    arrow under the unit, and evaluate the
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

(** A non-thin target prevents a constant-arrow implementation from
    satisfying both equations. Test the actual universal mediator. *)
Local Abbreviation BG := (Deloop Bool_Xor).
Local Abbreviation Q := (@Curried_Hom BG ttt : BG ⟶ Sets).
Local Abbreviation KB := (@Diagonal BG _1 ttt).
Local Abbreviation OH := (@Curried_Hom _1 ttt : _1 ⟶ Sets).
Local Abbreviation PL := (@point_representable_lan BG ttt).
Local Abbreviation alpha := (from (@point_kan_triangles BG ttt Q) (@id BG ttt)).
Local Abbreviation mediator := (unique_obj (@ump_lan _ _ KB Sets OH PL Q alpha)).
Example mediator_false : transform[mediator] ttt false ≈ false.
Proof.
  etransitivity; [exact (@point_lan_mediator_at_element BG ttt Q (@id BG ttt) ttt false)|].
  reflexivity.
Qed.
Example mediator_true : transform[mediator] ttt true ≈ true.
Proof.
  etransitivity; [exact (@point_lan_mediator_at_element BG ttt Q (@id BG ttt) ttt true)|].
  reflexivity.
Qed.
Example xor_arrows_distinct : ((false : ttt ~{BG}~> ttt) ≈ true) → False.
Proof. discriminate. Qed.
Local Abbreviation HA := (Curried_Hom BG : (BG^op)%category ⟶ [BG,Sets]).
Example global_comparison_type :
  @Isomorphism [ (BG^op)%category, [BG,Sets]]
    (@Lan _ _ _ _ (sets_left_kan Id[BG]) ◯ HA) (HA ◯ Id[BG]^op) :=
  lan_covariant_representables Id[BG] (sets_left_kan Id[BG]).

Example unit_false :
  transform[@lan_transform _ _ Id[BG] Sets _ (covariant_representable_lan Id[BG] ttt)] ttt false ≈ false.
Proof. reflexivity. Qed.
Example unit_true :
  transform[@lan_transform _ _ Id[BG] Sets _ (covariant_representable_lan Id[BG] ttt)] ttt true ≈ true.
Proof. reflexivity. Qed.

Local Abbreviation alpha_true := (from (@point_kan_triangles BG ttt Q) true).
Local Abbreviation mediator_true_element := (unique_obj (@ump_lan _ _ KB Sets OH PL Q alpha_true)).
Example mediator_true_element_false : transform[mediator_true_element] ttt false ≈ true.
Proof.
  etransitivity; [exact (@point_lan_mediator_at_element BG ttt Q true ttt false)|].
  reflexivity.
Qed.
Example mediator_true_element_true : transform[mediator_true_element] ttt true ≈ false.
Proof.
  etransitivity; [exact (@point_lan_mediator_at_element BG ttt Q true ttt true)|].
  reflexivity.
Qed.

Section UniformImages.
Universe o.
Constraint Set < o.
Local Abbreviation B := (DiscreteCat@{o Set Set} bool).
Local Abbreviation K := (@DiscreteCat_Functor bool B collapse).
Definition uniform (v : bool) : B ⟶ _2 :=
  @DiscreteCat_Functor bool _2 (fun _ => if v then TwoY else TwoX).
Local Abbreviation im v := (Powerset_Prop_image (kan_set_map collapse) (two_truth_set (uniform v))).
Local Abbreviation coim v := (Powerset_Prop_dual (kan_set_map collapse) (two_truth_set (uniform v))).
Definition uniform_image_dec (v b : bool) : {im v b} + {~ im v b}.
Proof.
  destruct v, b.
  - right; intro h; apply h; intros [x [_ e]]; discriminate e.
  - left; apply Powerset_squash_intro; exists true; split; reflexivity.
  - right; intro h; apply h; intros [x [hx _]]; discriminate hx.
  - right; intro h; apply h; intros [x [hx _]]; discriminate hx.
Defined.
Definition uniform_dual_dec (v b : bool) : {coim v b} + {~ coim v b}.
Proof.
  destruct v, b.
  - left; intros x e; discriminate e.
  - left; intros x e; reflexivity.
  - left; intros x e; discriminate e.
  - right; intro h; discriminate (h false eq_refl).
Defined.
Local Abbreviation Lan v := (@LocalLan _ _ K _2 (uniform v)
  (two_direct_image_lan collapse (uniform v) (uniform_image_dec v))).
Local Abbreviation Ran v := (@LocalRan _ _ K _2 (uniform v)
  (two_dual_image_ran collapse (uniform v) (uniform_dual_dec v))).
Example uniform_false_fibre : Lan false false = TwoX /\ Ran false false = TwoX.
Proof. split; reflexivity. Qed.
Example uniform_true_fibre : Lan true false = TwoY /\ Ran true false = TwoY.
Proof. split; reflexivity. Qed.
End UniformImages.
