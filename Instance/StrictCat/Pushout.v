Require Import Stdlib.ZArith.ZArith.
Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Shapes.
Require Import Category.Structure.Groupoid.
Require Import Category.Structure.Cocartesian.
Require Import Category.Construction.Deloop.
Require Import Category.Construction.Deloop.Functors.
Require Import Category.Construction.Quotient.
Require Import Category.Instance.StrictCat.
Require Import Category.Instance.Matr.FunExercises.
Require Import Category.Structure.Pushout.
Require Import Category.Structure.Pullback.
Require Import Category.Construction.Coproduct.
Require Import Category.Instance.One.
Require Import Category.Instance.Two.
Require Import Category.Instance.Cat.Pushout.
Require Import Category.Instance.Cat.
Require Import Category.Instance.Cat.Cocartesian.
Require Import Category.Instance.WalkingIso.

(** * The strict endpoint-span witness for Bℕ

    In [StrictCat], functors agree on objects by Leibniz equality and on maps
    after transport.  The walking arrow selects an endomorphism, so the
    existing [functor_of_endo]/[fmap_is_pow] API supplies the mediator.
    [BN_strict_generator_unique] needs no decidability: its object equality
    is supplied explicitly.  A cocone may supply different equality witnesses
    for the two endpoints; [BN_strict_ump_dec] uses [ObjDecEq] on the target
    only to identify those paths via [obj_uip].  It proves uniqueness among
    mediators to such targets, not an unconditional [IsPushout StrictCat]
    or a global [HasPushouts StrictCat].  Morphism comparisons use [≈]. *)

Section StrictEndomorphism.
Universe o.
Context {C : Category@{o Set Set}}.

Lemma endo_strict_round (F : Deloop Nat_Plus ⟶ C) :
  functor_of_endo (endo_of_functor F) ≈[StrictCat] F.
Proof.
  unshelve eexists.
  - intros []; reflexivity.
  - intros [] [] n; simpl; symmetry; apply fmap_is_pow.
Qed.

Lemma hom_cast_mat_pow {x y : C} (e : x = y) (a : x ~> x) (n : nat) :
  hom_cast e e (mat_pow a n) ≈ mat_pow (hom_cast e e a) n.
Proof. destruct e; reflexivity. Qed.

Theorem BN_strict_generator_unique (x : C) (a : x ~> x)
  (G : Deloop Nat_Plus ⟶ C) (e : G ttt = x)
  (H : hom_cast e e (endo_of_functor G) ≈ a) :
  G ≈[StrictCat] functor_of_endo a.
Proof.
  apply (strict_of_hom_cast G (functor_of_endo a)
    (fun z => match z with ttt => e end)).
  intros [] [] n; simpl.
  rewrite (fmap_is_pow G n).
  rewrite hom_cast_mat_pow.
  apply mat_pow_respects; exact H.
Qed.

Theorem BN_strict_generator_exists (x : C) (a : x ~> x) :
  { F : Deloop Nat_Plus ⟶ C &
    { e : F ttt = x &
      (hom_cast e e (endo_of_functor F) ≈ a) *
      (∀ (G : Deloop Nat_Plus ⟶ C) (e' : G ttt = x), hom_cast e' e' (endo_of_functor G) ≈ a → G ≈[StrictCat] F) } }.
Proof.
  exists (functor_of_endo a), eq_refl.
  split.
  - simpl; apply endo_of_functor_of_endo.
  - intros G e H; exact (BN_strict_generator_unique x a G e H).
Defined.
End StrictEndomorphism.

Definition bn_cocone_commutes_strict : bn_point ◯ endpoint_collapse ≈[StrictCat] bn_arrow ◯ endpoint_include.
Proof.
  unshelve eapply (strict_of_hom_cast _ _ _ _).
  - intros [x|x]; destruct x; reflexivity.
  - intros [x|x] [y|y] f; destruct x,y; simpl in *; try contradiction; destruct f; reflexivity.
Defined.

Section StrictMediator.
Universe o.
Context {C : Category@{o Set Set}} (q1 : _1 ⟶ C) (q2 : _2 ⟶ C)
  (e : q1 ◯ endpoint_collapse ≈[StrictCat] q2 ◯ endpoint_include).
Local Definition anchor := q1 ttt.
Local Definition left_eq : anchor = q2 TwoX := `1 e (Datatypes.inl ttt).
Local Definition right_eq : anchor = q2 TwoY := `1 e (Datatypes.inr ttt).
Local Definition gen : anchor ~> anchor := hom_cast (eq_sym left_eq) (eq_sym right_eq) (fmap[q2] TwoXY).
Definition BN_strict_mediator : Deloop Nat_Plus ⟶ C := functor_of_endo gen.

Lemma BN_strict_mediator_left : BN_strict_mediator ◯ bn_point ≈[StrictCat] q1.
Proof.
  unshelve eapply (strict_of_hom_cast _ _ _ _).
  - intros []; reflexivity.
  - intros [] [] []; simpl; symmetry; exact (@fmap_id _ _ q1 ttt).
Qed.

Lemma BN_strict_mediator_right : BN_strict_mediator ◯ bn_arrow ≈[StrictCat] q2.
Proof.
  unshelve eapply (strict_of_hom_cast _ _ _ _).
  - intros []; [exact left_eq | exact right_eq].
  - intros x y f; destruct f; simpl.
    + rewrite hom_cast_id; symmetry; exact (@fmap_id _ _ q2 TwoX).
    + rewrite hom_cast_id; symmetry; exact (@fmap_id _ _ q2 TwoY).
    + rewrite id_right; unfold gen; rewrite hom_cast_roundtrip; reflexivity.
Qed.

Lemma hom_cast_twice {w x y z w' x' : C}
  (p : w = w') (q : x = x') (r : w' = y) (t : x' = z) (k : w ~> x) :
  hom_cast r t (hom_cast p q k) ≈ hom_cast (eq_trans p r) (eq_trans q t) k.
Proof. destruct p,q,r,t; reflexivity. Qed.

Lemma BN_strict_mediator_unique_dec (HC : ObjDecEq C)
  (G : Deloop Nat_Plus ⟶ C)
  (L : G ◯ bn_point ≈[StrictCat] q1)
  (R : G ◯ bn_arrow ≈[StrictCat] q2) :
  BN_strict_mediator ≈[StrictCat] G.
Proof.
  pose proof (hom_cast_of_strict _ _ L) as HL.
  pose proof (hom_cast_of_strict _ _ R) as HR.
  destruct HL as [l _]; destruct HR as [r Hmor].
  specialize (Hmor TwoX TwoY TwoXY); simpl in Hmor.
  symmetry; apply (BN_strict_generator_unique anchor gen G (l ttt)).
  transitivity (hom_cast (eq_sym left_eq) (eq_sym right_eq)
    (hom_cast (r TwoX) (r TwoY) (endo_of_functor G))).
  - rewrite hom_cast_twice.
    rewrite (@obj_uip C HC _ _ (eq_trans (r TwoX) (eq_sym left_eq)) (l ttt)).
    rewrite (@obj_uip C HC _ _ (eq_trans (r TwoY) (eq_sym right_eq)) (l ttt)).
    reflexivity.
  - unfold gen; apply hom_cast_respects; exact Hmor.
Qed.


Definition BN_strict_ump_dec (HC : ObjDecEq C) :
  @Unique (Deloop Nat_Plus ⟶ C) (@Functor_StrictEq_Setoid (Deloop Nat_Plus) C)
    (fun G => (G ◯ bn_point ≈[StrictCat] q1) * (G ◯ bn_arrow ≈[StrictCat] q2)) :=
  @Build_Unique (Deloop Nat_Plus ⟶ C) (@Functor_StrictEq_Setoid (Deloop Nat_Plus) C)
    (fun G => (G ◯ bn_point ≈[StrictCat] q1) * (G ◯ bn_arrow ≈[StrictCat] q2)) BN_strict_mediator
    (BN_strict_mediator_left, BN_strict_mediator_right)
    (fun G H => BN_strict_mediator_unique_dec HC G (fst H) (snd H)).

End StrictMediator.

(** ** The walking-isomorphism cocone for Bℤ

    The forward generator is 1 and its inverse is -1.  The existing
    walking-isomorphism functor supplies their equations.  This constructs
    the cocone at strict equality, not its universal property. *)

Definition wi_endpoint_include : endpoint_shape ⟶ WalkingIso :=
  @merge Cat Cat_Cocartesian WalkingIso _1 _1
    (@Point WalkingIso WI_A) (@Point WalkingIso WI_B).
Definition bz_point : _1 ⟶ Deloop Int_Plus_Grp := @Point (Deloop Int_Plus_Grp) ttt.
Definition bz_generator_iso : ttt ≅[Deloop Int_Plus_Grp] ttt :=
  Deloop_group_iso Int_Plus_Grp ttt ttt 1%Z.
Definition bz_walking_iso : WalkingIso ⟶ Deloop Int_Plus_Grp :=
  WalkingIsoFunctor bz_generator_iso.

Lemma bz_walking_generator : fmap[bz_walking_iso] iso_f ≈ 1%Z.
Proof. apply WalkingIsoFunctor_f. Qed.
Lemma bz_walking_inverse : fmap[bz_walking_iso] iso_g ≈ (-1)%Z.
Proof. apply WalkingIsoFunctor_g. Qed.

Definition bz_cocone_commutes_strict :
  bz_point ◯ endpoint_collapse ≈[StrictCat] bz_walking_iso ◯ wi_endpoint_include.
Proof.
  unshelve eapply (strict_of_hom_cast _ _ _ _).
  - intros [x|x]; destruct x; reflexivity.
  - intros [x|x] [y|y] f; destruct x,y; simpl in *; try contradiction; destruct f; simpl.
    + reflexivity.
    + reflexivity.
Defined.
