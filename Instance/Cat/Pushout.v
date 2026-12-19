Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.ZArith.ZArith.
Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Morphisms.
Require Import Category.Theory.Shapes.
Require Import Category.Structure.Groupoid.
Require Import Category.Structure.Pushout.
Require Import Category.Structure.Cocartesian.
Require Import Category.Construction.Deloop.
Require Import Category.Construction.Deloop.Transform.
Require Import Category.Construction.Deloop.Functors.
Require Import Category.Instance.Cat.
Require Import Category.Instance.Cat.Cocartesian.
Require Import Category.Construction.Coproduct.
Require Import Category.Instance.One.
Require Import Category.Instance.Two.
Require Import Category.Instance.WalkingIso.

(** * Pushout obstruction for the natural-isomorphism category Cat

    Riehl, Category Theory in Context, Example 3.6.8 and Exercise 3.6.vi
    (https://emilyriehl.github.io/files/context.pdf), use ordinary Cat, whose
    arrows are functors identified by equality.  This library's [Cat] instead
    identifies functors up to natural isomorphism.  The distinction is not
    cosmetic: the requested endpoint span has NO pushout in that hom-setoid.

    The zero and parity maps from Bℕ to B(C₂) are not naturally isomorphic,
    but their restrictions along any maps out of 1 and 2 are.  A hypothetical
    pushout would have an endomorphism whose image under a mediator to Bℕ is
    1: its two connecting isomorphisms map to 0, the only isomorphism in Bℕ.
    Postcomposing the mediator with zero and parity contradicts uniqueness.
    [Cat_not_HasPushouts] is the resulting theorem at hom universe [Set]; it
    does not assert nonexistence for every possible universe instance.

    The corresponding Bℤ claim in Riehl uses the walking isomorphism, not 2.
    [BZ_not_WI_Cat_pushout] rules it out even up to isomorphism in this Cat,
    for spans with left object [1], right object [WalkingIso], and source
    [A : Category@{Set Set Set}].  This does not itself prove that that
    second span has no pushout with some other apex.  The
    constructions use the existing deloopings and walking isomorphism; no
    quotient of object types, choice, or additional axiom is assumed. *)

Definition nat_zero_hom : MonHom Nat_Plus Bool_Xor.
Proof.
  refine (@Build_MonHom Nat_Plus Bool_Xor (fun _ => false) _ _ _).
  - reflexivity.
  - intros x y; reflexivity.
Defined.

Definition nat_parity_hom : MonHom Nat_Plus Bool_Xor.
Proof.
  refine (@Build_MonHom Nat_Plus Bool_Xor Nat.odd _ _ _).
  - reflexivity.
  - intros x y; apply Nat.odd_add.
Defined.

Definition BN_zero : Deloop Nat_Plus ⟶ Deloop Bool_Xor_Grp := Deloop_map nat_zero_hom.
Definition BN_parity : Deloop Nat_Plus ⟶ Deloop Bool_Xor_Grp := Deloop_map nat_parity_hom.

Theorem BN_zero_not_parity : (BN_zero ≈ BN_parity) → False.
Proof.
  intro e; pose proof (fun_equiv_to_fmap e ttt ttt 1%nat) as H.
  change (xorb (to (`1 e ttt)) false = xorb true (to (`1 e ttt))) in H.
  destruct (to (`1 e ttt)); discriminate.
Qed.

Definition two_bool_component (F G : _2 ⟶ Deloop Bool_Xor_Grp) (x : _2) : F x ≅ G x.
Proof.
  destruct (F x), (G x).
  apply (@giso (Deloop Bool_Xor_Grp) (Deloop_IsGroupoid Bool_Xor_Grp) ttt ttt).
  destruct x as [|].
  - exact false.
  - exact (xorb (fmap[G] TwoXY) (fmap[F] TwoXY)).
Defined.

Definition two_bool_equiv (F G : _2 ⟶ Deloop Bool_Xor_Grp) : F ≈ G.
Proof.
  exists (two_bool_component F G).
  intros x y f; destruct f; unfold two_bool_component in *.
  - pose proof (@fmap_id _ _ F TwoX) as HF.
    pose proof (@fmap_id _ _ G TwoX) as HG.
    destruct (F TwoX), (G TwoX); simpl in *; rewrite HF, HG; reflexivity.
  - pose proof (@fmap_id _ _ F TwoY) as HF.
    pose proof (@fmap_id _ _ G TwoY) as HG.
    destruct (F TwoX), (F TwoY), (G TwoX), (G TwoY); simpl in *.
    rewrite HF, HG; destruct (fmap[F] TwoXY), (fmap[G] TwoXY); reflexivity.
  - destruct (F TwoX), (F TwoY), (G TwoX), (G TwoY); simpl in *.
    destruct (fmap[F] TwoXY), (fmap[G] TwoXY); reflexivity.
Defined.

Definition one_bool_component (F G : _1 ⟶ Deloop Bool_Xor_Grp) (x : _1) : F x ≅ G x.
Proof.
  destruct (F x), (G x).
  exact (@giso (Deloop Bool_Xor_Grp) (Deloop_IsGroupoid Bool_Xor_Grp) ttt ttt false).
Defined.
Definition one_bool_equiv (F G : _1 ⟶ Deloop Bool_Xor_Grp) : F ≈ G.
Proof.
  exists (one_bool_component F G).
  intros [] [] []; unfold one_bool_component.
  pose proof (@fmap_id _ _ F ttt) as HF.
  pose proof (@fmap_id _ _ G ttt) as HG.
  destruct (F ttt), (G ttt); simpl in *; rewrite HF, HG; reflexivity.
Defined.

Theorem distinguishable_not_Cat_pushout {B : Category}
  (F G : B ⟶ Deloop Bool_Xor_Grp) (different : F ≈ G → False)
  {A : Category} (f : A ⟶ _1) (g : A ⟶ _2)
  (P : @IsPushout Cat A _1 _2 f g) (iso : pushout_apex P ≅[Cat] B) : False.
Proof.
  apply different.
  apply (@epic Cat (pushout_apex P) B (to iso) (iso_to_epic iso) (Deloop Bool_Xor_Grp) F G).
  assert (E1 : (F ◯ to iso) ◯ pushout_in1 P ≈ (G ◯ to iso) ◯ pushout_in1 P).
  { apply one_bool_equiv. }
  assert (E2 : (F ◯ to iso) ◯ pushout_in2 P ≈ (G ◯ to iso) ◯ pushout_in2 P).
  { apply two_bool_equiv. }
  assert (Hcomm : ((F ◯ to iso) ◯ pushout_in1 P) ◯ f ≈ ((F ◯ to iso) ◯ pushout_in2 P) ◯ g).
  { rewrite <- !fun_equiv_comp_assoc, (pushout_commutes P); reflexivity. }
  eapply (pushout_med_eq P Hcomm (F ◯ to iso) (G ◯ to iso)).
  - reflexivity.
  - reflexivity.
  - symmetry; exact E1.
  - symmetry; exact E2.
Qed.

Theorem BN_not_Cat_pushout {A : Category} (f : A ⟶ _1) (g : A ⟶ _2)
  (P : @IsPushout Cat A _1 _2 f g) (iso : pushout_apex P ≅[Cat] Deloop Nat_Plus) : False.
Proof. exact (distinguishable_not_Cat_pushout BN_zero BN_parity BN_zero_not_parity f g P iso). Qed.

Definition z_zero_hom : MonHom Int_Plus Bool_Xor.
Proof.
  refine (@Build_MonHom Int_Plus Bool_Xor (fun _ => false) _ _ _).
  - reflexivity.
  - intros x y; reflexivity.
Defined.
Definition z_parity_hom : MonHom Int_Plus Bool_Xor.
Proof.
  refine (@Build_MonHom Int_Plus Bool_Xor Z.odd _ _ _).
  - reflexivity.
  - intros x y; apply Z.odd_add.
Defined.
Definition BZ_zero : Deloop Int_Plus_Grp ⟶ Deloop Bool_Xor_Grp := Deloop_map z_zero_hom.
Definition BZ_parity : Deloop Int_Plus_Grp ⟶ Deloop Bool_Xor_Grp := Deloop_map z_parity_hom.
Theorem BZ_zero_not_parity : (BZ_zero ≈ BZ_parity) → False.
Proof.
  intro e; pose proof (fun_equiv_to_fmap e ttt ttt 1%Z) as H.
  change (xorb (to (`1 e ttt)) false = xorb true (to (`1 e ttt))) in H.
  destruct (to (`1 e ttt)); discriminate.
Qed.
Theorem BZ_not_Cat_pushout {A : Category} (f : A ⟶ _1) (g : A ⟶ _2)
  (P : @IsPushout Cat A _1 _2 f g) (iso : pushout_apex P ≅[Cat] Deloop Int_Plus_Grp) : False.
Proof. exact (distinguishable_not_Cat_pushout BZ_zero BZ_parity BZ_zero_not_parity f g P iso). Qed.

Definition endpoint_shape : Category := _1 ∐ _1.
Definition endpoint_collapse : endpoint_shape ⟶ _1 := Erase endpoint_shape.
Definition endpoint_include : endpoint_shape ⟶ _2 :=
  @merge Cat Cat_Cocartesian _2 _1 _1 (@Point _2 TwoX) (@Point _2 TwoY).
Definition bn_point : _1 ⟶ Deloop Nat_Plus := @Point (Deloop Nat_Plus) ttt.
Definition bn_arrow : _2 ⟶ Deloop Nat_Plus := @Walk (Deloop Nat_Plus) ttt ttt 1%nat.

Definition bn_cocone_commutes : bn_point ◯ endpoint_collapse ≈ bn_arrow ◯ endpoint_include.
Proof.
  unshelve eexists.
  - intros [x|x]; destruct x; exact (@iso_id (Deloop Nat_Plus) ttt).
  - intros [x|x] [y|y] f; destruct x, y; simpl in *; try contradiction; destruct f; reflexivity.
Defined.

Lemma bn_iso_zero {x y : Deloop Nat_Plus} (i : x ≅ y) : to i ≈[Deloop Nat_Plus] 0%nat.
Proof.
  destruct x, y.
  apply deloop_nat_iso_is_zero.
  exact (@Build_IsIsomorphism (Deloop Nat_Plus) ttt ttt (to i) (from i)
    (iso_to_from i) (iso_from_to i)).
Qed.

Lemma bn_arrow_equiv_reads_one (v : _2 ⟶ Deloop Nat_Plus) (e : v ≈ bn_arrow) :
  fmap[v] TwoXY ≈[Deloop Nat_Plus] 1%nat.
Proof.
  pose proof (fun_equiv_to_fmap e TwoX TwoY TwoXY) as H.
  change ((to (`1 e TwoY) + fmap[v] TwoXY = 1 + to (`1 e TwoX))%nat) in H.
  rewrite (bn_iso_zero (`1 e TwoY)), (bn_iso_zero (`1 e TwoX)) in H.
  simpl in H; exact H.
Qed.

Section NoPushout.
Context (P : @IsPushout Cat endpoint_shape _1 _2 endpoint_collapse endpoint_include).
Local Definition med : pushout_apex P ⟶ Deloop Nat_Plus := pushout_med P bn_cocone_commutes.
Local Definition pointP : pushout_apex P := pushout_in1 P ttt.
Local Definition connecting0 : pointP ≅ (pushout_in2 P) TwoX :=
  `1 (pushout_commutes P) (Datatypes.inl ttt).
Local Definition connecting1 : pointP ≅ (pushout_in2 P) TwoY :=
  `1 (pushout_commutes P) (Datatypes.inr ttt).
Local Definition loopP : pointP ~> pointP :=
  from connecting1 ∘ fmap[pushout_in2 P] TwoXY ∘ to connecting0.

Lemma med_loop_value : fmap[med] loopP ≈[Deloop Nat_Plus] 1%nat.
Proof.
  pose proof (bn_arrow_equiv_reads_one (med ◯ pushout_in2 P) (pushout_med_in2 P bn_cocone_commutes)) as H.
  pose proof (bn_iso_zero (@fobj_iso _ _ med _ _ (iso_sym connecting1))) as H1.
  pose proof (bn_iso_zero (@fobj_iso _ _ med _ _ connecting0)) as H0.
  change (fmap[med] (from connecting1) = 0%nat) in H1.
  change (fmap[med] (to connecting0) = 0%nat) in H0.
  change (fmap[med] (fmap[pushout_in2 P] TwoXY) = 1%nat) in H.
  change (fmap[med] loopP ≈[Deloop Nat_Plus] 1%nat).
  unfold loopP; rewrite !fmap_comp.
  change ((fmap[med] (from connecting1) + fmap[med] (fmap[pushout_in2 P] TwoXY) + fmap[med] (to connecting0))%nat = 1%nat).
  now rewrite H1, H, H0.
Qed.
Theorem endpoint_span_not_Cat_pushout : False.
Proof using P.
  assert (E1 : (BN_zero ◯ med) ◯ pushout_in1 P ≈ (BN_parity ◯ med) ◯ pushout_in1 P).
  { apply one_bool_equiv. }
  assert (E2 : (BN_zero ◯ med) ◯ pushout_in2 P ≈ (BN_parity ◯ med) ◯ pushout_in2 P).
  { apply two_bool_equiv. }
  assert (Hcomm : ((BN_zero ◯ med) ◯ pushout_in1 P) ◯ endpoint_collapse ≈
                  ((BN_zero ◯ med) ◯ pushout_in2 P) ◯ endpoint_include).
  { rewrite <- !fun_equiv_comp_assoc, (pushout_commutes P); reflexivity. }
  assert (E : BN_zero ◯ med ≈ BN_parity ◯ med).
  { eapply (pushout_med_eq P Hcomm (BN_zero ◯ med) (BN_parity ◯ med)); try reflexivity.
    - symmetry; exact E1.
    - symmetry; exact E2. }
  pose proof (fun_equiv_to_fmap E pointP pointP loopP) as H.
  change (xorb (to (`1 E pointP)) false = xorb (Nat.odd (fmap[med] loopP)) (to (`1 E pointP))) in H.
  rewrite med_loop_value in H; simpl in H.
  rewrite Bool.xorb_false_r in H.
  exact (Bool.no_fixpoint_negb _ (eq_sym H)).
Qed.

End NoPushout.

Theorem Cat_not_HasPushouts : HasPushouts Cat → False.
Proof.
  intro H.
  exact (endpoint_span_not_Cat_pushout (@pushout Cat H endpoint_shape _1 _2 endpoint_collapse endpoint_include)).
Qed.

Lemma wi_bool_inverse (F : WalkingIso ⟶ Deloop Bool_Xor_Grp) :
  fmap[F] iso_g ≈[Deloop Bool_Xor_Grp] fmap[F] iso_f.
Proof.
  pose proof (@functor_iso_to_from (Deloop Bool_Xor_Grp) F) as H.
  destruct (F WI_A), (F WI_B); simpl in *.
  destruct (fmap[F] iso_f), (fmap[F] iso_g); simpl in *; try discriminate; reflexivity.
Qed.

Definition wi_bool_component (F G : WalkingIso ⟶ Deloop Bool_Xor_Grp) (x : WalkingIso) : F x ≅ G x.
Proof.
  destruct (F x), (G x).
  apply (@giso (Deloop Bool_Xor_Grp) (Deloop_IsGroupoid Bool_Xor_Grp) ttt ttt).
  destruct x as [|].
  - exact false.
  - exact (xorb (fmap[G] iso_f) (fmap[F] iso_f)).
Defined.

Definition wi_bool_equiv (F G : WalkingIso ⟶ Deloop Bool_Xor_Grp) : F ≈ G.
Proof.
  exists (wi_bool_component F G).
  intros x y f.
  pose proof (@fmap_respects _ _ F x y f (wiso_arrow x y) (WalkingIso_Thin x y f (wiso_arrow x y))) as HF.
  pose proof (@fmap_respects _ _ G x y f (wiso_arrow x y) (WalkingIso_Thin x y f (wiso_arrow x y))) as HG.
  rewrite HF, HG; clear HF HG f.
  destruct x, y; unfold wi_bool_component.
  - pose proof (@fmap_id _ _ F WI_A) as HF; pose proof (@fmap_id _ _ G WI_A) as HG.
    destruct (F WI_A), (G WI_A); simpl in *; rewrite HF, HG; reflexivity.
  - destruct (F WI_A), (F WI_B), (G WI_A), (G WI_B); simpl in *.
    destruct (fmap[F] iso_f), (fmap[G] iso_f); reflexivity.
  - pose proof (wi_bool_inverse F) as HF; pose proof (wi_bool_inverse G) as HG.
    destruct (F WI_A), (F WI_B), (G WI_A), (G WI_B); simpl in *.
    rewrite HF, HG; destruct (fmap[F] iso_f), (fmap[G] iso_f); reflexivity.
  - pose proof (@fmap_id _ _ F WI_B) as HF; pose proof (@fmap_id _ _ G WI_B) as HG.
    destruct (F WI_A), (F WI_B), (G WI_A), (G WI_B); simpl in *.
    rewrite HF, HG; destruct (fmap[F] iso_f), (fmap[G] iso_f); reflexivity.
Defined.

Theorem distinguishable_not_WI_Cat_pushout {B : Category}
  (F G : B ⟶ Deloop Bool_Xor_Grp) (different : F ≈ G → False)
  {A : Category} (f : A ⟶ _1) (g : A ⟶ WalkingIso)
  (P : @IsPushout Cat A _1 WalkingIso f g) (iso : pushout_apex P ≅[Cat] B) : False.
Proof.
  apply different.
  apply (@epic Cat (pushout_apex P) B (to iso) (iso_to_epic iso) (Deloop Bool_Xor_Grp) F G).
  assert (E1 : (F ◯ to iso) ◯ pushout_in1 P ≈ (G ◯ to iso) ◯ pushout_in1 P) by apply one_bool_equiv.
  assert (E2 : (F ◯ to iso) ◯ pushout_in2 P ≈ (G ◯ to iso) ◯ pushout_in2 P) by apply wi_bool_equiv.
  assert (Hcomm : ((F ◯ to iso) ◯ pushout_in1 P) ◯ f ≈ ((F ◯ to iso) ◯ pushout_in2 P) ◯ g).
  { rewrite <- !fun_equiv_comp_assoc, (pushout_commutes P); reflexivity. }
  eapply (pushout_med_eq P Hcomm (F ◯ to iso) (G ◯ to iso)).
  - reflexivity.
  - reflexivity.
  - symmetry; exact E1.
  - symmetry; exact E2.
Qed.

Theorem BZ_not_WI_Cat_pushout {A : Category} (f : A ⟶ _1) (g : A ⟶ WalkingIso)
  (P : @IsPushout Cat A _1 WalkingIso f g) (iso : pushout_apex P ≅[Cat] Deloop Int_Plus_Grp) : False.
Proof. exact (distinguishable_not_WI_Cat_pushout BZ_zero BZ_parity BZ_zero_not_parity f g P iso). Qed.

Theorem BN_not_WI_Cat_pushout {A : Category} (f : A ⟶ _1) (g : A ⟶ WalkingIso)
  (P : @IsPushout Cat A _1 WalkingIso f g) (iso : pushout_apex P ≅[Cat] Deloop Nat_Plus) : False.
Proof. exact (distinguishable_not_WI_Cat_pushout BN_zero BN_parity BN_zero_not_parity f g P iso). Qed.
