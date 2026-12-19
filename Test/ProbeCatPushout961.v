Require Import Stdlib.ZArith.ZArith.
Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Structure.Cone.
Require Import Category.Structure.Groupoid.
Require Import Category.Structure.Limit.Preservation.
Require Import Category.Structure.Limit.Initial.
Require Import Category.Structure.Initial.
Require Import Category.Structure.Terminal.
Require Import Category.Structure.Pushout.
Require Import Category.Construction.Opposite.
Require Import Category.Functor.Opposite.
Require Import Category.Construction.Deloop.
Require Import Category.Construction.Deloop.Functors.
Require Import Category.Construction.Quotient.
Require Import Category.Construction.Cone.Shape.
Require Import Category.Construction.Cone.Shape.Equivalence.
Require Import Category.Instance.Cat.
Require Import Category.Instance.Cat.Pushout.
Require Import Category.Instance.StrictCat.
Require Import Category.Instance.StrictCat.Pushout.
Require Import Category.Instance.One.
Require Import Category.Instance.Two.
Require Import Category.Instance.WalkingIso.

(* The no-go is about the real Cat relation, not propositional equality. *)
Example bn_maps_distinct : BN_zero ≈ BN_parity → False := BN_zero_not_parity.
Example bz_maps_distinct : BZ_zero ≈ BZ_parity → False := BZ_zero_not_parity.
Example cat_pushouts_impossible : HasPushouts Cat → False := Cat_not_HasPushouts.
Check @BN_not_Cat_pushout.
Check @BZ_not_WI_Cat_pushout.
Check @BN_strict_ump_dec.
Definition bn_decidable_objects : ObjDecEq (Deloop Nat_Plus).
Proof. intros [] []; left; reflexivity. Defined.
Check (BN_strict_ump_dec bn_point bn_arrow bn_cocone_commutes_strict bn_decidable_objects).
Example two_endpoints_distinct : TwoX ≠ TwoY.
Proof. discriminate. Qed.

(* The cone has a genuinely nonidentity leg, namely 0 → 1 in the walking
   arrow.  The cocone has the same nonidentity arrow as its first leg. *)
Definition two_cone_legs (j : _2) : TwoX ~{_2}~> j :=
  match j with TwoX => TwoIdX | TwoY => TwoXY end.
Definition two_identity_cone : Cone (Id[_2]).
Proof.
  refine (@Build_Cone _2 _2 Id TwoX _).
  refine (@Build_ACone _2 _2 TwoX Id two_cone_legs _).
  intros; apply Two_thin.
Defined.

Example cone_leg_is_nonidentity :
  @fmap _ _ (cone_extension two_identity_cone) None (Some TwoY) ttt ≈ TwoXY.
Proof. reflexivity. Qed.

Definition two_cocone_legs (j : _2) : j ~{_2}~> TwoY :=
  match j with TwoX => TwoXY | TwoY => TwoIdY end.
Definition two_identity_cocone : Cocone (Id[_2]).
Proof.
  unfold Cocone.
  refine (@Build_Cone (_2^op) (_2^op) (Id[_2]^op) TwoY _).
  refine (@Build_ACone (_2^op) (_2^op) TwoY (Id[_2]^op) two_cocone_legs _).
  intros; apply Two_thin.
Defined.

Example cocone_leg_is_nonidentity :
  @fmap _ _ (cocone_extension two_identity_cocone) (Some TwoX) None ttt ≈ TwoXY.
Proof. reflexivity. Qed.

(* Both comparisons are category isomorphisms, not merely object maps. *)
Check (augmented_comma_iso _2 _2).
Check (augmented_cocones_iso _2 _2).
Check (cone_extend_extract_strict (cone_extension two_identity_cone)).
Check (cocone_extend_extract_strict (cocone_extension two_identity_cocone)).

Example cone_comma_roundtrip_leg :
  @fmap _ _
    (comma_to_augmented _ _ (augmented_to_comma _ _ (cone_extension two_identity_cone)))
    None (Some TwoY) ttt ≈ TwoXY.
Proof. reflexivity. Qed.

Definition two_initial : @Initial _2.
Proof.
  refine (@Build_Terminal (_2^op) TwoX two_cone_legs _).
  intros; apply Two_thin.
Defined.
Definition two_terminal : @Terminal _2.
Proof.
  refine (@Build_Terminal _2 TwoY two_cocone_legs _).
  intros; apply Two_thin.
Defined.

Example inhabited_limit_diagram : LimitDiagram _2 _2 :=
  (Id[_2]; (@initial_cone _2 _2 two_initial Id;
            @initial_IsLimitCone _2 _2 two_initial Id)).
Example inhabited_colimit_diagram : ColimitDiagram _2 _2 :=
  (Id[_2]; (@terminal_cocone _2 _2 two_terminal Id;
            @terminal_IsColimitCocone _2 _2 two_terminal Id)).

(* Pin the walking-isomorphism span in the theorem type, rather than only
   checking that a short theorem name resolves. *)
Example bz_walking_span_refuted
  (P : @IsPushout Cat endpoint_shape _1 WalkingIso endpoint_collapse wi_endpoint_include)
  (I : pushout_apex P ≅[Cat] Deloop Int_Plus_Grp) : False :=
  BZ_not_WI_Cat_pushout endpoint_collapse wi_endpoint_include P I.

Example bz_cocone_forward : fmap[bz_walking_iso] iso_f ≈ 1%Z := bz_walking_generator.
Example bz_cocone_backward : fmap[bz_walking_iso] iso_g ≈ (-1)%Z := bz_walking_inverse.
Check bz_cocone_commutes_strict.
Check (initial_shape_cylinder_cocone _2).
Check (terminal_shape_cylinder_cocone _2).
Check (initial_cylinder_cross _2 TwoY).
Check (terminal_cylinder_cross _2 TwoX).
