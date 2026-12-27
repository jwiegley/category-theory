Require Import Category.Lib.
Require Import Category.Lib.Setoid.Propositional.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Construction.Product.
Require Import Category.Construction.Comma.Special.
Require Import Category.Instance.Sets.
Require Import Category.Instance.CMon.
Require Import Category.Instance.Discrete.
Require Import Category.Instance.Proset.
Require Import Category.Instance.Proset.Order.
Require Import Category.Structure.Discrete.
Require Import Category.Structure.Thin.
Require Import Category.Structure.Monoidal.Strict.
Require Import Category.Structure.Monoidal.Symmetric.
Require Import Category.Structure.Monoidal.Preorder.
Require Import Category.Structure.Monoidal.Preorder.Thin.

(** * A commutative monoid as a discrete symmetric monoidal preorder

    Fong and Spivak, Seven Sketches, §2.2.1, Example 2.6 and Exercise 2.8
    (pp. 42–43); Riehl, Category Theory in Context, 2nd ed., §E.2,
    example (e) (p. 253). There are two distinctions to keep here:

    - A [CMonObject] satisfies the equations up to its carrier's [≈].
      Use that relation for arrows, not Leibniz equality of representatives.
      For an ordinary monoid the equality setoid gives exactly the strict
      object equations of Definition 2.2.
    - [Proset (discrete_PreOrder A)] identifies parallel equality proofs;
      [DiscreteCat A] compares them by equality. The tensor functor works
      on either without hypotheses. Coherence by thinness on the latter
      takes [Thin (DiscreteCat A)], i.e. uniqueness of equality proofs on
      [A], not a consequence of [DiscreteCat_Discrete]. *)

(** Exercise 2.8 (a). Discreteness suffices for *any* operation. *)
Lemma discrete_monotone {A : Type} (op : A -> A -> A) (x x' y y' : A) :
  discrete_rel A x x' -> discrete_rel A y y' ->
  discrete_rel A (op x y) (op x' y').
Proof. intros [] []; reflexivity. Defined.

(** Keep the hom universe general: inference here would minimize it to
    [Set], preventing use at the category of the thinness witness below. *)
Definition DiscreteCat_tensor@{o h} {A : Type@{o}} (op : A -> A -> A) :
  DiscreteCat@{o h h} A ∏ DiscreteCat@{o h h} A ⟶ DiscreteCat@{o h h} A.
Proof.
  refine (@Build_Functor (DiscreteCat A ∏ DiscreteCat A) (DiscreteCat A)
    (fun p => op (fst p) (snd p))
    (fun p q h => discrete_monotone op (fst p) (fst q) (snd p) (snd q)
                                      (fst h) (snd h)) _ _ _).
  - intros [x y] [z w] [f g] [f' g'] [H K]. cbn in H, K.
    destruct H, K. reflexivity.
  - intros [x y]. reflexivity.
  - intros [x y] [z w] [a b] [f g] [h k]. cbn in f, g, h, k.
    destruct f, g, h, k. reflexivity.
Defined.

Section SetoidMonoid.
  Context (M : CMonObject).
  Local Abbreviation A := (carrier (cmon_setoid M)).
  Local Abbreviation C := (DiscreteSetoidCat (is_setoid (cmon_setoid M))).

  (** On the discrete category of the setoid, monotonicity is precisely
      respectfulness. The laws and their converses are actual arrows. *)
  Definition CMon_discrete_data : ThinSymTensorData C := {|
    tst_tensor := {|
      ttd_unit := (cmon_zero M : obj[C]);
      ttd_tensor := cmon_plus M;
      ttd_map := fun x x' y y' f g => cmon_plus_respects M x x' f y y' g;
      ttd_left_to := cmon_plus_zero_l M;
      ttd_left_from := fun x => symmetry (cmon_plus_zero_l M x);
      ttd_right_to := cmon_plus_zero_r M;
      ttd_right_from := fun x => symmetry (cmon_plus_zero_r M x);
      ttd_assoc_to := cmon_plus_assoc M;
      ttd_assoc_from := fun x y z => symmetry (cmon_plus_assoc M x y z)
    |};
    tst_swap := cmon_plus_comm M
  |}.

  Definition CMon_discrete_symmetric : @SymmetricMonoidal C :=
    thin_symmetric_of_data (DiscreteSetoidCat_thin _) CMon_discrete_data.

  (** Exercise 2.8 (b)–(d). To conclude equalities of representatives
      from the setoid laws, we need the reverse of equality substitution. *)
  Context (reflects : forall x y : A, x ≈ y -> x = y).

  Lemma discrete_unit (x : A) :
    cmon_plus M (cmon_zero M) x = x /\ cmon_plus M x (cmon_zero M) = x.
  Proof using reflects.
    split; apply reflects; [apply cmon_plus_zero_l | apply cmon_plus_zero_r].
  Qed.

  Lemma discrete_assoc (x y z : A) :
    cmon_plus M (cmon_plus M x y) z = cmon_plus M x (cmon_plus M y z).
  Proof using reflects. apply reflects, cmon_plus_assoc. Qed.

  Lemma discrete_comm (x y : A) : cmon_plus M x y = cmon_plus M y x.
  Proof using reflects. apply reflects, cmon_plus_comm. Qed.

  Definition CMon_discrete_preorder : SymmetricMonoidalPreorder (discrete_PreOrder A) :=
    symmetric_monoidal_preorder (discrete_PreOrder A) (cmon_zero M) (cmon_plus M)
      (discrete_monotone (cmon_plus M))
      (fun x => proj1 (discrete_unit x)) (fun x => proj2 (discrete_unit x))
      discrete_assoc discrete_comm.
End SetoidMonoid.

(** Example 2.6 on a type, with just the ordinary algebraic laws.
    The right unit equation follows from the left one and commutativity. *)
Definition Discrete_SymmetricMonoidalPreorder {A : Type} (e : A) (op : A -> A -> A)
    (unit_l : forall x, op e x = x)
    (assoc : forall x y z, op (op x y) z = op x (op y z))
    (comm : forall x y, op x y = op y x) :
    SymmetricMonoidalPreorder (discrete_PreOrder A) :=
  CMon_discrete_preorder
    {| cmon_setoid := {| carrier := A; is_setoid := eq_Setoid A |};
       cmon_zero := e; cmon_plus := op;
       cmon_plus_respects := fun x x' f y y' g => discrete_monotone op x x' y y' f g;
       cmon_plus_assoc := assoc; cmon_plus_comm := comm;
       cmon_plus_zero_l := unit_l; cmon_prop := eq_PropEquiv A |}
    (fun _ _ h => h).

Lemma discrete_preorder_Discrete (A : Type) : Discrete (Proset (discrete_PreOrder A)).
Proof. intros x y f. exists f. apply (proset_thin (discrete_PreOrder A)). Qed.

(** Riehl's structure isomorphisms are transported identities. For the
    preorder, [smp_strict D] already supplies this for the unitors and
    associator of [smp_symmetric D]; the remaining map is the braiding.
    In both presentations its inverse is the braiding at [y,x]. *)
Section DiscreteCategory.
  Import EqNotations.
  Context {A : Type} (D : SymmetricMonoidalPreorder (discrete_PreOrder A)).

  Lemma discrete_preorder_braid_id (x y : A) :
    @braid _ (smp_symmetric D) x y ≈
      rew (smp_comm x y) in (@id (Proset (discrete_PreOrder A)) (smp_tensor x y)).
  Proof. apply (proset_thin (discrete_PreOrder A)). Qed.

  (** On [DiscreteCat] use the very same tensor functor as above. Only
      the proof that parallel composites agree uses thinness. *)
  Context (T : Thin (DiscreteCat A)).

  Definition DiscreteCat_Monoidal : @Monoidal (DiscreteCat A).
  Proof using D T.
    refine (@Build_Monoidal (DiscreteCat A) smp_unit (DiscreteCat_tensor smp_tensor)
      (fun x => thin_iso T (smp_unit_left x) (eq_sym (smp_unit_left x)))
      (fun x => thin_iso T (smp_unit_right x) (eq_sym (smp_unit_right x)))
      (fun x y z => thin_iso T (smp_assoc x y z) (eq_sym (smp_assoc x y z)))
      _ _ _ _ _ _ _ _); intros; apply T.
  Defined.

  Definition DiscreteCat_StrictMonoidal : @StrictMonoidal (DiscreteCat A).
  Proof using D T.
    refine {| strict_is_monoidal := DiscreteCat_Monoidal;
              strict_assoc_obj := smp_assoc;
              strict_unit_left_obj := smp_unit_left;
              strict_unit_right_obj := smp_unit_right |}; intros; apply T.
  Defined.

  Definition DiscreteCat_commutative : StrictTensorCommutative DiscreteCat_StrictMonoidal :=
    @Build_StrictTensorCommutative _ DiscreteCat_StrictMonoidal smp_comm.

  Definition DiscreteCat_SymmetricMonoidal : @SymmetricMonoidal (DiscreteCat A).
  Proof using D T.
    unshelve refine {| symmetric_is_braided :=
      {| braided_is_monoidal := DiscreteCat_Monoidal; braid := smp_comm |} |}.
    - intros x y f z w g; apply T.
    - intros; apply T.
    - intros; apply T.
    - intros; apply T.
  Defined.

  Lemma DiscreteCat_braid_id (x y : A) :
    @braid _ DiscreteCat_SymmetricMonoidal x y ≈
      rew (smp_comm x y) in (@id (DiscreteCat A) (smp_tensor x y)).
  Proof. apply T. Qed.
End DiscreteCategory.
