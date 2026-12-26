Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Skeleton.
Require Import Category.Instance.Proset.
Require Import Category.Instance.Proset.Order.
Require Import Category.Instance.Proset.Limit.
Require Import Category.Structure.Terminal.
Require Import Category.Structure.Cartesian.
Require Import Category.Structure.Cartesian.Closed.
Require Import Category.Structure.Thin.Closed.
Require Import Category.Structure.Monoidal.Internal.Product.
Require Import Category.Structure.Monoidal.Preorder.Weak.
Require Import Category.Structure.Monoidal.Preorder.
Require Import Category.Structure.Monoidal.Preorder.Closed.
Require Import Category.Structure.Quantale.
Require Import Stdlib.Classes.RelationClasses.
Require Import Stdlib.Relations.Relation_Definitions.

(** * A quantale whose tensor computes meets

    Fong and Spivak, Seven Sketches, §7.2.1, Exercise 7.11 (p. 227).
    The three clauses say exactly that the unit and tensor are nullary
    and binary meets. They do not identify different choices of a meet
    by equality in a preorder. In particular, the converse has two
    readings: with #771's weak object laws, precisely the joins are
    missing; for #799's [Quantale] the meets must also have a strictly
    unital, associative and commutative presentation. Skeletality makes
    the given products such a presentation. *)
Record MeetTensor {A : Type} (R : relation A) (u : A) (t : A → A → A) : Prop := {
  meet_unit : ∀ v, R v u;
  meet_left : ∀ v w, R (t v w) v;
  meet_right : ∀ v w, R (t v w) w;
  meet_pair : ∀ x v w, R x v → R x w → R x (t v w)
}.
Arguments meet_unit {A R u t} _ _.
Arguments meet_left {A R u t} _ _ _.
Arguments meet_right {A R u t} _ _ _.
Arguments meet_pair {A R u t} _ _ _ _ _ _.

Section Meets.
  Context {A : Type} {R : relation A} {P : PreOrder R}.

  Definition StrictMeetTensor (D : SymmetricMonoidalPreorder P) : Prop :=
    MeetTensor R (@smp_unit _ _ P D) (@smp_tensor _ _ P D).

  Definition QuantaleMeet (Q : Quantale P) : Prop :=
    StrictMeetTensor (@q_monoidal _ _ P Q).

  (** Same order data with the equality laws weakened to mutual order.
      The residual still satisfies both directions of Definition 2.79. *)
  Record WeakMeetQuantale := {
    wm_monoidal : WeakSymmetricMonoidalPreorder P;
    wm_meet : MeetTensor R (weak_unit wm_monoidal) (weak_tensor wm_monoidal);
    wm_hom : A → A → A;
    wm_resid : ∀ a v w, R (weak_tensor wm_monoidal a v) w <-> R a (wm_hom v w);
    wm_joins : HasAllJoins R
  }.

  Definition weak_of_meet_quantale (Q : Quantale P) (M : QuantaleMeet Q) :
    WeakMeetQuantale := {|
      wm_monoidal := strict_to_weak (@q_monoidal _ _ P Q);
      wm_meet := M;
      wm_hom := @cmp_hom _ _ P _ (@q_closed _ _ P Q);
      wm_resid := @cmp_resid _ _ P _ (@q_closed _ _ P Q);
      wm_joins := @q_joins _ _ P Q
    |}.

  Definition meet_terminal {u t} (M : MeetTensor R u t) : @Terminal (Proset P) :=
    Proset_Terminal P u (meet_unit M).

  Definition meet_cartesian {u t} (M : MeetTensor R u t) : @Cartesian (Proset P) :=
    Proset_Cartesian P t (meet_left M) (meet_right M) (meet_pair M).

  Definition quantale_unit_is_top (Q : Quantale P) (M : QuantaleMeet Q) :
    IsGLB R (@empty_family A) (@smp_unit _ _ P (@q_monoidal _ _ P Q)) :=
    fst (greatest_iff_empty_glb R _) (meet_unit M).

  Definition quantale_tensor_is_meet (Q : Quantale P) (M : QuantaleMeet Q) (v w : A) :
    IsGLB R (pair_family v w) (@smp_tensor _ _ P (@q_monoidal _ _ P Q) v w) :=
    cartesian_product_IsGLB P (meet_cartesian M) v w.

  Definition weak_meet_cartesian_closed (W : WeakMeetQuantale) :
    @Terminal (Proset P) * {C : @Cartesian (Proset P) & @Closed (Proset P) C} :=
    (meet_terminal (wm_meet W),
     (meet_cartesian (wm_meet W);
      @thin_closed_of_transposition (Proset P) (meet_cartesian (wm_meet W))
        (proset_thin P) (wm_hom W)
        (fun a v w => proj1 (wm_resid W a v w))
        (fun a v w => proj2 (wm_resid W a v w)))).

  Definition quantale_meet_cartesian_closed (Q : Quantale P) (M : QuantaleMeet Q) :
    @Terminal (Proset P) * {C : @Cartesian (Proset P) & @Closed (Proset P) C} :=
    weak_meet_cartesian_closed (weak_of_meet_quantale Q M).

  (** Infinitary distributivity without strict object laws. Transpose
      the upper bounds, use leastness once, then transpose back. *)
  Definition weak_meet_preserves_join (W : WeakMeetQuantale) (v : A)
      {Ix : Type} (d : Ix → A) (m : A) (H : IsLUB R d m) :
    IsLUB R (fun i => weak_tensor (wm_monoidal W) (d i) v)
            (weak_tensor (wm_monoidal W) m v).
  Proof.
    split.
    - intro i. exact (weak_monotone (wm_monoidal W) (d i) m v v
                        (fst H i) (@PreOrder_Reflexive A R P v)).
    - intros n h. apply (proj2 (wm_resid W m v n)). apply (snd H).
      intro i. exact (proj1 (wm_resid W (d i) v n) (h i)).
  Defined.

  Context (T : @Terminal (Proset P)) (C : @Cartesian (Proset P))
          (E : @Closed (Proset P) C).

  Definition cartesian_meet_tensor :
    MeetTensor R (@terminal_obj _ T) (@product_obj _ C) := {|
      meet_unit := terminal_is_greatest P T;
      meet_left := @exl _ C;
      meet_right := @exr _ C;
      meet_pair := @fork _ C
    |}.

  Definition cartesian_resid (a v w : A) :
    R (@product_obj _ C a v) w <-> R a (@exponent_obj _ C E v w).
  Proof. split; [exact (@curry _ C E a v w) | exact (@uncurry _ C E a v w)]. Defined.

  Definition weak_meet_quantale_of_cartesian_closed (J : HasAllJoins R) :
    WeakMeetQuantale := {|
      wm_monoidal := weak_preorder_of_symmetric (@CC_SymmetricMonoidal _ C T);
      wm_meet := cartesian_meet_tensor;
      wm_hom := @exponent_obj _ C E;
      wm_resid := cartesian_resid;
      wm_joins := J
    |}.

  Definition weak_meet_quantale_iff_joins : WeakMeetQuantale ↔ HasAllJoins R :=
    (wm_joins, weak_meet_quantale_of_cartesian_closed).

  (** A strict presentation need not choose the original products. The
      two universal properties suffice to transport the residual. *)
  Definition strict_meet_resid (D : SymmetricMonoidalPreorder P)
      (M : StrictMeetTensor D) (a v w : A) :
    R (@smp_tensor _ _ P D a v) w <-> R a (@exponent_obj _ C E v w).
  Proof.
    destruct (glb_unique R (pair_family a v) _ _
                (cartesian_product_IsGLB P C a v)
                (cartesian_product_IsGLB P (meet_cartesian M) a v)) as [f g].
    split.
    - intro h. apply (proj1 (cartesian_resid a v w)).
      exact (@PreOrder_Transitive A R P _ _ _ f h).
    - intro h. exact (@PreOrder_Transitive A R P _ _ _ g (proj2 (cartesian_resid a v w) h)).
  Defined.

  Definition quantale_of_strict_meet (D : SymmetricMonoidalPreorder P)
      (M : StrictMeetTensor D) (J : HasAllJoins R) : Quantale P := {|
    q_monoidal := D;
    q_closed := closed_monoidal_preorder P D (@exponent_obj _ C E) (strict_meet_resid D M);
    q_joins := J
  |}.

  Definition meet_quantale_iff_strict_meet_and_joins :
    {Q : Quantale P & QuantaleMeet Q} ↔
    ({D : SymmetricMonoidalPreorder P & StrictMeetTensor D} * HasAllJoins R).
  Proof using C E.
    split.
    - intros [Q M]. exact (((@q_monoidal _ _ P Q); M), @q_joins _ _ P Q).
    - intros [[D M] J]. exact (quantale_of_strict_meet D M J; M).
  Defined.

  Context (Sk : Skeletal (Proset P)).

  Definition quantale_of_cartesian_closed (J : HasAllJoins R) : Quantale P :=
    quantale_of_strict_meet (smp_of_symmetric Sk (@CC_SymmetricMonoidal _ C T))
      cartesian_meet_tensor J.

  Definition quantale_of_cartesian_closed_meet (J : HasAllJoins R) :
    QuantaleMeet (quantale_of_cartesian_closed J) := cartesian_meet_tensor.

  Definition skeletal_meet_quantale_iff_joins :
    {Q : Quantale P & QuantaleMeet Q} ↔ HasAllJoins R :=
    (fun z => @q_joins _ _ P (projT1 z),
     fun J => (quantale_of_cartesian_closed J; quantale_of_cartesian_closed_meet J)).
End Meets.

Arguments WeakMeetQuantale {A R} P.

(** On the indiscrete two-element preorder the constant false product
    has all the universal properties, including a right adjoint, and all
    joins exist. No strict quantale can use this product: even allowing
    a different unit cannot give the left unit equation at true. *)
Module IndiscreteMeet.
  Definition order : PreOrder (fun _ _ : bool => True) :=
    {| PreOrder_Reflexive := fun _ => Logic.I;
       PreOrder_Transitive := fun _ _ _ _ _ => Logic.I |}.

  Definition products : @Cartesian (Proset order) :=
    Proset_Cartesian order (fun _ _ => false) (fun _ _ => Logic.I)
      (fun _ _ => Logic.I) (fun _ _ _ _ _ => Logic.I).

  Definition weak_quantale : WeakMeetQuantale order :=
    weak_meet_quantale_of_cartesian_closed
      (Proset_Terminal order false (fun _ => Logic.I)) products
      (@thin_closed_of_transposition _ products (proset_thin order)
        (fun _ _ => false) (fun _ _ _ _ => Logic.I) (fun _ _ _ _ => Logic.I))
      (fun _ _ => (false; ((fun _ => Logic.I), (fun _ _ => Logic.I)))).

  Lemma no_strict_quantale_with_these_products (Q : Quantale order) :
    (∀ v w, @smp_tensor _ _ order (@q_monoidal _ _ order Q) v w =
            weak_tensor (wm_monoidal weak_quantale) v w) → False.
  Proof.
    intro e. pose proof (@smp_unit_left _ _ order (@q_monoidal _ _ order Q) true) as h.
    rewrite e in h. discriminate.
  Qed.
End IndiscreteMeet.
