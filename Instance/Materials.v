Require Import Category.Lib.
Require Import Category.Lib.Setoid.Propositional.
Require Import Category.Instance.Sets.
Require Import Category.Instance.CMon.
Require Import Category.Instance.CMon.Free.
Require Import Category.Instance.Mon.Free.
Require Import Category.Instance.Lambda.Multi.
Require Import Category.Structure.Monoidal.Preorder.
Require Import Category.Structure.Monoidal.Preorder.Closed.
Require Import Category.Structure.Monoidal.Preorder.Catalysis.
Require Import Stdlib.Classes.RelationClasses.
Require Import Stdlib.Relations.Relation_Definitions.
Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Lists.List.
Require Import Stdlib.Sorting.Permutation.
Import ListNotations.
Local Open Scope nat_scope.

(** * Material collections and reactions

    Fong and Spivak, Seven Sketches, §§2.2.3 and 2.5.1, pp. 48–49 and 70.
    Substance names are natural numbers, not a fixed finite roster. A
    collection stores its finite sequence of multiplicities, least index
    first. The final entry stores one LESS than its multiplicity: there
    are no trailing zeroes, without a proof field or a quotient.
    This makes equal multiplicities give object equality as required by
    Definition 2.2. [material_of_bag_eq] and [material_of_bag_expand]
    identify this presentation with the free commutative monoid's bags. *)
Inductive Material : Set :=
  | mat_empty
  | mat_digit (n : nat) (rest : Material).

Definition mat_head (m : Material) : nat :=
  match m with
  | mat_empty => 0
  | mat_digit n mat_empty => S n
  | mat_digit n _ => n
  end.

Definition mat_rest (m : Material) : Material :=
  match m with mat_empty => mat_empty | mat_digit _ r => r end.

Definition mat_place (n : nat) (r : Material) : Material :=
  match r with
  | mat_empty => match n with 0 => mat_empty | S k => mat_digit k mat_empty end
  | mat_digit _ _ => mat_digit n r
  end.

Fixpoint mat_quantity (m : Material) (i : nat) {struct m} : nat :=
  match m with
  | mat_empty => 0
  | mat_digit _ r => match i with 0 => mat_head m | S j => mat_quantity r j end
  end.

Lemma mat_quantity_place n r i :
  mat_quantity (mat_place n r) i =
    match i with 0 => n | S j => mat_quantity r j end.
Proof. destruct r, n, i; reflexivity. Qed.

Local Lemma mat_rebuild m : mat_place (mat_head m) (mat_rest m) = m.
Proof. destruct m as [|n [|a r]]; reflexivity. Qed.

Local Lemma mat_all_zero m : (forall i, mat_quantity m i = 0) -> m = mat_empty.
Proof.
  induction m as [|n r IH]; intro E; [reflexivity|].
  assert (e : r = mat_empty) by (apply IH; intro i; exact (E (S i))).
  subst r. discriminate (E 0).
Qed.

Lemma material_ext m n : (forall i, mat_quantity m i = mat_quantity n i) -> m = n.
Proof.
  revert n; induction m as [|a r IH]; intros n E.
  - symmetry. apply mat_all_zero. intro i. symmetry. exact (E i).
  - rewrite <- (mat_rebuild (mat_digit a r)), <- (mat_rebuild n).
    f_equal.
    + destruct n; exact (E 0).
    + apply IH. intro i. destruct n; exact (E (S i)).
Qed.

Lemma material_finite_support m : ex (fun b => forall i, b <= i -> mat_quantity m i = 0).
Proof.
  induction m as [|a r [b IH]].
  - exists 0. intros i H. reflexivity.
  - exists (S b). intros [|i] H; [inversion H|]. apply IH. exact (proj2 (Nat.succ_le_mono b i) H).
Qed.

Fixpoint mat_sum (x y : Material) : Material :=
  match x with
  | mat_empty => y
  | mat_digit _ r => mat_place (mat_head x + mat_head y) (mat_sum r (mat_rest y))
  end.
Local Infix "⊕" := mat_sum (at level 50, left associativity).

Lemma mat_quantity_sum x y i :
  mat_quantity (x ⊕ y) i = mat_quantity x i + mat_quantity y i.
Proof.
  revert y i; induction x as [|a r IH]; intros y i; [reflexivity|].
  cbn [mat_sum]. rewrite mat_quantity_place.
  destruct i as [|i]; [destruct y; reflexivity|].
  cbn beta iota. rewrite IH. destruct y; reflexivity.
Qed.

(** Exercise 2.21 (b), (c), (d), all at object equality. *)
Lemma Mat_unit_left x : mat_empty ⊕ x = x.
Proof. reflexivity. Qed.
Lemma Mat_unit_right x : x ⊕ mat_empty = x.
Proof. apply material_ext. intro i. rewrite mat_quantity_sum. apply Nat.add_0_r. Qed.
Lemma Mat_assoc x y z : (x ⊕ y) ⊕ z = x ⊕ (y ⊕ z).
Proof. apply material_ext. intro i. rewrite !mat_quantity_sum. symmetry. apply Nat.add_assoc. Qed.
Lemma Mat_comm x y : x ⊕ y = y ⊕ x.
Proof. apply material_ext. intro i. rewrite !mat_quantity_sum. apply Nat.add_comm. Qed.

(** Single molecules, arbitrary bags and the free commutative monoid.
    The map from lists identifies exactly [perm_eq] on discrete names;
    it is onto and sends concatenation to formal sum. *)
Fixpoint mat_atom (i : nat) : Material :=
  match i with 0 => mat_place 1 mat_empty | S j => mat_place 0 (mat_atom j) end.

Lemma mat_quantity_atom a i :
  mat_quantity (mat_atom a) i = if Nat.eq_dec a i then 1 else 0.
Proof.
  revert i; induction a as [|a IH]; intros [|i]; cbn [mat_atom];
    rewrite mat_quantity_place; try reflexivity.
  cbn beta iota. rewrite IH.
  destruct (Nat.eq_dec a i), (Nat.eq_dec (S a) (S i)); congruence.
Qed.

Fixpoint material_of_bag (l : list nat) : Material :=
  match l with [] => mat_empty | a :: r => mat_atom a ⊕ material_of_bag r end.

Lemma material_of_bag_app l r :
  material_of_bag (l ++ r) = material_of_bag l ⊕ material_of_bag r.
Proof. induction l as [|a l IH]; [reflexivity|]. cbn [app material_of_bag]. now rewrite IH, Mat_assoc. Qed.

Lemma mat_quantity_bag l i :
  mat_quantity (material_of_bag l) i = count_occ Nat.eq_dec l i.
Proof.
  induction l as [|a l IH]; [reflexivity|]. cbn [material_of_bag count_occ].
  rewrite mat_quantity_sum, mat_quantity_atom, IH. destruct (Nat.eq_dec a i); reflexivity.
Qed.

Definition Substance@{o} : SetoidObject@{o o} :=
  {| carrier := nat; is_setoid := eq_Setoid nat |}.

Lemma material_of_bag_eq (l r : list nat) :
  material_of_bag l = material_of_bag r <-> @perm_eq Substance l r.
Proof.
  split.
  - intro E. assert (H : Permutation l r).
    { apply (proj2 (Permutation_count_occ Nat.eq_dec l r)).
      intro i. now rewrite <- !mat_quantity_bag, E. }
    clear E. induction H as [|a l r H IH|a b l|l m r H IH K IK].
    + exact (@pe_nil Substance).
    + exact (@pe_skip Substance a a l r eq_refl IH).
    + exact (@pe_swap Substance b a l).
    + exact (@pe_transitive Substance l m r IH IK).
  - intro H. induction H as [|a b l r E H IH|a b l|l m r H IH K IK].
    + reflexivity.
    + change (a = b) in E. subst b. cbn [material_of_bag]. now rewrite IH.
    + cbn [material_of_bag]. rewrite <- !Mat_assoc, (Mat_comm (mat_atom a) (mat_atom b)). reflexivity.
    + now rewrite IH, IK.
Qed.

Fixpoint material_expand (m : Material) : list nat :=
  match m with
  | mat_empty => []
  | mat_digit _ r => repeat 0 (mat_head m) ++ map S (material_expand r)
  end.

Lemma material_of_bag_expand m : material_of_bag (material_expand m) = m.
Proof.
  induction m as [|a r IH]; [reflexivity|]. apply material_ext. intro i.
  rewrite mat_quantity_bag. cbn [material_expand]. rewrite count_occ_app.
  destruct i as [|i].
  - rewrite count_occ_repeat_eq by reflexivity.
    assert (E : count_occ Nat.eq_dec (map S (material_expand r)) 0 = 0).
    { apply (proj1 (count_occ_not_In _ _ _)). intro H.
      apply in_map_iff in H. destruct H as [n [E _]]. discriminate. }
    now rewrite E, Nat.add_0_r.
  - rewrite count_occ_repeat_neq by discriminate.
    rewrite Nat.add_0_l. transitivity (count_occ Nat.eq_dec (material_expand r) i).
    + symmetry. apply count_occ_map. intros x y E. now injection E.
    + now rewrite <- mat_quantity_bag, IH.
Qed.

(** The universal property on canonical collections. Transport the free
    bag fold along expansion; any two enumerations give equivalent sums. *)
Definition MaterialMonoid@{o} : CMonObject@{o o o}.
Proof.
  refine {| cmon_setoid := {| carrier := Material; is_setoid := eq_Setoid Material |};
            cmon_zero := mat_empty; cmon_plus := mat_sum;
            cmon_plus_assoc := Mat_assoc; cmon_plus_comm := Mat_comm;
            cmon_plus_zero_l := Mat_unit_left; cmon_prop := eq_PropEquiv Material |}.
  intros a b E c d F. destruct E, F. reflexivity.
Defined.

Section Extension.
  Universe o.
  Context {L : CMonObject@{o o o}} (f : nat -> L).

  Local Lemma substance_wapp (l r : list nat) : l ++ r = @wapp Substance l r.
  Proof. induction l; [reflexivity|]. cbn [app wapp]. now rewrite IHl. Qed.

  Local Lemma material_fold_bag m l : material_of_bag l = m ->
    @cfold Substance L f (material_expand m) ≈ @cfold Substance L f l.
  Proof.
    intro E. apply (@cfold_respects Substance L f).
    - intros a b H. destruct H. reflexivity.
    - apply (proj1 (material_of_bag_eq _ _)). now rewrite material_of_bag_expand.
  Qed.

  Definition material_extend : CMonHom MaterialMonoid L.
  Proof using L f.
    unshelve refine (@Build_CMonHom MaterialMonoid L
      (@Build_SetoidMorphism _ (is_setoid MaterialMonoid) _ (is_setoid L)
        (fun m => @cfold Substance L f (material_expand m)) _) _ _).
    - intros a b E. destruct E. reflexivity.
    - reflexivity.
    - intros a b. transitivity (@cfold Substance L f (material_expand a ++ material_expand b)).
      + apply material_fold_bag. now rewrite material_of_bag_app, !material_of_bag_expand.
      + rewrite substance_wapp. exact (@cfold_app Substance L f (material_expand a) (material_expand b)).
  Defined.

  Lemma material_extend_atom i : material_extend (mat_atom i) ≈ f i.
  Proof.
    transitivity (@cfold Substance L f [i]).
    - apply material_fold_bag. apply Mat_unit_right.
    - apply cmon_plus_zero_r.
  Qed.

  Lemma material_extend_unique (g : CMonHom MaterialMonoid L) :
    (forall i, g (mat_atom i) ≈ f i) -> g ≈ material_extend.
  Proof.
    intros atoms m. rewrite <- (material_of_bag_expand m).
    induction (material_expand m) as [|i l IH].
    - transitivity (cmon_zero L); [exact (cmon_map_zero g)|reflexivity].
    - cbn [material_of_bag].
      transitivity (cmon_plus L (g (mat_atom i)) (g (material_of_bag l))).
      + exact (cmon_map_plus g _ _).
      + rewrite atoms, <- material_extend_atom, IH. symmetry. exact (cmon_map_plus material_extend _ _).
  Qed.
End Extension.

(** Closure under reaction in a context, followed by reflexive-transitive
    closure. [multi] keeps paths in Type, so the order asks only whether
    a path is inhabited. We never select a path from a proof in Prop. *)
Section Reactions.
  Variable G : relation Material.

  Inductive mat_step : Material -> Material -> Prop :=
    | mat_fire (x y c : Material) : G x y -> mat_step (x ⊕ c) (y ⊕ c).

  Definition mat_derives (x y : Material) : Prop := inhabited (multi mat_step x y).

  Lemma Mat_refl x : mat_derives x x.
  Proof. constructor. apply multi_refl. Qed.

  Lemma Mat_trans x y z : mat_derives x y -> mat_derives y z -> mat_derives x z.
  Proof. intros [p] [q]. constructor. eapply multi_trans; eassumption. Qed.

  Definition Mat_PreOrder : PreOrder mat_derives.
  Proof. constructor; [exact Mat_refl|exact Mat_trans]. Defined.

  Lemma Mat_generator x y : G x y -> mat_derives x y.
  Proof.
    intro H. constructor. apply multi_R.
    rewrite <- (Mat_unit_right x), <- (Mat_unit_right y). now apply mat_fire.
  Qed.

  Lemma Mat_context x y c : mat_derives x y -> mat_derives (x ⊕ c) (y ⊕ c).
  Proof.
    intros [p]. constructor. induction p as [x|x y z h p IH].
    - apply multi_refl.
    - eapply multi_step; [|exact IH]. destruct h as [a b t g].
      rewrite !Mat_assoc. now apply mat_fire.
  Qed.

  (** Exercise 2.21 (a). *)
  Lemma Mat_monotone x y z w : mat_derives x y -> mat_derives z w ->
    mat_derives (x ⊕ z) (y ⊕ w).
  Proof.
    intros p q. apply (Mat_trans _ (y ⊕ z) _).
    - now apply Mat_context.
    - rewrite (Mat_comm y z), (Mat_comm y w). now apply Mat_context.
  Qed.

  Definition Mat_SymmetricMonoidalPreorder : SymmetricMonoidalPreorder Mat_PreOrder :=
    symmetric_monoidal_preorder Mat_PreOrder mat_empty mat_sum Mat_monotone
      Mat_unit_left Mat_unit_right Mat_assoc Mat_comm.

  (** Example 2.86: a potential [c ⊸ d] would represent the predicate
      [fun a => mat_derives (a ⊕ c) d] in this same order. *)
  Lemma Mat_residuation (K : ClosedMonoidalPreorder Mat_PreOrder Mat_SymmetricMonoidalPreorder)
      a c d : mat_derives (a ⊕ c) d <->
    mat_derives a (@cmp_hom _ _ _ Mat_SymmetricMonoidalPreorder K c d).
  Proof. exact (@cmp_resid _ _ _ Mat_SymmetricMonoidalPreorder K a c d). Qed.

  (** Leastness rules out arbitrary extra arrows, including free disposal. *)
  Lemma Mat_least (R : relation Material) (P : PreOrder R)
      (generators : forall x y, G x y -> R x y)
      (frame : forall x y c, R x y -> R (x ⊕ c) (y ⊕ c)) :
    forall x y, mat_derives x y -> R x y.
  Proof.
    intros x y [p]. induction p as [x|x y z h p IH].
    - exact (@PreOrder_Reflexive _ _ P x).
    - apply (@PreOrder_Transitive _ _ P x y z); [|exact IH].
      destruct h as [a b t g]. now apply frame, generators.
  Qed.

  (** The first step consumes the entire left side of one generator,
      possibly leaving a context. This inversion works without decidability
      of the reaction family or a termination hypothesis. *)
  Lemma Mat_inversion x y : mat_derives x y ->
    x = y \/ ex (fun z => mat_step x z /\ mat_derives z y).
  Proof.
    intros [p]. destruct p as [x|x z y h p].
    - now left.
    - right. exists z. split; [exact h|now constructor].
  Qed.

  Lemma Mat_stuck x (blocked : forall a b c, G a b -> a ⊕ c <> x) :
    forall y, mat_derives x y -> x = y.
  Proof.
    intros y H. destruct (Mat_inversion x y H) as [E|[z [h _]]]; [exact E|].
    assert (never : forall u v, mat_step u v -> u <> x).
    { intros u v s. destruct s as [a b c g]. exact (blocked a b c g). }
    exfalso. exact (never x z h eq_refl).
  Qed.
End Reactions.

(** ** A single presentation for (2.22)–(2.23) and Example 2.86

    The water/sodium reaction is the book's equation; it is NOT an
    example of catalysis (its sodium is consumed). The other three
    generators instantiate its schematic (2.22) with

      x = H₂, y = H₂O₂, k = 2Na, y' = Na₂O, k' = H₂O,
      z' = NaOH + NaH, z = 2H₂O.

    These are formal, atom-balanced rules, not assertions of physical
    feasibility. There are no other generators. Non-closedness below
    is about this presentation, not every possible choice of reactions
    on material collections. *)
Definition water := mat_atom 0.
Definition sodium := mat_atom 1.
Definition hydroxide := mat_atom 2.  (* sodium hydroxide, NaOH *)
Definition hydrogen := mat_atom 3.
Definition peroxide := mat_atom 4.   (* hydrogen peroxide, H₂O₂ *)
Definition sodium_oxide := mat_atom 5.
Definition sodium_hydride := mat_atom 6.
Definition two_water := water ⊕ water.
Definition two_sodium := sodium ⊕ sodium.
Definition sodium_products := (hydroxide ⊕ hydroxide) ⊕ hydrogen.

Inductive chemistry : Material -> Material -> Prop :=
  | sodium_in_water : chemistry (two_water ⊕ two_sodium) sodium_products
  | catalyst_start : chemistry (peroxide ⊕ two_sodium) (sodium_oxide ⊕ water)
  | catalyst_middle : chemistry (hydrogen ⊕ sodium_oxide) (hydroxide ⊕ sodium_hydride)
  | catalyst_finish : chemistry ((hydroxide ⊕ sodium_hydride) ⊕ water) (two_water ⊕ two_sodium).

Definition reacts := mat_derives chemistry.
Definition chemistry_monoidal := Mat_SymmetricMonoidalPreorder chemistry.

Lemma water_sodium_reaction : reacts (two_water ⊕ two_sodium) sodium_products.
Proof. exact (Mat_generator chemistry _ _ sodium_in_water). Qed.

(** Every generator consumes at least one of Na, Na₂O and NaH.
    Adding an arbitrary context cannot hide that occurrence. *)
Lemma sodium_free_stuck m :
  mat_quantity m 1 = 0 -> mat_quantity m 5 = 0 -> mat_quantity m 6 = 0 ->
  forall n, reacts m n -> m = n.
Proof.
  intros Na oxide hydride. refine (Mat_stuck chemistry m _).
  intros a b c h E. subst m. destruct h.
  - rewrite mat_quantity_sum in Na. discriminate.
  - rewrite mat_quantity_sum in Na. discriminate.
  - rewrite mat_quantity_sum in oxide. discriminate.
  - rewrite mat_quantity_sum in hydride. discriminate.
Qed.

Lemma no_uncatalysed_water : ~ reacts (hydrogen ⊕ peroxide) two_water.
Proof.
  intro H. pose proof (sodium_free_stuck (hydrogen ⊕ peroxide)
    eq_refl eq_refl eq_refl two_water H) as E.
  discriminate E.
Qed.

Theorem water_sodium_catalyst_example :
  Catalyses chemistry_monoidal two_sodium hydrogen peroxide two_water.
Proof.
  split.
  - apply (catalysis_derivation chemistry_monoidal hydrogen peroxide two_sodium
      sodium_oxide water (hydroxide ⊕ sodium_hydride) two_water).
    + exact (Mat_generator chemistry _ _ catalyst_start).
    + exact (Mat_generator chemistry _ _ catalyst_middle).
    + exact (Mat_generator chemistry _ _ catalyst_finish).
  - exact no_uncatalysed_water.
Qed.

Theorem Mat_tensor_not_order_reflecting :
  (forall a b, reacts (a ⊕ two_sodium) (b ⊕ two_sodium) -> reacts a b) -> False.
Proof.
  exact (catalyst_prevents_order_reflection chemistry_monoidal two_sodium
    hydrogen peroxide two_water water_sodium_catalyst_example).
Qed.

(** Example 2.86. The displayed reaction forces the book's transpose. *)
Lemma water_sodium_transpose
    (K : ClosedMonoidalPreorder (Mat_PreOrder chemistry) chemistry_monoidal) :
  reacts two_water (@cmp_hom _ _ _ chemistry_monoidal K two_sodium sodium_products).
Proof. exact (proj1 (Mat_residuation chemistry K _ _ _) water_sodium_reaction). Qed.

(** The displayed equation alone would not rule out [two_water] as
    residual. But the catalyst lets a second input unlock that potential:
    H₂ + H₂O₂ + 2Na → 2H₂O + 2Na → 2NaOH + H₂. *)
Lemma peroxide_sodium_reaction :
  reacts ((hydrogen ⊕ peroxide) ⊕ two_sodium) sodium_products.
Proof.
  exact (Mat_trans chemistry _ _ _ (proj1 water_sodium_catalyst_example) water_sodium_reaction).
Qed.

Theorem Mat_no_sodium_residual (r : Material) :
  (forall a, reacts (a ⊕ two_sodium) sodium_products <-> reacts a r) -> False.
Proof.
  intro F. pose proof (proj1 (F two_water) water_sodium_reaction) as H.
  pose proof (sodium_free_stuck two_water eq_refl eq_refl eq_refl r H) as E.
  subst r. exact (no_uncatalysed_water (proj1 (F _) peroxide_sodium_reaction)).
Qed.

Theorem Mat_not_closed :
  ClosedMonoidalPreorder (Mat_PreOrder chemistry) chemistry_monoidal -> False.
Proof.
  intro K. exact (Mat_no_sodium_residual _
    (fun a => Mat_residuation chemistry K a two_sodium sodium_products)).
Qed.
