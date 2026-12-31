Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Structure.Thin.
Require Import Category.Instance.Cat.
Require Import Category.Instance.Ordinal.
Require Import Category.Instance.Proset.
Require Import Category.Instance.Proset.Order.
Require Import Category.Instance.Poset.Chain.
Require Import Category.Theory.Metacategory.ArrowsOnly.
From Stdlib Require Import Arith.PeanoNat NArith Lia.

(** * The three-element chain no < maybe < yes

    Seven Sketches Exercise 2.34 (printed p. 54). The carrier and order are
    those of Instance/Poset/Chain.v at n = 3: [Three_Chain] is the [Proset]
    of [Chain_TotalOrder 3] on the objects of [Ordinal 3], and only the
    names of the three elements are new.

    [ArrowsOnly_Three_iso] identifies it in [Cat] with the category built
    from the arrow table [Three] of Theory/Metacategory/ArrowsOnly.v, as
    [Two_iso_2] does there for two objects. The other [Three], in
    Theory/Metacategory.v, cannot be identified with a chain: its
    unguarded identity condition leaves it without objects, which is
    [Three_no_object] in that file. *)

Definition three_order : RelationClasses.PreOrder (thin_preorder (Ordinal 3)) :=
  @total_preorder _ _ (Chain_TotalOrder 3).
Definition Three_Chain : Category := Proset three_order.

Lemma Three_Chain_thin : Thin Three_Chain.
Proof. exact (proset_thin three_order). Qed.

Definition three_no : Ord_obj 3 := ord3_0.
Definition three_maybe : Ord_obj 3 := ord3_1.
Definition three_yes : Ord_obj 3 := ord3_2.

Lemma three_cases (x : Ord_obj 3) :
  ((x = three_no) + (x = three_maybe) + (x = three_yes))%type.
Proof.
  destruct x as [[|[|[|k]]] h].
  - left; left; apply ord_obj_eq; reflexivity.
  - left; right; apply ord_obj_eq; reflexivity.
  - right; apply ord_obj_eq; reflexivity.
  - exfalso; pose proof (le_t_to_le h); lia.
Defined.

Lemma three_le_iff (x y : Ord_obj 3) :
  thin_preorder (Ordinal 3) x y <-> (ord_val x <= ord_val y)%nat.
Proof.
  split.
  - intros [h]; exact (le_t_to_le h).
  - intro h; exact (inhabits (le_t_of_le h)).
Qed.

(** ** Comparison with the arrows-only presentation *)

Definition ArrowsOnly_Three : Category := Category_from_Metacategory Three.

Monomorphic Lemma object_Three_cases (x : object Three) :
  ((obj_arr Three x = 0%N) + (obj_arr Three x = 2%N) + (obj_arr Three x = 5%N))%type.
Proof.
  destruct x as [a d i]; simpl; clear i.
  repeat (destruct a using peano_rect'; elimobj d || auto).
Defined.

Definition three_rank (x : object Three) : Ord_obj 3 :=
  match object_Three_cases x with
  | Datatypes.inl (Datatypes.inl _) => three_no
  | Datatypes.inl (Datatypes.inr _) => three_maybe
  | Datatypes.inr _ => three_yes
  end.

Lemma three_arrow_unique (x y : object Three) (f g : morphism Three x y) :
  mor_arr Three f = mor_arr Three g.
Proof.
  destruct f as [f fd fc], g as [g gd gc]; simpl.
  destruct (object_Three_cases x) as [[ex|ex]|ex],
           (object_Three_cases y) as [[ey|ey]|ey];
  rewrite ex in fd, gd; rewrite ey in fc, gc;
  unfold composite in *; simpl in *; vm_compute triangular_number in *;
  destruct_maps; subst; try reflexivity; try lia; congruence.
Qed.

Lemma three_arrow_monotone (x y : object Three) (f : morphism Three x y) :
  thin_preorder (Ordinal 3) (three_rank x) (three_rank y).
Proof.
  destruct f as [f fd fc]; unfold three_rank.
  destruct (object_Three_cases x) as [[ex|ex]|ex],
           (object_Three_cases y) as [[ey|ey]|ey];
  try (apply three_le_iff; simpl; lia);
  exfalso; rewrite ex in fd; rewrite ey in fc;
  unfold composite in *; simpl in *; vm_compute triangular_number in *;
  destruct_maps; subst; try lia; congruence.
Qed.

Ltac three_identity :=
  unfold is_identity, defined, composite; simpl;
  vm_compute triangular_number;
  split; intros ? [? e]; rewrite e; destruct_maps; subst; try reflexivity;
  try lia; congruence.

Definition three_obj0 : object Three.
Proof. refine {| obj_arr := 0%N |}; [vm_compute; reflexivity | three_identity]. Defined.
Definition three_obj1 : object Three.
Proof. refine {| obj_arr := 2%N |}; [vm_compute; reflexivity | three_identity]. Defined.
Definition three_obj2 : object Three.
Proof. refine {| obj_arr := 5%N |}; [vm_compute; reflexivity | three_identity]. Defined.

Definition three_unrank (x : Ord_obj 3) : object Three :=
  match ord_val x with
  | O => three_obj0
  | S O => three_obj1
  | _ => three_obj2
  end.

Lemma three_rank_unrank (x : Ord_obj 3) : three_rank (three_unrank x) = x.
Proof.
  destruct (three_cases x) as [[->| ->]| ->]; unfold three_rank;
  match goal with |- context[object_Three_cases ?o] =>
    destruct (object_Three_cases o) as [[e|e]|e] end;
  first [reflexivity | vm_compute in e; discriminate e].
Qed.

Lemma three_unrank_rank (x : object Three) :
  obj_arr Three (three_unrank (three_rank x)) = obj_arr Three x.
Proof.
  unfold three_rank; destruct (object_Three_cases x) as [[e|e]|e];
  rewrite e; reflexivity.
Qed.

Definition three_arrow (x y : Ord_obj 3)
  (h : thin_preorder (Ordinal 3) x y) :
  morphism Three (three_unrank x) (three_unrank y).
Proof.
  apply three_le_iff in h.
  destruct x as [[|[|[|i]]] bx], y as [[|[|[|j]]] b]; simpl in h;
  try (exfalso; lia);
  try (exfalso; pose proof (le_t_to_le bx); lia);
  try (exfalso; pose proof (le_t_to_le b); lia);
  unfold three_unrank; simpl.
  - refine {| mor_arr := 0%N |}; vm_compute; reflexivity.
  - refine {| mor_arr := 1%N |}; vm_compute; reflexivity.
  - refine {| mor_arr := 3%N |}; vm_compute; reflexivity.
  - refine {| mor_arr := 2%N |}; vm_compute; reflexivity.
  - refine {| mor_arr := 4%N |}; vm_compute; reflexivity.
  - refine {| mor_arr := 5%N |}; vm_compute; reflexivity.
Defined.

Lemma three_eq_le {x y : Ord_obj 3} (e : x = y) :
  thin_preorder (Ordinal 3) x y.
Proof. destruct e; apply three_le_iff; lia. Qed.

Definition ArrowsOnly_to_chain : ArrowsOnly_Three ⟶ Three_Chain.
Proof.
  unshelve refine (@Build_Functor ArrowsOnly_Three Three_Chain three_rank
    three_arrow_monotone _ _ _); repeat intro; apply (proset_thin three_order).
Defined.

Definition chain_to_ArrowsOnly : Three_Chain ⟶ ArrowsOnly_Three.
Proof.
  unshelve refine (@Build_Functor Three_Chain ArrowsOnly_Three three_unrank
    three_arrow _ _ _); repeat intro; apply three_arrow_unique.
Defined.

(* Objects with the same identity arrow are isomorphic. *)
Definition three_object_iso (x y : ArrowsOnly_Three)
  (e : obj_arr Three x = obj_arr Three y) : x ≅[ArrowsOnly_Three] y.
Proof.
  unshelve refine (@Build_Isomorphism ArrowsOnly_Three x y _ _ _ _).
  - refine (@Build_morphism Three x y (obj_arr Three x) (obj_def Three x) _).
    rewrite <- e; exact (obj_def Three x).
  - refine (@Build_morphism Three y x (obj_arr Three x) _ (obj_def Three x)).
    rewrite <- e; exact (obj_def Three x).
  - apply three_arrow_unique.
  - apply three_arrow_unique.
Defined.

Definition ArrowsOnly_Three_iso : ArrowsOnly_Three ≅[Cat] Three_Chain.
Proof.
  unshelve refine (@Build_Isomorphism Cat ArrowsOnly_Three Three_Chain
    ArrowsOnly_to_chain chain_to_ArrowsOnly _ _).
  - unshelve eexists.
    + intro x; exact (thin_iso (proset_thin three_order)
        (three_eq_le (three_rank_unrank x))
        (three_eq_le (eq_sym (three_rank_unrank x)))).
    + intros; apply (proset_thin three_order).
  - unshelve eexists.
    + intro x; exact (three_object_iso _ _ (three_unrank_rank x)).
    + intros; apply three_arrow_unique.
Defined.
