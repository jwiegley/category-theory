Require Import Category.Lib.
Require Import Category.Lib.TList.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Algebra.Monoid.Hom.
Require Import Category.Construction.Free.Quiver.
Require Import Category.Construction.Free.Quiver.Initial.
Require Import Category.Construction.Deloop.
Require Import Category.Structure.Groupoid.
Require Import Category.Instance.StrictCat.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Coq.
Require Import Category.Instance.Coq.Monoid.Free.
Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Lists.List.
Require Import Stdlib.Logic.Eqdep_dec.

(** * The free category on one loop (#802)

    Fong and Spivak, Seven Sketches (2019), §3.2.1 Example 3.13 and
    Exercise 3.15, §5.2.3 Exercise 5.24 (1–2). We use the graph of
    Test/Issue138.v, now shared in Quiver/Initial.v. This [LoopQuiver]
    has vertex [tt], unlike [Diagram.LoopQuiver] (vertex [LpX]) and
    [Concrete.LoopQuiver] (two loops). [Cyclic.spath_complete] treats
    another encoding, on [poly_unit], at Leibniz equality. Here the
    inverse laws live in the free category's own hom-setoid. *)

Definition LoopQuiver : Quiver := B138_loop.

#[local] Abbreviation LoopCat := (FreeOnQuiver LoopQuiver).
#[local] Abbreviation LoopMon := (hom_monoid LoopCat tt).

Fixpoint loop_power (n : nat) : tt ~{LoopCat}~> tt :=
  match n with
  | O => tnil
  | S k => tcons (B:=@edges LoopQuiver) tt tt (loop_power k)
  end.

Lemma loop_power_length (n : nat) : tlist_length (loop_power n) = n.
Proof. induction n; simpl; [ reflexivity | now f_equal ]. Qed.

(* Generalize the source before induction: [tcons] changes that index. *)
Lemma loop_power_round (p : tt ~{LoopCat}~> tt) :
  loop_power (tlist_length p) ≈ p.
Proof.
  assert (H : ∀ (x : LoopQuiver) (q : x ~{LoopCat}~> tt),
    (match x as u return u ~{LoopCat}~> tt with
     | tt => loop_power (tlist_length q)
     end) ≈ q).
  { intros x q. induction q as [|[] [] [] q IH].
    - reflexivity.
    - exists eq_refl; [ reflexivity | exact IH ]. }
  exact (H tt p).
Qed.

(** [f ∘ g] traverses [g] first. The reversal is harmless for addition,
    but it matters that the monoid operation of [hom_monoid] is [∘]. *)
Lemma loop_length_comp {x y z : LoopCat} (f : y ~> z) (g : x ~> y) :
  tlist_length (f ∘ g) = (tlist_length f + tlist_length g)%nat.
Proof. rewrite Nat.add_comm. apply tlist_app_length. Qed.

Lemma loop_power_comp (m n : nat) :
  loop_power (m + n) ≈ loop_power m ∘ loop_power n.
Proof.
  transitivity (loop_power (tlist_length (loop_power m ∘ loop_power n))).
  - rewrite loop_length_comp, !loop_power_length. reflexivity.
  - apply loop_power_round.
Qed.

Definition loop_length_hom : MonHom LoopMon Nat_Plus.
Proof.
  refine (@Build_MonHom LoopMon Nat_Plus tlist_length _ _ loop_length_comp).
  - intros p q H. exact (tlist'_equiv_lengths _ _ _ _ _ _ _ H).
  - reflexivity.
Defined.

Definition loop_power_hom : MonHom Nat_Plus LoopMon.
Proof.
  refine (@Build_MonHom Nat_Plus LoopMon loop_power _ _ loop_power_comp).
  reflexivity.
Defined.

Definition loop_monoid_nat_iso : MonIso LoopMon Nat_Plus :=
  @Build_MonIso _ _ loop_length_hom loop_power_hom loop_power_length loop_power_round.

Definition loop_hom_nat_iso : mon_setoid LoopMon ≅[Sets] mon_setoid Nat_Plus :=
  @Build_Isomorphism Sets _ _
    (@Build_SetoidMorphism _ _ _ _ loop_length_hom (mon_map_respects loop_length_hom))
    (@Build_SetoidMorphism _ _ _ _ loop_power_hom (mon_map_respects loop_power_hom))
    loop_power_length loop_power_round.

(** The same two maps identify the categories strictly. The unique
    objects are [tt] and [ttt] respectively, not definitionally equal. *)
Definition loop_count : LoopCat ⟶ Deloop Nat_Plus :=
  Build_Functor LoopCat (Deloop Nat_Plus) (fun _ => ttt)
    (fun _ _ p => tlist_length p)
    (fun _ _ _ _ H => tlist'_equiv_lengths _ _ _ _ _ _ _ H)
    (fun _ => eq_refl)
    (fun _ _ _ => loop_length_comp).

Definition loop_iterate : Deloop Nat_Plus ⟶ LoopCat :=
  Build_Functor (Deloop Nat_Plus) LoopCat (fun _ => tt)
    (fun _ _ => loop_power)
    (fun _ _ => mon_map_respects loop_power_hom)
    (fun _ => mon_map_unit loop_power_hom)
    (fun _ _ _ => loop_power_comp).

Definition loop_free : LoopCat ≅[StrictCat] Deloop Nat_Plus.
Proof.
  refine (@Build_Isomorphism StrictCat _ _ loop_count loop_iterate _ _).
  - exists (fun x => match x as z return ttt = z with ttt => eq_refl end).
    intros [] [] n. exact (loop_power_length n).
  - exists (fun x => match x as z return tt = z with tt => eq_refl end).
    intros [] [] p. exact (loop_power_round p).
Defined.

(** #296 works in [Mon Coq], whereas #220's [hom_monoid] produces a
    [MonObject]. Read the former on elements with its own unit, product
    and laws. In particular, no new word monoid is defined here. *)
Definition coq_mon_object (M : @Mon Coq Coq_Monoidal) : MonObject.
Proof.
  refine {| mon_setoid := {| carrier := `1 M; is_setoid := eq_Setoid _ |};
            mon_unit := @mone M;
            mon_op := @mmul M;
            mon_op_assoc := fun a b c => eq_sym (mmul_assoc M a b c);
            mon_op_unit_l := mone_left M;
            mon_op_unit_r := mone_right M |}.
Defined.

#[local] Abbreviation Words := (coq_mon_object (FreeMon Datatypes.unit)).

Lemma singleton_word_round (w : list Datatypes.unit) :
  repeat tt (length w) = w.
Proof. induction w as [|[] w IH]; simpl; [ reflexivity | now f_equal ]. Qed.

Definition nat_plus_is_free_on_one_generator : MonIso Nat_Plus Words.
Proof.
  refine (@Build_MonIso Nat_Plus Words
    (@Build_MonHom Nat_Plus Words (repeat tt) _ _ _)
    (@Build_MonHom Words Nat_Plus (@length Datatypes.unit) _ _ _)
    singleton_word_round (repeat_length tt)).
  - reflexivity.
  - intros m n. apply repeat_app.
  - reflexivity.
  - intros u v. apply length_app.
Defined.

Local Definition loop_compose_hom {A B C : MonObject}
  (f : MonHom B C) (g : MonHom A B) : MonHom A C.
Proof.
  refine (@Build_MonHom A C (fun a => f (g a)) _ _ _).
  - intros a b H. apply mon_map_respects, mon_map_respects, H.
  - rewrite mon_map_unit. apply mon_map_unit.
  - intros a b. rewrite mon_map_op. apply mon_map_op.
Defined.

(** The comparison with #296 sends the generating loop to [insert tt]. *)
Definition loop_monoid_is_free_on_one_generator : MonIso LoopMon Words.
Proof.
  pose (i := nat_plus_is_free_on_one_generator).
  refine (@Build_MonIso LoopMon Words
    (loop_compose_hom (moniso_to i) loop_length_hom)
    (loop_compose_hom loop_power_hom (moniso_from i)) _ _).
  - intro w. change (repeat tt (tlist_length (loop_power (length w))) = w).
    rewrite loop_power_length. apply singleton_word_round.
  - intro p. change (loop_power (length (repeat tt (tlist_length p))) ≈ p).
    rewrite repeat_length. apply loop_power_round.
Defined.

Lemma loop_generator_insert :
  moniso_to loop_monoid_is_free_on_one_generator (loop_power 1)
    ≈ insert Datatypes.unit tt.
Proof. reflexivity. Qed.

(** Exercises 3.33 and 3.32 (1). Unlike the general quiver, the singleton
    has decidable node equality, so the transport in [free_iso_is_id]
    disappears. [deloop_nat_not_groupoid] and [nat_plus_no_inverses]
    in Structure/Groupoid.v are the corresponding results for [Nat_Plus]. *)
Corollary loop_iso_is_id (i : tt ≅[LoopCat] tt) : i ≈ iso_id.
Proof.
  destruct (free_iso_is_id i) as [e H].
  assert (E : e = eq_refl) by (apply UIP_dec; decide equality).
  now rewrite E in H.
Qed.

Corollary loop_not_groupoid : IsGroupoid LoopCat → False.
Proof.
  intro G.
  pose proof (fst (loop_iso_is_id (giso G (loop_power 1)))) as H.
  discriminate (tlist'_equiv_lengths _ _ _ _ _ _ _ H).
Qed.
