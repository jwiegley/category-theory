Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Morphisms.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Additive.
Require Import Category.Structure.Abelian.
Require Import Category.Structure.Abelian.Exact.
Require Import Category.Structure.Abelian.Member.

(** Mac Lane, CWM, §VIII.4, Exercises 1–2. Each chase uses only four
    consecutive columns. In both cases we lift through the exact pair
    [q,r] upstairs and [p',q'] downstairs. The remaining row hypothesis
    is just a zero composite, upstairs for monicity and downstairs for
    epicity. No representative needs to lift on its original domain. *)
Section Chases.
Context {C : Category} {A : Abelian C}.
Local Infix "·ₘ" := member_map (at level 35, right associativity).

Local Lemma square_on_member {a b b' c : C} {u : a ~> b} {v : b ~> c}
  {u' : a ~> b'} {v' : b' ~> c} (S : v ∘ u ≈ v' ∘ u') (x : Member a) :
  v ·ₘ u ·ₘ x ≡ₘ v' ·ₘ u' ·ₘ x.
Proof.
  apply member_parallel. change (v ∘ (u ∘ `2 x) ≈ v' ∘ (u' ∘ `2 x)).
  now rewrite !comp_assoc, S.
Qed.

Local Lemma zero_on_member {a b c : C} {u : a ~> b} {v : b ~> c}
  (Z : v ∘ u ≈ zero_mor) (x : Member a) : v ·ₘ u ·ₘ x ≡ₘ member_zero c.
Proof.
  apply (snd (member_map_zero_iff _ _)). change (v ∘ (u ∘ `2 x) ≈ zero_mor).
  now rewrite comp_assoc, Z, zero_mor_right.
Qed.

Context {a b c d a' b' c' d' : C}
  {p : a ~> b} {q : b ~> c} {r : c ~> d}
  {p' : a' ~> b'} {q' : b' ~> c'} {r' : c' ~> d'}
  {f1 : a ~> a'} {f2 : b ~> b'} {f3 : c ~> c'} {f4 : d ~> d'}.
Context (E : ExactAt q r) (E' : ExactAt p' q')
  (P : p' ∘ f1 ≈ f2 ∘ p) (Q : q' ∘ f2 ≈ f3 ∘ q) (R : r' ∘ f3 ≈ f4 ∘ r).

Theorem four_lemma_monic (Z : q ∘ p ≈ zero_mor)
  (F1 : Epic f1) (F2 : Monic f2) (F4 : Monic f4) : Monic f3.
Proof using E E' P Q R.
  apply (snd (member_monic_zero f3)). intros x X.
  assert (Rx : r ·ₘ x ≡ₘ member_zero d).
  { apply (fst (member_monic_zero f4) F4).
    transitivity (r' ·ₘ f3 ·ₘ x); [symmetry; exact (square_on_member R x) |].
    rewrite X. apply member_map_zero. }
  destruct (snd (fst (member_exact_at q r) E) x Rx) as [y Y].
  assert (Qy : q' ·ₘ f2 ·ₘ y ≡ₘ member_zero c').
  { transitivity (f3 ·ₘ q ·ₘ y); [exact (square_on_member Q y) |]. now rewrite Y. }
  destruct (snd (fst (member_exact_at p' q') E') _ Qy) as [z Zz].
  destruct (fst (member_epic_surjective f1) F1 z) as [w W].
  assert (Pw : p ·ₘ w ≡ₘ y).
  { apply (fst (member_monic_injective f2) F2).
    transitivity (p' ·ₘ f1 ·ₘ w); [symmetry; exact (square_on_member P w) |]. now rewrite W. }
  transitivity (q ·ₘ p ·ₘ w); [now rewrite Pw, Y | exact (zero_on_member Z w)].
Qed.

(** To detect epicity, test an arbitrary arrow [h] killing [f2]. Given
    [y] downstairs, first find [x] upstairs with [q' (f2 x) ≡ q' y].
    Rule (vi) gives a difference in the kernel of [q']; exactness and
    [F1] lift this difference into the image of [f2]. Since [h] kills
    the tentative lift and the difference, it kills [y]. This uses no
    addition operation on classes of members. *)
Theorem four_lemma_epic (Z : r' ∘ q' ≈ zero_mor)
  (F1 : Epic f1) (F3 : Epic f3) (F4 : Monic f4) : Epic f2.
Proof using E E' P Q R.
  apply (snd (epic_iff_cokernel_pzero f2)). intros t h H.
  apply (snd (member_zero_arrow h)). intro y.
  destruct (fst (member_epic_surjective f3) F3 (q' ·ₘ y)) as [w W].
  assert (Rw : r ·ₘ w ≡ₘ member_zero d).
  { apply (fst (member_monic_zero f4) F4).
    transitivity (r' ·ₘ f3 ·ₘ w); [symmetry; exact (square_on_member R w) |].
    rewrite W. exact (zero_on_member Z y). }
  destruct (snd (fst (member_exact_at q r) E) w Rw) as [x X].
  assert (Qx : q' ·ₘ f2 ·ₘ x ≡ₘ q' ·ₘ y).
  { transitivity (f3 ·ₘ q ·ₘ x); [exact (square_on_member Q x) |]. now rewrite X. }
  destruct (member_subtraction q' (f2 ·ₘ x) y Qx) as [z [K [D _]]].
  destruct (snd (fst (member_exact_at p' q') E') z K) as [v V].
  destruct (fst (member_epic_surjective f1) F1 v) as [u U].
  assert (I : f2 ·ₘ p ·ₘ u ≡ₘ z).
  { transitivity (p' ·ₘ f1 ·ₘ u); [symmetry; exact (square_on_member P u) |]. now rewrite U. }
  transitivity (h ·ₘ z); [exact (D t h (zero_on_member H x)) |].
  rewrite <- I. exact (zero_on_member H (p ·ₘ u)).
Qed.
End Chases.
