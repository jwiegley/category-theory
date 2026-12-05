Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Morphisms.
Require Import Category.Theory.Isomorphism.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Additive.
Require Import Category.Structure.Abelian.
Require Import Category.Structure.Abelian.Exact.
Require Import Category.Construction.Ses.Ladder.
Require Export Category.Structure.Abelian.FiveLemma.Four.

(** * The five lemma (Mac Lane, CWM, §VIII.4, Lemma 4)

    The left four columns detect monicity; the right four detect epicity.
    Thus it is the middle *map* that is invertible, by balancedness of
    the ambient abelian category. No exactness at either endpoint of a
    five-term row is required. *)
Section Five.
Context {C : Category} {A : Abelian C}
  {a b c d e a' b' c' d' e' : C}
  {p : a ~> b} {q : b ~> c} {r : c ~> d} {s : d ~> e}
  {p' : a' ~> b'} {q' : b' ~> c'} {r' : c' ~> d'} {s' : d' ~> e'}
  {f1 : a ~> a'} {f2 : b ~> b'} {f3 : c ~> c'} {f4 : d ~> d'} {f5 : e ~> e'}.

Theorem five_lemma
  (Ep : ExactAt p q) (Eq : ExactAt q r) (Er : ExactAt r s)
  (Ep' : ExactAt p' q') (Eq' : ExactAt q' r') (Er' : ExactAt r' s')
  (P : p' ∘ f1 ≈ f2 ∘ p) (Q : q' ∘ f2 ≈ f3 ∘ q)
  (R : r' ∘ f3 ≈ f4 ∘ r) (S : s' ∘ f4 ≈ f5 ∘ s)
  (I1 : IsIsomorphism f1) (I2 : IsIsomorphism f2)
  (I4 : IsIsomorphism f4) (I5 : IsIsomorphism f5) : IsIsomorphism f3.
Proof.
  apply abelian_balanced.
  - exact (four_lemma_monic Eq Ep' P Q R (fst (fst (exact_at_zero_tests p q) Ep))
      (iso_to_epic (IsIsoToIso _ I1)) (iso_to_monic (IsIsoToIso _ I2))
      (iso_to_monic (IsIsoToIso _ I4))).
  - exact (four_lemma_epic Er Eq' Q R S (fst (fst (exact_at_zero_tests r' s') Er'))
      (iso_to_epic (IsIsoToIso _ I2)) (iso_to_epic (IsIsoToIso _ I4))
      (iso_to_monic (IsIsoToIso _ I5))).
Defined.
End Five.

(** * The short five lemma (Mac Lane, §VIII.4, Lemma 1; Riehl, E.5.i)

    Adjoin the identity vertical on zero at the left or at the right.
    The needed endpoint exactness is already part of [ShortExact]. *)
Section Short.
Context {C : Category} {A : Abelian C} {X Y : Ses A} (u : X ~{Ses A}~> Y).

Theorem short_five_lemma :
  (Monic (ses_left_map u) → Monic (ses_right_map u) → Monic (ses_middle_map u)) ∧
  (Epic (ses_left_map u) → Epic (ses_right_map u) → Epic (ses_middle_map u)).
Proof.
  destruct (ses_exact X) as [_ [E R]]. destruct (ses_exact Y) as [L [E' _]]. split.
  - intros M N. refine (four_lemma_monic E L _ (ses_left_square u) (ses_right_square u)
      _ (id_epic zero_obj) M N).
    + now rewrite id_right, zero_mor_left.
    + apply zero_mor_left.
  - intros F G. refine (four_lemma_epic R E' (ses_left_square u) (ses_right_square u) _
      _ F G (id_monic zero_obj)).
    + now rewrite zero_mor_right, id_left.
    + apply zero_mor_right.
Qed.

Definition short_five_lemma_iso (L : IsIsomorphism (ses_left_map u))
  (R : IsIsomorphism (ses_right_map u)) : IsIsomorphism (ses_middle_map u) :=
  abelian_balanced _
    (fst short_five_lemma (iso_to_monic (IsIsoToIso _ L)) (iso_to_monic (IsIsoToIso _ R)))
    (snd short_five_lemma (iso_to_epic (IsIsoToIso _ L)) (iso_to_epic (IsIsoToIso _ R))).
End Short.
