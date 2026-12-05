Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Morphisms.
Require Import Category.Structure.Additive.
Require Import Category.Structure.AbCategory.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Abelian.
Require Import Category.Structure.Abelian.Exact.
Require Import Category.Structure.Abelian.Member.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Ab.
Require Import Category.Instance.Ab.Character.Finite.
Require Import Category.Instance.Ab.Coproduct.
Require Import Category.Instance.Ab.Finite.Abelian.

Section Chases.
Context {C : Category} {A : Abelian C}.

(** Lifting a representative only after an epic change of source is
    enough. This does not extract a section of an arbitrary epi. *)
Example p551_epic_lift {a b d : C} (e : a ~> b) (E : Epic e) (y : d ~> b) :
  ∃ (t : C) (u : t ~> d) (h : t ~> a), Epic u ∧ e ∘ h ≈ y ∘ u.
Proof using A.
  destruct (fst (member_epic_surjective e) E (member y)) as [x [t [v [u [_ [U H]]]]]].
  exists t, u, (`2 x ∘ v). split; [exact U |]. now rewrite comp_assoc.
Qed.

(** Chase a difference through an exact pair. One preimage works for both
    test maps, even though the two original members need not be parallel. *)
Example p551_subtract_then_lift {a b c d k : C} (f : a ~> b) (g : b ~> c)
  (E : ExactAt f g) (x y : Member b) (G : member_map g x ≡ₘ member_map g y)
  (p : b ~> d) (q : b ~> k)
  (P : member_map p x ≡ₘ member_zero d) (Q : member_map q y ≡ₘ member_zero k) :
  ∃ w : Member a,
    member_map p y ≡ₘ member_map p (member_map f w) ∧
    member_map q x ≡ₘ member_negative (member_map q (member_map f w)).
Proof.
  destruct (member_subtraction g x y G) as [z [Z [L R]]].
  destruct (snd (fst (member_exact_at f g) E) z Z) as [w W]. exists w; split.
  - transitivity (member_map p z); [exact (L d p P) |].
    apply member_map_respects; [reflexivity | now symmetry].
  - transitivity (member_negative (member_map q z)); [exact (R k q Q) |].
    apply member_negative_respects, member_map_respects; [reflexivity | now symmetry].
Qed.
(** Conversely, memberwise tests suffice to certify a short exact sequence.
    The zero-arrow rule recovers the middle composite from its action. *)
Example p551_recognize_short_exact {a b c : C} (f : a ~> b) (g : b ~> c)
  (I : MemberInjective f) (S : MemberSurjective g) (Z : MemberVanishes (g ∘ f))
  (L : ∀ y : Member b, member_map g y ≡ₘ member_zero c →
     ∃ x : Member a, member_map f x ≡ₘ y) : ShortExact f g.
Proof.
  split; [apply (snd (exact_at_zero_left f)); exact (snd (member_monic_injective f) I) |].
  split.
  - apply (snd (member_exact_at f g)); exact (snd (member_zero_arrow _) Z, L).
  - apply (snd (exact_at_zero_right g)); exact (snd (member_epic_surjective g) S).
Qed.
End Chases.

Section Coordinates.
Let T : FinAb := (ZMod2; ZMod2Finite).
Let D := finab_product T T.
Let p : D ~{FinAb}~> T := @finab_arrow D T (Ab_exl ZMod2 ZMod2).
Let q : D ~{FinAb}~> T := @finab_arrow D T (Ab_exr ZMod2 ZMod2).
Let P : Epic p.
Proof. apply retractions_are_epic. exists (@finab_arrow T D (Ab_inl ZMod2 ZMod2)). exact (Ab_exl_inl _ _). Qed.
Let Q : Epic q.
Proof. apply retractions_are_epic. exists (@finab_arrow T D (Ab_inr ZMod2 ZMod2)). exact (Ab_exr_inr _ _). Qed.

(** The projections of (Z/2)² disagree on (true,false), but each covers
    the identity representative. Thus they give the same member of Z/2. *)
Example p551_distinct_representatives : (member p ≡ₘ member q) ∧ (p ≈ q → False).
Proof.
  split.
  - transitivity (member (@id FinAb T)).
    + apply (member_cover (member p) (member id) p P); symmetry; apply id_left.
    + symmetry. apply (member_cover (member q) (member id) q Q); symmetry; apply id_left.
  - intro E. discriminate (E (true, false)).
Qed.

(** The member functor's lift of the identity class along the first
    projection cannot be the zero class. *)
Example p551_nonzero_lift : ∃ w : Member D,
  fmap[Members FinAb_Abelian] p w ≡ₘ member (@id FinAb T) ∧ (w ≡ₘ member_zero D → False).
Proof.
  destruct (fst (member_epic_surjective (A := FinAb_Abelian) p) P (member (@id FinAb T))) as [w W].
  exists w; split; [exact W |]. intro Z.
  assert (F : member (@id FinAb T) ≡ₘ member_zero T).
  { transitivity (member_map p w); [now symmetry |]. transitivity (member_map p (member_zero D)).
    - apply member_map_respects; [reflexivity | exact Z].
    - apply member_map_zero. }
  pose proof (fst (member_zero_iff _) F) as H. discriminate (H true).
Qed.
End Coordinates.
