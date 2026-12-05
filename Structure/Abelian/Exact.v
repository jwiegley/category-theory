Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Morphisms.
Require Import Category.Theory.Subobject.
Require Import Category.Theory.Subobject.Quotient.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Additive.
Require Import Category.Structure.Equalizer.Fork.
Require Import Category.Structure.Coequalizer.
Require Import Category.Structure.Kernel.
Require Import Category.Structure.Abelian.
Require Import Category.Structure.Abelian.Image.

(** * Exact sequences in an abelian category

    Mac Lane, CWM, §VIII.3; Riehl, Category Theory in Context, §E.5.
    Exactness compares representatives in the subobject setoid. A map
    killed by the outgoing arrow factors through the image inclusion;
    it need not lift to the domain of the incoming arrow. *)

Section ExactSequences.
Context {C : Category} `{A : @Abelian C}.

Definition abelian_kernel_subobject {b c : C} (g : b ~> c) : SubObj b :=
  {| sub_mono := abelian_kernel g; sub_is_monic := kernel_monic (abelian_kernel_is g) |}.

Definition abelian_coker_quotient {a b : C} (f : a ~> b) : QuotObj b :=
  mk_quot (abelian_coker f) (cokernel_epic (abelian_coker_is f)).

Definition ExactAt {a b c : C} (f : a ~> b) (g : b ~> c) : Type :=
  abelian_image_subobject f ≈ abelian_kernel_subobject g.

(* A map killing a kernel leg kills everything that factors through it.
   The dual statement tests a map out of the cokernel's source. *)
Local Lemma via_kernel {b c v : C} {g : b ~> c} {i : v ~> b}
  (K : IsKernel g i) {d : C} (t : b ~> d) (Ht : t ∘ i ≈ zero_mor)
  {z : C} (k : z ~> b) (Hk : g ∘ k ≈ zero_mor) : t ∘ k ≈ zero_mor.
Proof.
  pose proof (kernel_desc K k Hk) as D.
  rewrite <- (unique_property D), comp_assoc, Ht; apply zero_mor_right.
Qed.

Local Lemma via_cokernel {a b v : C} {f : a ~> b} {q : b ~> v}
  (K : IsCokernel f q) {z : C} (k : z ~> b) (Hk : q ∘ k ≈ zero_mor)
  {d : C} (t : b ~> d) (Ht : t ∘ f ≈ zero_mor) : t ∘ k ≈ zero_mor.
Proof.
  pose proof (cokernel_desc K t Ht) as D.
  rewrite <- (unique_property D), <- comp_assoc, Hk; apply zero_mor_left.
Qed.

Local Lemma into_kernel {b c : C} (u v : SubObj b) (g : b ~> c)
  (K : IsKernel g (sub_mono v)) : sub_le u v ↔ (g ∘ sub_mono u ≈ zero_mor).
Proof.
  split.
  - intros [k Hk]. rewrite <- Hk, comp_assoc, (kernel_comp_zero K).
    apply zero_mor_right.
  - intro H. pose proof (kernel_desc K (sub_mono u) H) as D.
    exists (unique_obj D); exact (unique_property D).
Defined.

Local Lemma out_of_cokernel {a b : C} (q r : QuotObj b) (f : a ~> b)
  (K : IsCokernel f (quot_epi r)) : quot_le q r ↔ (quot_epi q ∘ f ≈ zero_mor).
Proof.
  split.
  - intros [u Hu]. change (u ∘[C] quot_epi r ≈[C] quot_epi q) in Hu.
    rewrite <- Hu, <- comp_assoc, (cokernel_comp_zero K); apply zero_mor_left.
  - intro H. pose proof (cokernel_desc K (quot_epi q) H) as D.
    exists (unique_obj D); exact (unique_property D).
Defined.

Local Lemma kills_image {a b c : C} (f : a ~> b) (g : b ~> c) :
  (g ∘ abelian_image f ≈ zero_mor) ↔ (g ∘ f ≈ zero_mor).
Proof.
  split.
  - intro H. rewrite <- (abelian_image_med_comm f), comp_assoc, H.
    apply zero_mor_right.
  - exact (via_cokernel (abelian_coker_is f) (abelian_image f)
             (kernel_comp_zero (abelian_image_is f)) g).
Defined.

Local Lemma killed_by_coimage {a b c : C} (f : a ~> b) (g : b ~> c) :
  (abelian_coimage g ∘ f ≈ zero_mor) ↔ (g ∘ f ≈ zero_mor).
Proof.
  split; intro H.
  - exact (via_cokernel (abelian_coimage_is g) f H g
             (kernel_comp_zero (abelian_kernel_is g))).
  - exact (via_kernel (abelian_kernel_is g) (abelian_coimage g)
             (cokernel_comp_zero (abelian_coimage_is g)) f H).
Defined.

(** A zero composite gives both order witnesses without requiring exactness. *)
Definition image_le_kernel_of_zero {a b c : C} (f : a ~> b) (g : b ~> c)
  (H : g ∘ f ≈ zero_mor) :
  sub_le (abelian_image_subobject f) (abelian_kernel_subobject g) :=
  snd (into_kernel (abelian_image_subobject f) (abelian_kernel_subobject g)
    g (abelian_kernel_is g)) (snd (kills_image f g) H).

Definition coimage_le_coker_of_zero {a b c : C} (f : a ~> b) (g : b ~> c)
  (H : g ∘ f ≈ zero_mor) :
  quot_le (abelian_coimage_quotient g) (abelian_coker_quotient f) :=
  snd (out_of_cokernel (abelian_coimage_quotient g) (abelian_coker_quotient f)
    f (abelian_coker_is f)) (snd (killed_by_coimage f g) H).

(* The two subobject inequalities have independent zero tests. The
   second one is also what lets a map out of b descend on the dual side. *)
Lemma exact_at_zero_tests {a b c : C} (f : a ~> b) (g : b ~> c) :
  ExactAt f g ↔ ((g ∘ f ≈ zero_mor) ∧ (abelian_coker f ∘ abelian_kernel g ≈ zero_mor)).
Proof.
  pose (I := abelian_image_subobject f); pose (K := abelian_kernel_subobject g).
  pose proof (into_kernel I K g (abelian_kernel_is g)) as L.
  pose proof (into_kernel K I (abelian_coker f) (abelian_image_is f)) as R.
  split.
  - intro H. destruct (fst (sub_equiv_iff_mutual I K) H) as [l r].
    split; [exact (fst (kills_image f g) (fst L l)) | exact (fst R r)].
  - intros [H Z]. apply (snd (sub_equiv_iff_mutual I K)); split.
    + exact (image_le_kernel_of_zero f g H).
    + exact (snd R Z).
Defined.

Theorem exact_at_quotients {a b c : C} (f : a ~> b) (g : b ~> c) :
  ExactAt f g ↔ (abelian_coker_quotient f ≈ abelian_coimage_quotient g).
Proof.
  pose (Q := abelian_coker_quotient f); pose (R := abelian_coimage_quotient g).
  pose proof (out_of_cokernel Q R (abelian_kernel g) (abelian_coimage_is g)) as L.
  pose proof (out_of_cokernel R Q f (abelian_coker_is f)) as M.
  split.
  - intro H. destruct (fst (exact_at_zero_tests f g) H) as [Z V].
    apply (snd (quot_equiv_iff_mutual Q R)); split.
    + exact (snd L V).
    + exact (coimage_le_coker_of_zero f g Z).
  - intro H. destruct (fst (quot_equiv_iff_mutual Q R) H) as [l r].
    apply (snd (exact_at_zero_tests f g)); split.
    + exact (fst (killed_by_coimage f g) (fst M r)).
    + exact (fst L l).
Defined.

Theorem exact_at_char {a b c : C} (f : a ~> b) (g : b ~> c) :
  ExactAt f g ↔ ((g ∘ f ≈ zero_mor) ∧
    (∀ (z : C) (k : z ~> b), g ∘ k ≈ zero_mor →
      ∃ u : z ~> abelian_image_obj f, abelian_image f ∘ u ≈ k)).
Proof.
  split.
  - intro H. destruct (fst (exact_at_zero_tests f g) H) as [Z V].
    split; [exact Z |]. intros z k Hk.
    pose proof (kernel_desc (abelian_image_is f) k
      (via_kernel (abelian_kernel_is g) (abelian_coker f) V k Hk)) as D.
    exists (unique_obj D); exact (unique_property D).
  - intros [Z F]. apply (snd (exact_at_zero_tests f g)); split; [exact Z |].
    destruct (F _ (abelian_kernel g) (kernel_comp_zero (abelian_kernel_is g))) as [u Hu].
    rewrite <- Hu, comp_assoc, (kernel_comp_zero (abelian_image_is f)); apply zero_mor_right.
Defined.

(** ** Exactness at the zero ends

    The two endpoint tests use cancellation in the abelian hom-groups
    through [monic_iff_kernel_pzero] and its dual. No particular
    representative of the kernel or cokernel of a zero map is needed. *)

Theorem exact_at_zero_left {a b : C} (f : a ~> b) :
  ExactAt (zero_mor : zero_obj ~> a) f ↔ Monic f.
Proof.
  set (e := (zero_mor : zero_obj ~> a)).
  split.
  - intro E. destruct (fst (exact_at_zero_tests e f) E) as [_ V].
    apply (snd (monic_iff_kernel_pzero f)); intros z u Hu.
    pose proof (via_kernel (abelian_kernel_is f) (abelian_coker e) V u Hu) as Z.
    transitivity (id ∘ u); [symmetry; apply id_left |].
    apply (via_cokernel (abelian_coker_is e) u Z id); apply zero_mor_left.
  - intro Hm. apply (snd (exact_at_zero_tests e f)); split; [apply zero_mor_left |].
    pose proof (fst (monic_iff_kernel_pzero f) Hm _ _
                  (kernel_comp_zero (abelian_kernel_is f))) as H.
    rewrite H; apply zero_mor_left.
Defined.

Theorem exact_at_zero_right {b c : C} (g : b ~> c) :
  ExactAt g (zero_mor : c ~> zero_obj) ↔ Epic g.
Proof.
  set (e := (zero_mor : c ~> zero_obj)).
  split.
  - intro E. destruct (fst (exact_at_zero_tests g e) E) as [_ V].
    apply (snd (epic_iff_cokernel_pzero g)); intros z v Hv.
    pose proof (via_cokernel (abelian_coker_is g) (abelian_kernel e) V v Hv) as Z.
    transitivity (v ∘ id); [symmetry; apply id_right |].
    apply (via_kernel (abelian_kernel_is e) v Z id); apply zero_mor_right.
  - intro He. apply (snd (exact_at_zero_tests g e)); split; [apply zero_mor_right |].
    pose proof (fst (epic_iff_cokernel_pzero g) He _ _
                  (cokernel_comp_zero (abelian_coker_is g))) as H.
    rewrite H; apply zero_mor_right.
Defined.

(** ** Short sequences

    Each definition says which positions of the zero-ended sequence
    must be exact. The characterizations below give universal properties
    on the supplied arrows, not equalities with chosen objects. *)

Definition ShortLeftExact {a b c : C} (f : a ~> b) (g : b ~> c) : Type :=
  ExactAt (zero_mor : zero_obj ~> a) f ∧ ExactAt f g.

Definition ShortRightExact {a b c : C} (f : a ~> b) (g : b ~> c) : Type :=
  ExactAt f g ∧ ExactAt g (zero_mor : c ~> zero_obj).

Definition ShortExact {a b c : C} (f : a ~> b) (g : b ~> c) : Type :=
  ExactAt (zero_mor : zero_obj ~> a) f ∧ ShortRightExact f g.

Theorem short_left_exact_iff_kernel {a b c : C} (f : a ~> b) (g : b ~> c) :
  ShortLeftExact f g ↔ IsKernel g f.
Proof.
  split.
  - intros [L E]. destruct (fst (exact_at_zero_tests f g) E) as [Z V].
    pose proof (abelian_monic_is_kernel f (fst (exact_at_zero_left f) L)) as K.
    unshelve refine {| fork_eq := _ |}.
    + rewrite Z; symmetry; apply zero_mor_right.
    + intros z h Hh. rewrite zero_mor_right in Hh.
      exact (kernel_desc K h (via_kernel (abelian_kernel_is g) (abelian_coker f) V h Hh)).
  - intro K. split.
    + exact (snd (exact_at_zero_left f) (kernel_monic K)).
    + apply (snd (exact_at_zero_tests f g)); split; [exact (kernel_comp_zero K) |].
      exact (via_kernel K (abelian_coker f) (cokernel_comp_zero (abelian_coker_is f))
               (abelian_kernel g) (kernel_comp_zero (abelian_kernel_is g))).
Defined.

Theorem short_right_exact_iff_cokernel {a b c : C} (f : a ~> b) (g : b ~> c) :
  ShortRightExact f g ↔ IsCokernel f g.
Proof.
  split.
  - intros [E R]. destruct (fst (exact_at_zero_tests f g) E) as [Z V].
    pose proof (abelian_epic_is_cokernel g (fst (exact_at_zero_right g) R)) as Q.
    unshelve refine {| cofork := _ |}.
    + rewrite Z; symmetry; apply zero_mor_left.
    + intros z h Hh. rewrite zero_mor_left in Hh.
      exact (cokernel_desc Q h (via_cokernel (abelian_coker_is f) (abelian_kernel g) V h Hh)).
  - intro Q. split.
    + apply (snd (exact_at_zero_tests f g)); split; [exact (cokernel_comp_zero Q) |].
      exact (via_cokernel Q (abelian_kernel g) (kernel_comp_zero (abelian_kernel_is g))
               (abelian_coker f) (cokernel_comp_zero (abelian_coker_is f))).
    + exact (snd (exact_at_zero_right g) (cokernel_epic Q)).
Defined.

Theorem short_exact_char {a b c : C} (f : a ~> b) (g : b ~> c) :
  ShortExact f g ↔ (Monic f ∧ Epic g ∧ IsKernel g f ∧ IsCokernel f g).
Proof.
  split.
  - intros [L [E R]]. split; [exact (fst (exact_at_zero_left f) L) |].
    split; [exact (fst (exact_at_zero_right g) R) |].
    split; [exact (fst (short_left_exact_iff_kernel f g) (L, E))
           |exact (fst (short_right_exact_iff_cokernel f g) (E, R))].
  - intros [_ [_ [K Q]]].
    exact (fst (snd (short_left_exact_iff_kernel f g) K),
           snd (short_right_exact_iff_cokernel f g) Q).
Defined.

Definition short_exact_kernel {a b c : C} {k : a ~> b} {e : b ~> c}
  (H : ShortExact k e) : IsKernel e k := fst (snd (snd (fst (short_exact_char k e) H))).
Definition short_exact_cokernel {a b c : C} {k : a ~> b} {e : b ~> c}
  (H : ShortExact k e) : IsCokernel k e := snd (snd (snd (fst (short_exact_char k e) H))).

End ExactSequences.
