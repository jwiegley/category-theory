Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Morphisms.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Construction.Subcategory.
Require Import Category.Instance.Sets.
Require Import Category.Instance.CMon.
Require Import Category.Instance.Ab.
Require Import Category.Instance.Ab.Free.
Require Import Category.Instance.Ab.Free.Double.
Require Import Category.Structure.AbCategory.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Equalizer.Fork.
Require Import Category.Structure.Coequalizer.
Require Import Category.Structure.Kernel.
Require Import Category.Structure.Abelian.

(** Mac Lane, CWM VIII.3, Exercise 3. Objects are groups isomorphic to a
    free abelian group on a setoid. Neither a finite basis nor decidable
    equality of its generators is part of the definition. *)
Definition FreeAbPresentation (A : AbObject) : Type :=
  { X : SetoidObject & A ≅[Ab] FreeAbObject X }.

Definition FreeAbGroups_Sub : Subcategory Ab :=
  @Build_Subcategory Ab FreeAbPresentation (fun _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ _ _ _ _ => I) (fun _ _ => I).

Definition FreeAbGroups : Category := Sub Ab FreeAbGroups_Sub.
Definition FreeAbGroups_Incl : FreeAbGroups ⟶ Ab := Incl Ab FreeAbGroups_Sub.
Definition FreeAbGroups_Full : Functor.Full FreeAbGroups_Incl :=
  Full_Implies_Full_Functor Ab FreeAbGroups_Sub (fun _ _ _ _ _ => I).

Definition free_ab_on (X : SetoidObject) : FreeAbGroups :=
  (FreeAbObject X; (X; iso_id)).

Definition free_ab_doubling (A : FreeAbGroups) : A ~{FreeAbGroups}~> A :=
  (ab_hom_add (@id Ab (`1 A)) (@id Ab (`1 A)); I).

Lemma free_ab_cancel_doubles (A : FreeAbGroups)
  (a b : carrier (cmon_setoid (`1 A))) :
  cmon_plus (`1 A) a a ≈ cmon_plus (`1 A) b b -> a ≈ b.
Proof.
  destruct A as [A [X i]]; intro E.
  pose proof (proper_morphism (cmon_map (to i)) _ _ E) as H.
  rewrite !cmon_map_plus in H.
  pose proof (free_ab_double_cancel X _ _ H) as K.
  exact (transitivity (symmetry (iso_from_to i a))
    (transitivity (proper_morphism (cmon_map (from i)) _ _ K) (iso_from_to i b))).
Qed.

Lemma free_ab_doubling_monic (A : FreeAbGroups) : Monic (free_ab_doubling A).
Proof.
  constructor; intros B h k H b; apply (free_ab_cancel_doubles A); exact (H b).
Qed.

(* Epicity uses cancellation in the target, not surjectivity of doubling.
   In the ambient category Ab the quotient by 2 distinguishes the maps. *)
Lemma free_ab_doubling_epic (A : FreeAbGroups) : Epic (free_ab_doubling A).
Proof.
  constructor; intros B h k H a; apply (free_ab_cancel_doubles B).
  etransitivity; [symmetry; exact (cmon_map_plus (`1 h) a a) |].
  etransitivity; [exact (H a) | exact (cmon_map_plus (`1 k) a a)].
Qed.

Definition free_ab_rank_one@{o so +} : FreeAbGroups :=
  free_ab_on (unit_setoid_object@{o o} : Sets@{o so}).

(* Count occurrences modulo two. Negation preserves parity. This
   evaluation into booleans is independent of the basis universe. *)
Local Fixpoint parity {X : SetoidObject} (t : FATerm X) : bool :=
  match t with
  | fa_gen _ => true
  | fa_zero => false
  | fa_plus s u => xorb (parity s) (parity u)
  | fa_neg s => parity s
  end.

Local Lemma parity_respects {X : SetoidObject} (s t : FATerm X) :
  fa_eq s t -> parity s = parity t.
Proof.
  intro E; induction E; simpl; try congruence;
    repeat match goal with |- context [parity ?u] => destruct (parity u) end; reflexivity.
Qed.

Lemma free_ab_double_no_section
  (s : free_ab_rank_one ~{FreeAbGroups}~> free_ab_rank_one) :
  free_ab_doubling free_ab_rank_one ∘ s ≈ id -> False.
Proof.
  intro H; pose (e := @fa_gen unit_setoid_object ttt).
  pose proof (parity_respects _ _ (H e)) as K.
  change (xorb (parity ((`1 s) e)) (parity ((`1 s) e)) = true) in K.
  destruct (parity ((`1 s) e)); discriminate.
Qed.

Corollary free_ab_double_not_iso : IsIsomorphism (free_ab_doubling free_ab_rank_one) -> False.
Proof.
  intro H; exact (free_ab_double_no_section _ (@is_right_inverse _ _ _ _ H)).
Qed.

(** An epic equalizer of two arrows forces them to agree. The identity
    then factors through the equalizer, which doubling forbids. This rules
    out being a kernel for *any* choice of zero object and defining arrow. *)
Lemma free_ab_double_not_equalizer {Y : FreeAbGroups}
  (u v : free_ab_rank_one ~{FreeAbGroups}~> Y) :
  IsEqualizer u v free_ab_rank_one (free_ab_doubling free_ab_rank_one) -> False.
Proof.
  intro K.
  pose proof (@epic _ _ _ _ (free_ab_doubling_epic free_ab_rank_one) Y u v (fork_eq K)) as E.
  assert (H : u ∘ id ≈ v ∘ id) by now rewrite E.
  pose (U := eq_desc K id H).
  exact (free_ab_double_no_section (unique_obj U) (unique_property U)).
Qed.

Theorem FreeAbGroups_not_Abelian : Abelian FreeAbGroups -> False.
Proof.
  intro A; exact (free_ab_double_not_equalizer _ _
    (@abelian_monic_normal _ A _ _ _ (free_ab_doubling_monic free_ab_rank_one))).
Qed.

(** In Ab the quotient by doubling on the integers is Z/2. Within free
    groups, its cokernel is instead the zero group (the empty basis). *)
Require Import Category.Construction.Opposite.
Require Import Category.Structure.Terminal.
Require Import Category.Structure.Initial.

Local Definition empty_basis@{o} : SetoidObject@{o o} :=
  {| carrier := False; is_setoid := False_Setoid@{o} |}.

Definition free_ab_rank_zero := free_ab_on empty_basis.

Local Lemma empty_term_zero (t : FATerm empty_basis) : fa_eq t fa_zero.
Proof.
  induction t as [x | | s IH u JH | s IH].
  - destruct x.
  - exact (fa_refl fa_zero).
  - exact (fae_trans (fae_plus IH JH) (fae_zero_l fa_zero)).
  - exact (fae_trans (fae_neg IH) (ab_neg_zero (FreeAbObject empty_basis))).
Qed.

Definition FreeAbGroups_Terminal : @Terminal FreeAbGroups.
Proof.
  refine (@Build_Terminal FreeAbGroups free_ab_rank_zero
    (fun A => (@ab_hom_zero (`1 A) (`1 free_ab_rank_zero); I)) _).
  intros A f g a; exact (fae_trans (empty_term_zero ((`1 f) a))
    (fae_sym (empty_term_zero ((`1 g) a)))).
Defined.

Definition FreeAbGroups_Initial : @Initial FreeAbGroups.
Proof.
  refine (@Build_Terminal (FreeAbGroups^op) free_ab_rank_zero
    (fun A => (@ab_hom_zero (`1 free_ab_rank_zero) (`1 A); I)) _).
  intros A f g a.
  transitivity (cmon_zero (`1 A)).
  - etransitivity; [exact (proper_morphism (cmon_map (`1 f)) _ _ (empty_term_zero a)) |
                    exact (cmon_map_zero (`1 f))].
  - symmetry; etransitivity; [exact (proper_morphism (cmon_map (`1 g)) _ _ (empty_term_zero a)) |
                              exact (cmon_map_zero (`1 g))].
Defined.

Definition FreeAbGroups_Zero : ZeroObject FreeAbGroups :=
  @Build_ZeroObject FreeAbGroups FreeAbGroups_Terminal FreeAbGroups_Initial iso_id.

Section RelativeCokernel.
Local Existing Instance FreeAbGroups_Zero.

Definition free_ab_double_cokernel (A : FreeAbGroups) :
  IsCokernel (free_ab_doubling A) (@zero_mor _ FreeAbGroups_Zero A free_ab_rank_zero).
Proof.
  constructor.
  - apply (@one_unique _ FreeAbGroups_Terminal).
  - intros Y h Hh; exists (@zero_mor _ FreeAbGroups_Zero free_ab_rank_zero Y).
    + rewrite zero_mor_left.
      apply (@epic _ _ _ _ (free_ab_doubling_epic A)).
      rewrite zero_mor_right, Hh, zero_mor_left; reflexivity.
    + intros u _; apply (@one_unique (FreeAbGroups^op) FreeAbGroups_Initial).
Defined.
End RelativeCokernel.
