From Stdlib Require Import Lists.List.
Require Import Category.Lib.
Require Import Category.Lib.Setoid.Propositional.
Require Import Category.Theory.Category.
Require Import Category.Instance.Sets.
Require Import Category.Instance.CMon.
Require Import Category.Instance.Ab.
Require Import Category.Instance.Ab.Coproduct.
Require Import Category.Instance.Ab.Character.Finite.

Import ListNotations.

(** Finiteness of the actual group constructions used in Mac Lane VIII.3,
    Exercise 4. An enumeration need only cover up to setoid equivalence;
    it need not list each element once. *)

Section Enumeration.
Context {A : Type} {SA : Setoid A}.

Local Lemma member_app_l (a : A) (xs ys : list A) :
  TIn a xs -> TIn a (xs ++ ys).
Proof.
  induction xs as [|x xs IH]; simpl; intro H.
  - destruct H.
  - destruct H as [H|H]; [ left; exact H | right; exact (IH H) ].
Qed.

Local Lemma member_app_r (a : A) (xs ys : list A) :
  TIn a ys -> TIn a (xs ++ ys).
Proof.
  induction xs as [|x xs IH]; simpl; intro H.
  - exact H.
  - right; exact (IH H).
Qed.

Local Lemma member_map {B : Type} {SB : Setoid B}
  (u : A -> B) (a : A) (b : B) (xs : list A) :
  (forall x, a ≈ x -> b ≈ u x) -> TIn a xs -> TIn b (map u xs).
Proof.
  intro Hu; induction xs as [|x xs IH]; simpl; intro H.
  - destruct H.
  - destruct H as [H|H]; [ left; apply Hu; exact H | right; exact (IH H) ].
Qed.

(** The positive branch returns data even if the caller only knows a
    propositional existence. The negative branch rules out all entries. *)
Local Fixpoint search_entries (P : A -> Type)
  (dec : forall x, (P x + (P x -> False))%type)
  (resp : forall x y, x ≈ y -> P x -> P y) (xs : list A) :
  ({ x : A & P x } + (forall x, TIn x xs -> P x -> False))%type.
Proof.
  destruct xs as [|x xs].
  - right; intros a H; destruct H.
  - destruct (dec x) as [Hx|Nx].
    + left; exists x; exact Hx.
    + destruct (search_entries P dec resp xs) as [found|none].
      * left; exact found.
      * right; intros a [Ha|Ha] Pa.
        -- exact (Nx (resp a x Ha Pa)).
        -- exact (none a Ha Pa).
Defined.
End Enumeration.

Definition finite_ab_search {A : AbObject} (F : FiniteCarrier A)
  (P : carrier (cmon_setoid A) -> Type)
  (dec : forall x, (P x + (P x -> False))%type)
  (resp : forall x y, x ≈ y -> P x -> P y) :
  ({ x : carrier (cmon_setoid A) & P x } + (forall x, P x -> False))%type.
Proof.
  destruct (search_entries P dec resp (fc_enum F)) as [found|none].
  - left; exact found.
  - right; intro x; exact (none x (fc_complete F x)).
Defined.

Definition ab_trivial_finite@{o} : FiniteCarrier (Ab_trivial@{o}).
Proof.
  unshelve notypeclasses refine (@Build_FiniteCarrier Ab_trivial [ttt] _ _).
  - intros []; left; reflexivity.
  - intros [] []; left; reflexivity.
Defined.

Local Lemma product_member (A B : AbObject)
  (a : carrier (cmon_setoid A)) (b : carrier (cmon_setoid B))
  (xs : list (carrier (cmon_setoid A))) (ys : list (carrier (cmon_setoid B))) :
  TIn a xs -> TIn b ys ->
  @TIn _ (is_setoid (cmon_setoid (Ab_product A B))) (a,b) (list_prod xs ys).
Proof.
  induction xs as [|x xs IH]; simpl; intros Hx Hy.
  - destruct Hx.
  - destruct Hx as [Hx|Hx].
    + apply member_app_l.
      apply (member_map (fun y => (x,y)) b (a,b) ys); [ | exact Hy ].
      intros y Hby; split; assumption.
    + apply member_app_r; exact (IH Hx Hy).
Qed.

Definition ab_product_finite {A B : AbObject}
  (F : FiniteCarrier A) (G : FiniteCarrier B) : FiniteCarrier (Ab_product A B).
Proof.
  unshelve notypeclasses refine
    (@Build_FiniteCarrier (Ab_product A B) (list_prod (fc_enum F) (fc_enum G)) _ _).
  - intros [a b]; apply product_member; apply fc_complete.
  - intros [a b] [a' b'].
    destruct (fc_dec F a a') as [Ha|Na], (fc_dec G b b') as [Hb|Nb].
    + left; split; assumption.
    + right; intros [_ H]; exact (Nb H).
    + right; intros [H _]; exact (Na H).
    + right; intros [H _]; exact (Na H).
Defined.

Section Fibres.
Context {A B : AbObject} (f : A ~{Ab}~> B).
Context (F : FiniteCarrier A) (G : FiniteCarrier B).

(** Retraction onto the kernel: keep a kernel element, send every other
    entry to zero. Duplicate entries are harmless. *)
Local Definition kernel_entry (a : carrier (cmon_setoid A)) :
  ab_ker_carrier f :=
  match fc_dec G (cmon_map f a) (cmon_zero B) with
  | inl H => existT _ a H
  | inr _ => existT _ (cmon_zero A) (cmon_map_zero f)
  end.

Definition ab_kernel_finite : FiniteCarrier (AbKernel f).
Proof using F G.
  unshelve notypeclasses refine
    (@Build_FiniteCarrier (AbKernel f) (map kernel_entry (fc_enum F)) _ _).
  - intros [a Ha].
    apply (member_map kernel_entry a (existT _ a Ha) (fc_enum F)).
    + intros x E; unfold kernel_entry.
      destruct (fc_dec G (cmon_map f x) (cmon_zero B)) as [Hx|Nx].
      * exact E.
      * exfalso; apply Nx; now rewrite <- E.
    + apply fc_complete.
  - intros [a Ha] [b Hb]; exact (fc_dec F a b).
Defined.

(** Deciding equality in B/fA requires searching A, not merely comparing
    two representatives in B. Keep the witness for use in descent. *)
Definition finite_coset_search (x y : carrier (cmon_setoid B)) :
  ({ a : carrier (cmon_setoid A) & x ≈ cmon_plus B y (cmon_map f a) } +
   (forall a, x ≈ cmon_plus B y (cmon_map f a) -> False))%type.
Proof using F G.
  refine (finite_ab_search F _ (fun a => fc_dec G x (cmon_plus B y (cmon_map f a))) _).
  intros a a' E H; now rewrite <- E.
Defined.

Definition finite_coset_witness (x y : carrier (cmon_setoid B)) :
  ab_coset_eq f x y ->
  { a : carrier (cmon_setoid A) & x ≈ cmon_plus B y (cmon_map f a) }.
Proof using F G.
  intros E; destruct (finite_coset_search x y) as [found|none].
  - exact found.
  - exfalso; destruct E as [a Ea]; apply (none a); apply pequiv_to; exact Ea.
Defined.

Definition ab_quotient_finite : FiniteCarrier (AbQuotient f).
Proof using F G.
  unshelve notypeclasses refine
    (@Build_FiniteCarrier (AbQuotient f) (fc_enum G) _ _).
  - intro b; generalize (fc_complete G b).
    induction (fc_enum G) as [|y ys IH]; simpl; intro H.
    + destruct H.
    + destruct H as [H|H].
      * left; exact (proper_morphism (cmon_map (ab_quot_proj f)) b y H).
      * right; exact (IH H).
  - intros x y; destruct (finite_coset_search x y) as [[a Ha]|none].
    + left; exists a; apply pequiv_from; exact Ha.
    + right; intros [a Ha]; apply (none a); apply pequiv_to; exact Ha.
Defined.
End Fibres.
