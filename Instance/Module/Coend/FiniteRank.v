From Stdlib Require Import Vectors.Fin Lists.List.
Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Algebra.Rig.
Require Import Category.Instance.Sets.
Require Import Category.Instance.FinSet.
Require Import Category.Instance.FinSet.Skeleton.
Require Import Category.Instance.CMon.
Require Import Category.Instance.Ab.
Require Import Category.Instance.Mod.
Require Import Category.Instance.Mod.Free.
Require Import Category.Instance.Mod.Product.
Require Import Category.Instance.Mod.FreeMonad.
Require Import Category.Instance.Mod.FreeMonad.FinSupp.

(** * Finite rank and fibre sums (Mac Lane §IX.6, Exercise 4)

    Use the free module on the ordinal as the presentation of R^n.
    Its coordinates are the coefficients of the basis vectors. Only
    finite ordinals need decidable equality, never the set X of labels.
    [fin_setoid] lives at Set; form the same discrete setoid at the
    carrier level of the ring, retaining [FinSet]'s arrows verbatim. *)
Definition ordinal_set@{h} (n : nat) : SetoidObject@{h h} :=
  {| carrier := Fin.t n; is_setoid := {| equiv := eq; setoid_equiv := eq_equivalence |} |}.
Definition ordinal_dec (n : nat) (i j : ordinal_set n) : (i ≈ j) + (i ≈ j → False).
Proof. destruct (Fin.eq_dec i j); [left|right]; assumption. Defined.
Definition ordinal_map@{h so +} {m n : nat} (f : Fin.t m → Fin.t n) :
  ordinal_set m ~{Sets@{h so}}~> ordinal_set n.
Proof.
  unshelve notypeclasses refine (@Build_SetoidMorphism@{h h}
    _ (is_setoid (ordinal_set m)) _ (is_setoid (ordinal_set n)) f _).
  intros i j e; change (i = j) in e; destruct e; reflexivity.
Defined.
Local Obligation Tactic := idtac.
Program Definition OrdinalSets@{h so +} : FinSet ⟶ Sets@{h so} := {|
  fobj := ordinal_set;
  fmap := fun _ _ f => ordinal_map f
|}.
Next Obligation. intros x y f g e i; exact (e i). Qed.
Next Obligation. intros x i; reflexivity. Qed.
Next Obligation. intros x y z f g i; reflexivity. Qed.

Section Ordinal.
Universe u.
Context (n : nat).
Local Abbreviation X := (ordinal_set@{u} n).
Local Abbreviation dec := (ordinal_dec n).
(* [fin_enum_full] and [fin_enum_nodup] live in Prop. The coefficient
   API takes Type-valued membership and uniqueness witnesses, so use
   its duplicate-free enumeration and decide membership on the ordinal. *)
Definition ordinal_indices := fs_dedup X dec (fin_enum n).
Lemma ordinal_indices_full (i : X) : fs_mem X i ordinal_indices.
Proof.
  apply (fs_dedup_mem X dec).
  destruct (fs_mem_dec X dec i (fin_enum n)) as [m|no]; [exact m|].
  exfalso; pose proof (fin_enum_full i) as e.
  induction (fin_enum n) as [|j l IH]; [contradiction|].
  destruct e as [e|e].
  - apply no; left; symmetry; exact e.
  - apply IH; [intro m; apply no; right; exact m|exact e].
Qed.
End Ordinal.

Section Rank.
Universe c.
Context (R : RingObject@{c c c}).
Local Abbreviation scalar := (carrier (rig_setoid (ring_rig R))).
Definition finite_rank : FinSet ⟶ RMod R := FreeMod R ◯ OrdinalSets.
Section Coordinates.
Context (n : nat).
Local Abbreviation X := (ordinal_set@{c} n).
Local Abbreviation dec := (ordinal_dec n).
Local Abbreviation V := (fun _ : Fin.t n => Ring_RMod R).
Definition coordinates : finite_rank n ~{RMod R}~> ProdMod V :=
  prod_tuple V (fun i => fv_extend (fv_probe_at R X dec i)).

Program Definition assemble : ProdMod V ~{RMod R}~> finite_rank n := {|
  rm_hom := {| cmon_map := {|
    morphism := fun a => fv_lsum R X a (ordinal_indices n)
  |} |}
|}.
Next Obligation. intros a b h; exact (fv_lsum_ext R X a b h _). Qed.
Next Obligation. exact (fv_lsum_zero R X _). Qed.
Next Obligation. intros a b; exact (fv_lsum_plus R X a b _). Qed.
Next Obligation. intros r a; exact (fv_lsum_smul R X r a _). Qed.

Definition finite_rank_iso : finite_rank n ≅[RMod R] ProdMod V.
Proof.
  refine {| to := coordinates; from := assemble |}.
  - intros a i; refine (fv_coef_lsum_in R X dec a _ _ i
      (fs_dedup_nodup X dec _) (ordinal_indices_full n i)).
    intros j k e; change (j = k) in e; now destruct e.
  - intro t; apply fe_sym.
    exact (fv_collect R X dec t _ (fs_dedup_nodup X dec _) (fun i _ => ordinal_indices_full n i)).
Defined.
End Coordinates.

(** The list has one entry per index, not one per distinct coefficient. *)
Definition coordinate_list {n : nat} (a : Fin.t n → scalar) : list (fv_pair R (ordinal_set n)) :=
  List.map (fun i => (a i, i)) (ordinal_indices n).
Lemma assemble_list {n : nat} (a : Fin.t n → scalar) :
  fv_eq (cmon_map (rm_hom (assemble n)) a) (fv_lc (coordinate_list a)).
Proof.
  change (fv_eq (fv_lsum R (ordinal_set n) a (ordinal_indices n))
    (@fv_lc R (ordinal_set@{c} n) (List.map (fun i => (a i, i)) (ordinal_indices n)))).
  induction (ordinal_indices n) as [|i l IH]; [apply fv_refl|].
  exact (fe_plus (fv_refl _) IH).
Qed.

Lemma finite_rank_fibre {m n : nat} (f : Fin.t m → Fin.t n)
  (a : Fin.t m → scalar) (j : Fin.t n) :
  cmon_map (rm_hom (coordinates n ∘[RMod R] fmap[finite_rank] f ∘[RMod R] assemble m)) a j ≈
  fv_fibre_sum R (ordinal_dec n) (ordinal_map f) j (coordinate_list a).
Proof.
  refine (transitivity _ (fv_coef_map_lc R (ordinal_dec n) (ordinal_map f) (coordinate_list a) j)).
  apply (proper_morphism (fv_coef R (ordinal_dec n) j)).
  apply (proper_morphism (fmap[FreeModF R] (ordinal_map f))).
  exact (assemble_list a).
Qed.
End Rank.
