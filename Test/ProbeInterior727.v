Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Adjunction.
Require Import Category.Comonad.Core.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Powerset.
Require Import Category.Instance.Proset.Monad.Interior.
Require Import Category.Instance.Top.Prop.
Require Import Category.Instance.Top.Cocomplete.
Require Import Category.Instance.Top.Interior.
Require Import Category.Instance.Top.Opens.
Require Import Category.Instance.Top.Opens.Adjunction.

(** #727. Test the maps on membership: equivalence between parallel
    arrows of either preorder alone could not distinguish two proofs. *)
Section OpenSets.
Context {X : PTop}.
Local Abbreviation PX := (Subsets (pt_carrier X)).
Local Abbreviation A := (Opens_Interior_Adjunction X).
Local Abbreviation W := (Opens_Inclusion X ◯ interior X).

Example p727_objects : obj[POpens X] = carrier (POpenSets X) := eq_refl.

Example p727_largest (U : carrier (POpenSets X)) (S : PX) :
  subset_le (open_members U) S <-> subset_le (open_members U) (open_members (interior X S)).
Proof.
  split.
  - intro i. exact (`1 (to (@adj _ _ _ _ A U S) i)).
  - intro j. exact (from (@adj _ _ _ _ A U S) (j; I)).
Qed.

Example p727_monotone {S T : PX} (i : subset_le S T) (x : X) :
  open_members (interior X S) x → open_members (interior X T) x :=
  `1 (fmap[interior X] i) x.

Example p727_open_fixed (U : carrier (POpenSets X)) (x : X) :
  open_members U x <-> open_members (interior X (open_members U)) x.
Proof.
  split; [exact (`1 (@unit _ _ _ _ A U) x)|exact (interior_counit X (open_members U) x)].
Qed.

(** The induced comonad acts on the same subsets as the previously
    constructed interior comonad of [Instance/Top/Interior.v]. *)
Example p727_composite (S : PX) (x : X) :
  W S x <-> fobj[interior_functor (pinterior_op X)] S x := iff_refl _.

Example p727_comonad_laws_on_subsets (S : PX) :
  (subset_le (W S) S * (W (W S) ≈ W S))%type :=
  (@extract _ _ (opens_interior_comonad X) S, interior_twice X S).
End OpenSets.

(** The point universe and hom universe need not coincide. *)
Example p727_small_homs@{o + | Set < o +} (X : PTop@{o}) :
  @Adjunction (Subsets@{o Set} (pt_carrier X)) (POpens X) (Opens_Inclusion X) (interior X) :=
  Opens_Interior_Adjunction X.

Example p727_small_space@{u + | Set < u +} (X : PTop@{Set})
  (U : X → Prop) (h : POpen X U) (x : X) :
  let Y := opens_space_lift@{Set u} X in
  let V := @open_of_predicate Y U h in
  U x <-> open_members (interior Y (Opens_Inclusion Y V)) x :=
  p727_open_fixed (@open_of_predicate (opens_space_lift@{Set u} X) U h) x.

(** {true} in the indiscrete two-point space contains true, but its
    interior cannot contain true: it would then contain false as well. *)
Example p727_strict_counit :
  true_sub true /\ ~ open_members (interior PTwoIndisc true_sub) true.
Proof.
  split; [reflexivity|intro h].
  pose proof (open_is_open (interior PTwoIndisc true_sub) true false h) as hf.
  pose proof (interior_counit PTwoIndisc true_sub false hf) as H.
  change (false = true :> bool) in H. discriminate H.
Qed.

Example p727_no_reverse_adjunction :
  interior PTwoIndisc ⊣ Opens_Inclusion PTwoIndisc → False.
Proof.
  intro A. exact (proj2 p727_strict_counit
    (@unit _ _ _ _ A true_sub true (proj1 p727_strict_counit))).
Qed.
