Require Import Category.Lib.
Require Import Category.Structure.Monoidal.Preorder.
Require Import Category.Construction.Enriched.
Require Import Category.Instance.Proset.
Require Import Category.Instance.Proset.Order.
Require Import Category.Instance.Quantale.Bool.
Require Import Category.Structure.Quantale.Hausdorff.

(** * The Boolean reading of Hausdorff distance

    Seven Sketches Remark 2.97 (printed p. 73): over Bool, X(U,V) is true
    when every u in U is below some v in V.  Here U and V are [Prop]-valued,
    where the general construction allows [Type]-valued ones.
    [bool_quantale] takes weak excluded middle, and with that alone the
    existential is doubly negated ([hausdorff_bool_reading_weak]).  The plain
    existential is proved from excluded middle ([hausdorff_bool_reading]),
    and that hypothesis is necessary: the plain reading at every space and
    pair of subsets implies it ([plain_bool_reading_em]). *)
Section BoolReading.
Context (wlem : forall P : Prop, (~P) + (~~P)).
Context (X : @Enriched (Proset bool_PreOrder) (smp_monoidal bool_tensor)).
Local Abbreviation pt := (@eobj _ (smp_monoidal bool_tensor) X).
Local Abbreviation d := (@ehom _ (smp_monoidal bool_tensor) X).
Local Abbreviation H := (hausdorff_hom (bool_quantale wlem) X).

Theorem hausdorff_bool_reading_weak (U V : pt -> Prop) :
  H U V = true <->
  (forall u, U u -> ~ ~ ex (fun v => V v /\ d u v = true)).
Proof.
  split.
  - intros h u hu no.
    pose proof (hausdorff_lower (bool_quantale wlem) X u U V hu) as a.
    specialize (a h).
    assert (b : bool_le (hausdorff_to (bool_quantale wlem) X u V) false).
    { apply (hausdorff_to_least (bool_quantale wlem) X false u V).
      intros v hv e; exfalso; apply no; exists v; split; assumption. }
    discriminate (b a).
  - intro h.
    apply (hausdorff_greatest (bool_quantale wlem) X true U V); [ | reflexivity ].
    intros u hu _.
    destruct (hausdorff_to (bool_quantale wlem) X u V) eqn:e; [ reflexivity | ].
    exfalso; apply (h u hu); intros [v [hv duv]].
    pose proof (hausdorff_to_upper (bool_quantale wlem) X u v V hv duv) as c.
    rewrite e in c; discriminate c.
Qed.

Corollary hausdorff_bool_reading (em : forall P : Prop, P \/ ~ P)
  (U V : pt -> Prop) :
  H U V = true <-> (forall u, U u -> ex (fun v => V v /\ d u v = true)).
Proof.
  rewrite hausdorff_bool_reading_weak; split; intros h u hu.
  - destruct (em (ex (fun v => V v /\ d u v = true))) as [y|n]; [ exact y | ].
    destruct (h u hu n).
  - intro n; exact (n (h u hu)).
Qed.
End BoolReading.

(** ** The plain reading needs excluded middle *)

Definition bool_point : @Enriched (Proset bool_PreOrder) (smp_monoidal bool_tensor).
Proof.
  unshelve refine (@Build_Enriched (Proset bool_PreOrder) (smp_monoidal bool_tensor)
    unit (fun _ _ => true) _ _ _ _ _).
  - intros x h; exact h.
  - intros x y z h; reflexivity.
  - intros; apply (proset_thin bool_PreOrder).
  - intros; apply (proset_thin bool_PreOrder).
  - intros; apply (proset_thin bool_PreOrder).
Defined.

(* The reading with a plain existential, at every space and pair of subsets. *)
Definition PlainBoolReading (wlem : forall P : Prop, (~P) + (~~P)) : Type :=
  forall (X : @Enriched (Proset bool_PreOrder) (smp_monoidal bool_tensor))
    (U V : @eobj _ (smp_monoidal bool_tensor) X -> Prop),
  hausdorff_hom (bool_quantale wlem) X U V = true <->
  (forall u, U u -> ex (fun v => V v /\ @ehom _ (smp_monoidal bool_tensor) X u v = true)).

Theorem plain_bool_reading_em (wlem : forall P : Prop, (~P) + (~~P)) :
  PlainBoolReading wlem -> forall P : Prop, P \/ ~ P.
Proof.
  intros H P.
  assert (stable : forall S : Prop, ~ ~ S -> S).
  { intros S nn.
    destruct (proj1 (H bool_point (fun _ => True) (fun _ => S))
      (proj2 (hausdorff_bool_reading_weak wlem bool_point (fun _ => True) (fun _ => S))
        (fun u _ no => nn (fun s => no (ex_intro _ u (conj s eq_refl)))))
      tt Logic.I) as [v [s _]].
    exact s. }
  apply stable; intro n; apply n; right; intro p; apply n; left; exact p.
Qed.
