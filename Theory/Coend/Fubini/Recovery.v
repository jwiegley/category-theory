Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Construction.Product.
Require Import Category.Construction.Opposite.
Require Import Category.Functor.Bifunctor.
Require Import Category.Functor.Opposite.
Require Import Category.Structure.Wedge.
Require Import Category.Structure.End.
Require Import Category.Structure.End.Parameter.
Require Import Category.Structure.Coend.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Coend.
Require Category.Theory.Coend.Fubini.
Require Import Category.Structure.End.Fubini.

(** The concrete coends retain their original carriers and injections.
    Compare the abstract map on generators, so recovery identifies the
    old isomorphism itself, not only its source and target. *)
Section SetsRecovery.
Context {C D : Category} (H : (C ∏ D)^op ∏ (C ∏ D) ⟶ Sets).
Local Abbreviation S := (@fubini_reindex (C^op) (D^op) (Sets^op) (H^op)).
Local Abbreviation Old := (Category.Theory.Coend.Fubini.Inner H).
Local Abbreviation OldF z := (Category.Theory.Coend.Fubini.InnerIntegrand H (fst z) (snd z)).

Definition sets_fubini_fibres (z : C^op ∏ C) : End (fibre S z).
Proof.
  pose (W := SetsCoend (OldF z)).
  refine (@Build_End (D^op) (Sets^op) (fibre S z)
    (@Build_Wedge (D^op) (Sets^op) (fibre S z) (coend_obj W)
      (fun d => @coend_inj _ _ _ W d)
      (fun a b f => @ump_wedges _ _ _ (@end_wedge _ _ _ W) a b f)) _).
  - intros V. exact (@ump_ends _ _ _ W
      (@Build_Wedge (D^op) (Sets^op) ((OldF z)^op) (Wedge_to_obj _ V)
        (fun d => @wedge_map _ _ _ V d) (fun a b f => @ump_wedges _ _ _ V a b f))).
Defined.

Local Abbreviation U := (@coend_outer C D Sets H sets_fubini_fibres).

Lemma sets_fubini_outer_fmap {p q : C^op ∏ C} (f : p ~> q) :
  fmap[U] f ≈ fmap[Old] f.
Proof.
  destruct p as [a b], q as [a' b']; destruct f as [u v]; intros [d h].
  pose proof (end_parameter_leg S sets_fubini_fibres
    (((u,v) : (a',b') ~{C^op^op ∏ C^op}~> (a,b))) d h) as e.
  exact e.
Qed.
Local Lemma sets_fubini_cowedge_forward (w : Sets) (l : ∀ c : C, Old (c,c) ~{Sets}~> w) :
  @Cowedge_cond _ _ Old w l → @Cowedge_cond _ _ U w l.
Proof.
  intros h x y f; unfold bimap.
  rewrite (sets_fubini_outer_fmap ((op f, id[x]) : (y,x) ~{C^op ∏ C}~> (x,x))),
    (sets_fubini_outer_fmap ((id[y], f) : (y,x) ~{C^op ∏ C}~> (y,y))).
  exact (h x y f).
Qed.

Local Lemma sets_fubini_cowedge_back (w : Sets) (l : ∀ c : C, Old (c,c) ~{Sets}~> w) :
  @Cowedge_cond _ _ U w l → @Cowedge_cond _ _ Old w l.
Proof.
  intros h x y f; specialize (h x y f); unfold bimap in h.
  rewrite (sets_fubini_outer_fmap ((op f, id[x]) : (y,x) ~{C^op ∏ C}~> (x,x))),
    (sets_fubini_outer_fmap ((id[y], f) : (y,x) ~{C^op ∏ C}~> (y,y))) in h.
  exact h.
Qed.

Definition sets_fubini_outer_coend : Coend U.
Proof.
  pose (W := SetsCoend Old).
  refine (@Build_Coend C Sets U (coend_obj W)
    (fun c => @coend_inj _ _ _ W c)
    (sets_fubini_cowedge_forward _ _ (fun _ _ f => coend_cowedge W f)) _).
  intros w l h; exact (coend_ump W w l (sets_fubini_cowedge_back w l h)).
Defined.

Definition sets_fubini_recovered :
  coend_apex_setoid H ≅[Sets] coend_apex_setoid Old :=
   @coend_fubini_abstract C D Sets H sets_fubini_fibres (SetsCoend H) sets_fubini_outer_coend.

Lemma sets_fubini_recovers_to :
  to sets_fubini_recovered ≈ to (Category.Theory.Coend.Fubini.coend_fubini H).
Proof.
  intros [[c d] h].
  exact (@coend_fubini_inj C D Sets H sets_fubini_fibres (SetsCoend H) sets_fubini_outer_coend c d h).
Qed.
Lemma sets_fubini_recovers :
  iso_equiv sets_fubini_recovered (Category.Theory.Coend.Fubini.coend_fubini H).
Proof. apply to_equiv_implies_iso_equiv, sets_fubini_recovers_to. Qed.
End SetsRecovery.
