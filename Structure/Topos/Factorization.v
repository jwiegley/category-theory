Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Morphisms.
Require Import Category.Theory.Morphisms.Classes.
Require Import Category.Theory.Orthogonality.
Require Import Category.Theory.Subobject.
Require Import Category.Theory.Subobject.Functor.
Require Import Category.Structure.Cartesian.
Require Import Category.Structure.Cartesian.Closed.
Require Import Category.Structure.Pullback.
Require Import Category.Structure.Coequalizer.
Require Import Category.Structure.SubobjectClassifier.Natural.
Require Import Category.Structure.Factorization.
Require Import Category.Structure.Regular.
Require Import Category.Structure.Regular.Factorization.
Require Import Category.Structure.Topos.
Require Import Category.Structure.Topos.Monadic.
Require Import Category.Structure.Topos.Colimits.

(** * The epi-mono factorization of an elementary topos

    Fong and Spivak, Seven Sketches, §7.2.1, pp. 225 and 227. The book
    states the result without proof. We first prove stability of ordinary
    epis, before using coequalizers or assuming any regularity.

    To cancel the pullback of e : X → Z along g : Y → Z, suppose u and v
    agree on X ×_Z Y. Their graphs y ↦ (g y, (y, u y)) and similarly
    for v then agree after reindexing along e × id. That map is epic
    by cartesian closure, so it detects equality of characteristic maps.
    Thus the graphs agree already over Z, and the retained y-coordinate
    forces the isomorphism between their domains to be the identity. *)

Section ToposFactorization.
Context {C : Category} `{H : @ElementaryTopos C}.

(* Subobjects are detected after pulling back along e × id. On
   characteristic maps this is just cancellation of e after currying. *)
Lemma topos_first_epi {x z w : C} (e : x ~> z) (E : Epic e) :
  Epic (first (z := w) e).
Proof.
  constructor; intros t u v Huv.
  apply curry_inj, (epic (Epic := E)).
  rewrite !curry_comp_l, Huv; reflexivity.
Qed.

Section Graphs.
Context {x y z : C} (e : x ~> z) (g : y ~> z) (P : Pullback e g).

(* Retain the input y in the graph so the map is monic even when
   neither g nor u is. *)
Local Definition graph_over {t : C} (u : y ~> t) : SubObj (z × (y × t)).
Proof using C H g y z.
  refine {| sub_dom := y; sub_mono := g △ (id △ u) |}.
  apply sections_are_monic.
  refine {| section := exl ∘ exr |}; rewrite <- comp_assoc; cat.
Defined.

Local Lemma reindex_graph_le {t : C} (u v : y ~> t)
    (Huv : u ∘ pullback_snd e g P ≈ v ∘ pullback_snd e g P) :
  sub_le (sub_reindex (first e) (graph_over u))
         (sub_reindex (first e) (graph_over v)).
Proof.
  pose (Q := pullback (first e) (sub_mono (graph_over u))).
  pose (a := pullback_fst _ _ Q).
  pose (b := pullback_snd _ _ Q).
  assert (Hab : first e ∘ a ≈ (g △ (id △ u)) ∘ b)
    by exact (pullback_commutes _ _ Q).
  assert (Hb : e ∘ (exl ∘ a) ≈ g ∘ b).
  { rewrite comp_assoc, <- exl_first, <- comp_assoc, Hab, comp_assoc, exl_fork.
    reflexivity. }
  destruct (ump_pullbacks _ _ P _ (exl ∘ a) b Hb) as [k [_ Hk] _].
  assert (Heq : u ∘ b ≈ v ∘ b) by now rewrite <- Hk, !comp_assoc, Huv.
  assert (Hav : first e ∘ a ≈ (g △ (id △ v)) ∘ b).
  { now rewrite Hab, <- !fork_comp, Heq. }
  destruct (ump_pullbacks _ _ (pullback (first e) (sub_mono (graph_over v)))
              _ a b Hav) as [l [Hl _] _].
  exists l; exact Hl.
Qed.

Lemma topos_pullback_epi (E : Epic e) : Epic (pullback_snd e g P).
Proof using H.
  constructor; intros w u v Huv.
  assert (G : graph_over u ≈ graph_over v).
  { apply char_sub_inj, (epic (Epic := topos_first_epi (w := y × w) e E)).
    rewrite <- !char_reindex.
    apply char_sub_respects, (snd (sub_equiv_iff_mutual _ _)); split.
    - apply reindex_graph_le; exact Huv.
    - apply reindex_graph_le; now symmetry. }
  destruct G as [i Hi]; simpl in Hi.
  assert (I : to i ≈ id).
  { transitivity (exl ∘ (exr ∘ (g △ (id △ u)))).
    - rewrite <- Hi, (comp_assoc exr), exr_fork, comp_assoc, exl_fork; cat.
    - now rewrite exr_fork, exl_fork. }
  rewrite I, id_right in Hi.
  transitivity (exr ∘ (exr ∘ (g △ (id △ u))));
    [| rewrite <- Hi]; now rewrite !exr_fork.
Qed.

End Graphs.

(* The double-cover argument of [image_comparison_monic] cannot yet use
   [Regular]. Ordinary epic covers suffice: lift each of a and b locally
   along q, then use the kernel pair of f to identify their lifts under q. *)
Local Lemma kernel_comparison_monic {x y z : C} (f : x ~> y)
    (q : x ~> z) (m : z ~> y) (E : Epic q) (comm : m ∘ q ≈ f)
    (K : Pullback f f)
    (Hq : q ∘ pullback_fst _ _ K ≈ q ∘ pullback_snd _ _ K) : Monic m.
Proof using H.
  constructor; intros t a b Hab.
  pose (P := pullback q a).
  pose (p := pullback_snd _ _ P).
  pose (Q := pullback q (b ∘ p)).
  pose (r := pullback_snd _ _ Q).
  pose (u := pullback_fst _ _ P ∘ r).
  pose (v := pullback_fst _ _ Q).
  assert (Hu : q ∘ u ≈ (a ∘ p) ∘ r)
    by (unfold u; rewrite comp_assoc, (pullback_commutes _ _ P); reflexivity).
  assert (Hv : q ∘ v ≈ (b ∘ p) ∘ r) by exact (pullback_commutes _ _ Q).
  assert (Hf : f ∘ u ≈ f ∘ v).
  { now rewrite <- comm, <- !comp_assoc, Hu, Hv, !comp_assoc, Hab. }
  destruct (ump_pullbacks _ _ K _ u v Hf) as [k [H1 H2] _].
  apply (epic (Epic := topos_pullback_epi q a P E)).
  apply (epic (Epic := topos_pullback_epi q (b ∘ p) Q E)).
  change ((a ∘ p) ∘ r ≈ (b ∘ p) ∘ r).
  now rewrite <- Hu, <- Hv, <- H1, <- H2, !comp_assoc, Hq.
Qed.

(* For an epi f the comparison m is also epic, hence invertible. Thus
   f itself coequalizes its kernel pair universally, not just up to a
   choice of image object. *)
Theorem topos_epi_is_regular {x y : C} (f : x ~> y) (E : Epic f) : RegularEpi f.
Proof using H.
  pose (K := kernel_pair f).
  pose (s := pullback_fst _ _ K).
  pose (t := pullback_snd _ _ K).
  destruct (@coeq C topos_HasCoequalizers _ _ s t) as [z [q Q]].
  destruct (coeq_desc Q f (pullback_commutes _ _ K)) as [m Hm _].
  pose proof (kernel_comparison_monic f q m (coequalizer_epic s t Q) Hm K
                (cofork Q)) as M.
  assert (Em : Epic m).
  { constructor; intros w a b Hab; apply (epic (Epic := E)).
    now rewrite <- Hm, !comp_assoc, Hab. }
  destruct (topos_balanced m M Em) as [i _ Hi].
  refine {| regepi_dom := Pull _ _ K; regepi_p1 := s; regepi_p2 := t;
            regepi_is_coeq := {| cofork := pullback_commutes _ _ K |} |}.
  intros w h Hh; destruct (coeq_desc Q h Hh) as [d Hd _].
  assert (D : (d ∘ i) ∘ f ≈ h).
  { rewrite <- Hm, <- comp_assoc, (comp_assoc i), Hi, id_left; exact Hd. }
  refine {| unique_obj := d ∘ i; unique_property := D |}.
  intros d' Hd'; apply (epic (Epic := E)); now rewrite D, Hd'.
Qed.

(* Keep the choice of quotients explicit for computational models. The
   default below needs no choice beyond the data of the topos itself. *)
Definition topos_regular_with
    (Q : ∀ (x y : C) (f : x ~> y), ∃ (z : C) (q : x ~> z),
      IsCoequalizer (pullback_fst _ _ (kernel_pair f))
                    (pullback_snd _ _ (kernel_pair f)) z q) : Regular C := {|
  regular_terminal := topos_terminal;
  regular_pullbacks := topos_pullbacks;
  regular_coeq := Q;
  regular_stable := fun _ _ _ f g R =>
    topos_epi_is_regular _
      (topos_pullback_epi f g (pullback f g) (regular_epi_epic f R))
|}.

Definition Topos_Regular : Regular C :=
  topos_regular_with (fun _ _ f => @coeq C topos_HasCoequalizers _ _
    (pullback_fst _ _ (kernel_pair f)) (pullback_snd _ _ (kernel_pair f))).

(* Reuse the regular image, changing only the evidence on the left leg.
   In the opposite direction every epi is regular, so the same lifting
   theorem applies to all epis. As with [Regular_OFS], these are explicit
   bundles, not competing global instances for the chosen structures. *)
Definition topos_ofs_with (R : Regular C) : OFS (@EpiClass C) (@MonoClass C).
Proof using H.
  pose (O := Regular_OFS R).
  refine {| ofs_e_respects := _;
            ofs_m_respects := @monic_respects C;
            ofs_factor := _;
            ofs_orth := _ |}.
  - intros x y f g Hfg E; constructor; intros z a b Hab.
    apply (epic (Epic := E)); now rewrite Hfg.
  - intros x y f; pose (F := ofs_factor (OFS := O) f).
    exact (@Build_Factorization C x y f EpiClass MonoClass
      (fact_mid F) (fact_e F) (regular_epi_epic _ (fact_e_in F))
      (fact_m F) (fact_m_in F) (fact_comm F)).
  - intros a b x y e m E M.
    exact (ofs_orth (OFS := O) e m (topos_epi_is_regular e E) M).
Defined.

Definition Topos_OFS : OFS (@EpiClass C) (@MonoClass C) :=
  topos_ofs_with Topos_Regular.

End ToposFactorization.
