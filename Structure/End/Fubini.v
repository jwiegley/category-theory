Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Construction.Product.
Require Import Category.Construction.Opposite.
Require Import Category.Functor.Bifunctor.
Require Import Category.Functor.Construction.Product.
Require Import Category.Functor.Opposite.
Require Import Category.Structure.Coend.
Require Import Category.Structure.Wedge.
Require Import Category.Structure.End.
Require Import Category.Structure.End.Parameter.
Require Import Category.Structure.End.Preservation.
Require Import Category.Structure.End.Existence.
Require Import Category.Structure.Complete.

(** * Fubini for ends and coends (Mac Lane §IX.8)

    An end of every inner fibre, including off-diagonal parameter pairs,
    gives the outer integrand by the parameter theorem. A double wedge
    and an iterated wedge factor through one another, preserving their
    legs. Thus either chosen end yields the other, without a global
    completeness assumption. Interchange transports along [Swap]; coends
    use the same proof in the opposite. *)

Local Definition pos {K : Category} {a b : K} (f : a ~> b) :
  (a,a) ~{K^op ∏ K}~> (a,b) := (id[a], f).
Local Definition neg {K : Category} {a b : K} (f : a ~> b) :
  (b,b) ~{K^op ∏ K}~> (a,b) := (f, id[b]).

Local Lemma square {P Q X : Category} {T : P ∏ Q ⟶ X}
  {p p' r : P} {q q' s : Q} {z : X}
  (f : p ~> r) (f' : p' ~> r) (g : q ~> s) (g' : q' ~> s)
  (u : z ~> T (p,q)) (v : z ~> T (p,q')) (w : z ~> T (p',q'))
  (hv : bimap[T] id g ∘ u ≈ bimap[T] id g' ∘ v)
  (hw : bimap[T] f id ∘ v ≈ bimap[T] f' id ∘ w) :
  bimap[T] f g ∘ u ≈ bimap[T] f' g' ∘ w.
Proof.
  rewrite <- (bimap_id_right_left (F:=T) f g), <- comp_assoc, hv, comp_assoc.
  rewrite bimap_id_right_left, <- (bimap_id_left_right (F:=T) g' f),
    <- comp_assoc, hw, comp_assoc, bimap_id_left_right.
  reflexivity.
Qed.

Section EndFubini.
Context {C D X : Category} (H : (C ∏ D)^op ∏ (C ∏ D) ⟶ X).

Local Abbreviation P := (C^op ∏ C)%category.
Local Abbreviation Q := (D^op ∏ D)%category.
Local Abbreviation J := ((C ∏ D)^op ∏ (C ∏ D))%category.
Local Abbreviation shuffle z := ((fst (fst z), fst (snd z)), (snd (fst z), snd (snd z))).

(** Group the two variables of each category, without changing variance. *)
Definition fubini_reindex : P ∏ Q ⟶ X.
Proof using Type H.
  refine {| fobj := fun z : P ∏ Q => H (shuffle z);
            fmap := fun x y f => @fmap J X H (shuffle x) (shuffle y) (shuffle f) |}.
  - intros x y f g [[a b] [c d]]; apply fmap_respects; repeat split; assumption.
  - intros [[a b] [c d]]; exact (@fmap_id J X H ((a,c),(b,d))).
  - intros [[a b] [c d]] [[a' b'] [c' d']] [[a'' b''] [c'' d'']]
      [[g1 g2] [g3 g4]] [[f1 f2] [f3 f4]].
    exact (@fmap_comp J X H ((a,c),(b,d)) ((a',c'),(b',d')) ((a'',c''),(b'',d''))
      ((g1,g3),(g2,g4)) ((f1,f3),(f2,f4))).
Defined.

Local Abbreviation T := fubini_reindex.
Context (E : ∀ z : P, End (fibre T z)).
Definition fubini_outer : C^op ∏ C ⟶ X := end_parameter_functor T E.

Local Abbreviation IL z d := (@wedge_map _ _ _ (@end_wedge _ _ _ (E z)) d).

Definition restrict_wedge (W : Wedge H) (c : C) : Wedge (fibre T (c,c)).
Proof.
  refine (@Build_Wedge D X (fibre T (c,c)) (Wedge_to_obj H W)
    (fun d => @wedge_map _ _ _ W (c,d)) _).
  intros d e g.
  exact (@ump_wedges _ _ _ W (c,d) (c,e) (id[c],g)).
Defined.

Definition iterated_leg (W : Wedge H) (c : C) :
  Wedge_to_obj H W ~{X}~> fubini_outer (c,c) :=
  unique_obj (@ump_ends _ _ _ (E (c,c)) (restrict_wedge W c)).

Lemma iterated_leg_eq (W : Wedge H) (c : C) (d : D) :
  IL (c,c) d ∘ iterated_leg W c ≈ @wedge_map _ _ _ W (c,d).
Proof. exact (unique_property (@ump_ends _ _ _ (E (c,c)) (restrict_wedge W c)) d). Qed.

Definition iterated_wedge (W : Wedge H) : Wedge fubini_outer.
Proof.
  refine (@Build_Wedge C X fubini_outer (Wedge_to_obj H W) (iterated_leg W) _).
  intros a b f.
  apply (end_leg_ext (@end_wedge _ _ _ (E (a,b))) (@ump_ends _ _ _ (E (a,b)))).
  intro d.
  change (IL (a,b) d ∘ (fmap[fubini_outer] (pos f) ∘ iterated_leg W a) ≈
          IL (a,b) d ∘ (fmap[fubini_outer] (neg f) ∘ iterated_leg W b)).
  unfold fubini_outer. rewrite !comp_assoc, !end_parameter_leg, <- !comp_assoc.
  rewrite (iterated_leg_eq W a d), (iterated_leg_eq W b d).
  exact (@ump_wedges _ _ _ W (a,d) (b,d) (f,id[d])).
Defined.

Definition double_wedge (V : Wedge fubini_outer) : Wedge H.
Proof.
  refine (@Build_Wedge (C ∏ D) X H (Wedge_to_obj fubini_outer V)
    (fun cd => match cd as xy return Wedge_to_obj fubini_outer V ~{X}~> H (xy,xy) with
     | (c,d) => IL (c,c) d ∘ @wedge_map _ _ _ V c
     end) _).
  intros [a d] [b e] [f g].
  change (bimap[T] (pos f) (pos g) ∘ (IL (a,a) d ∘ @wedge_map _ _ _ V a) ≈
          bimap[T] (neg f) (neg g) ∘ (IL (b,b) e ∘ @wedge_map _ _ _ V b)).
  eapply (square (T:=T)) with (v := IL (a,a) e ∘ @wedge_map _ _ _ V a).
  - rewrite !comp_assoc.
    apply compose_respects; [|reflexivity].
    exact (@ump_wedges _ _ _ (@end_wedge _ _ _ (E (a,a))) d e g).
  - rewrite !comp_assoc.
    rewrite <- (end_parameter_leg T E (pos f) e),
      <- (end_parameter_leg T E (neg f) e), <- !comp_assoc.
    apply compose_respects; [reflexivity|exact (@ump_wedges _ _ _ V a b f)].
Defined.

Definition fubini_double_end (V : End fubini_outer) : End H.
Proof.
  refine (@Build_End _ _ _ (double_wedge (@end_wedge _ _ _ V)) _).
  intro W.
  pose (m := @ump_ends _ _ _ V (iterated_wedge W)).
  refine (Build_Unique _ _ _ (unique_obj m) _ _).
  - intros [c d].
    change ((IL (c,c) d ∘ @wedge_map _ _ _ (@end_wedge _ _ _ V) c) ∘ unique_obj m ≈
      @wedge_map _ _ _ W (c,d)).
    rewrite <- comp_assoc, (unique_property m c).
    exact (iterated_leg_eq W c d).
  - intros u hu. apply (uniqueness m). intro c.
    apply (end_leg_ext (@end_wedge _ _ _ (E (c,c))) (@ump_ends _ _ _ (E (c,c)))).
    intro d.
    change (IL (c,c) d ∘ (@wedge_map _ _ _ (@end_wedge _ _ _ V) c ∘ u) ≈
      IL (c,c) d ∘ iterated_leg W c).
    rewrite comp_assoc, (iterated_leg_eq W c d).
    exact (hu (c,d)).
Defined.

Definition fubini_iterated_end (W : End H) : End fubini_outer.
Proof.
  refine (@Build_End _ _ _ (iterated_wedge (@end_wedge _ _ _ W)) _).
  intro V.
  pose (m := @ump_ends _ _ _ W (double_wedge V)).
  refine (Build_Unique _ _ _ (unique_obj m) _ _).
  - intro c. apply (end_leg_ext (@end_wedge _ _ _ (E (c,c))) (@ump_ends _ _ _ (E (c,c)))).
    intro d.
    change (IL (c,c) d ∘ (iterated_leg (@end_wedge _ _ _ W) c ∘ unique_obj m) ≈
      IL (c,c) d ∘ @wedge_map _ _ _ V c).
    rewrite comp_assoc, (iterated_leg_eq (@end_wedge _ _ _ W) c d).
    exact (unique_property m (c,d)).
  - intros u hu; apply (uniqueness m); intros [c d].
    change (@wedge_map _ _ _ (@end_wedge _ _ _ W) (c,d) ∘ u ≈ IL (c,c) d ∘ @wedge_map _ _ _ V c).
    rewrite <- (iterated_leg_eq (@end_wedge _ _ _ W) c d), <- comp_assoc.
    apply compose_respects; [reflexivity|exact (hu c)].
Defined.

Definition end_fubini (W : End H) (V : End fubini_outer) :
  W ≅[X] V :=
  end_comparison (@ump_ends _ _ _ W) (@ump_ends _ _ _ (fubini_double_end V)).

Lemma end_fubini_leg (W : End H) (V : End fubini_outer) (c : C) (d : D) :
  (IL (c,c) d ∘ @wedge_map _ _ _ (@end_wedge _ _ _ V) c) ∘ to (end_fubini W V) ≈
    @wedge_map _ _ _ (@end_wedge _ _ _ W) (c,d).
Proof.
  exact (unique_property (@ump_ends _ _ _ (fubini_double_end V) (@end_wedge _ _ _ W)) (c,d)).
Qed.
End EndFubini.

Section SwapFactors.
Context {C D X : Category} (H : (C ∏ D)^op ∏ (C ∏ D) ⟶ X).

Definition fubini_swap : (D ∏ C)^op ∏ (D ∏ C) ⟶ X :=
  H ◯ ((@Swap D C)^op ∏⟶ (@Swap D C)).
Local Abbreviation K := fubini_swap.

Definition swap_wedge (W : Wedge H) : Wedge K.
Proof.
  refine (@Build_Wedge _ _ K (Wedge_to_obj H W)
    (fun dc => @wedge_map _ _ _ W (snd dc, fst dc)) _).
  intros [d c] [d' c'] [g f].
  exact (@ump_wedges _ _ _ W (c,d) (c',d') (f,g)).
Defined.

Definition unswap_wedge (V : Wedge K) : Wedge H.
Proof.
  refine (@Build_Wedge _ _ H (Wedge_to_obj K V)
    (fun cd => match cd as xy return Wedge_to_obj K V ~{X}~> H (xy,xy) with
      (c,d) => @wedge_map _ _ _ V (d,c) end) _).
  intros [c d] [c' d'] [f g].
  exact (@ump_wedges _ _ _ V (d,c) (d',c') (g,f)).
Defined.

Definition unswap_end (V : End K) : End H.
Proof.
  refine (@Build_End _ _ _ (unswap_wedge (@end_wedge _ _ _ V)) _).
  intro W; pose (m := @ump_ends _ _ _ V (swap_wedge W)).
  refine (Build_Unique _ _ _ (unique_obj m) _ _).
  - intros [c d]; exact (unique_property m (d,c)).
  - intros u hu; apply (uniqueness m); intros [d c]; exact (hu (c,d)).
Defined.

Definition swap_end (W : End H) : End K.
Proof.
  refine (@Build_End _ _ _ (swap_wedge (@end_wedge _ _ _ W)) _).
  intro V; pose (m := @ump_ends _ _ _ W (unswap_wedge V)).
  refine (Build_Unique _ _ _ (unique_obj m) _ _).
  - intros [d c]; exact (unique_property m (c,d)).
  - intros u hu; apply (uniqueness m); intros [c d]; exact (hu (d,c)).
Defined.

Context (E : ∀ z, End (fibre (fubini_reindex H) z))
        (E' : ∀ z, End (fibre (fubini_reindex K) z)).

(** With both families of inner ends, either outer end supplies the other. *)
Definition end_interchange_to (V : End (fubini_outer H E)) : End (fubini_outer K E') :=
  fubini_iterated_end K E' (swap_end (fubini_double_end H E V)).

Definition end_interchange_from (V' : End (fubini_outer K E')) : End (fubini_outer H E) :=
  fubini_iterated_end H E (unswap_end (fubini_double_end K E' V')).

Definition end_interchange (V : End (fubini_outer H E)) (V' : End (fubini_outer K E')) :
  V ≅[X] V' :=
  symmetry (end_fubini H E (unswap_end (fubini_double_end K E' V')) V).
Lemma end_interchange_leg (V : End (fubini_outer H E)) (V' : End (fubini_outer K E')) (c : C) (d : D) :
  (@wedge_map _ _ _ (@end_wedge _ _ _ (E' (d,d))) c ∘
    @wedge_map _ _ _ (@end_wedge _ _ _ V') d) ∘ to (end_interchange V V') ≈
  @wedge_map _ _ _ (@end_wedge _ _ _ (E (c,c))) d ∘
    @wedge_map _ _ _ (@end_wedge _ _ _ V) c.
Proof.
  pose (W' := unswap_end (fubini_double_end K E' V')).
  exact (unique_property (@ump_ends _ _ _ W' (double_wedge H E (@end_wedge _ _ _ V))) (c,d)).
Qed.
End SwapFactors.

Section CoendDual.
Context {C D X : Category} (H : (C ∏ D)^op ∏ (C ∏ D) ⟶ X).
Local Abbreviation O := (@Opposite_Functor _ _ H).
Local Abbreviation R := (@fubini_reindex (C^op) (D^op) (X^op) O).
Local Abbreviation S := (@fubini_swap (C^op) (D^op) (X^op) O).

(** Reindex in the opposite and read back in [X]. At [(a,b)] this
    is the integrand [(d,e) ↦ H ((a,d),(b,e))], with its original variance. *)
Definition coend_fubini_fibre (z : C^op ∏ C) : D^op ∏ D ⟶ X := (fibre R z)^op.
Definition coend_fubini_swapped : (D ∏ C)^op ∏ (D ∏ C) ⟶ X := S^op.

Context (E : ∀ z, Coend (coend_fubini_fibre z)).
Definition coend_outer : C^op ∏ C ⟶ X := (@fubini_outer (C^op) (D^op) (X^op) O E)^op.

Definition fubini_double_coend (V : Coend coend_outer) : Coend H :=
  @fubini_double_end (C^op) (D^op) (X^op) O E V.
Definition fubini_iterated_coend (W : Coend H) : Coend coend_outer :=
  @fubini_iterated_end (C^op) (D^op) (X^op) O E W.

Definition coend_fubini_abstract (W : Coend H) (V : Coend coend_outer) :
  coend_obj W ≅[X] coend_obj V.
Proof.
  pose (e := @end_fubini (C^op) (D^op) (X^op) O E W V).
  exact (@Build_Isomorphism X _ _ (from e) (to e) (iso_to_from e) (iso_from_to e)).
Defined.

Lemma coend_fubini_inj (W : Coend H) (V : Coend coend_outer) (c : C) (d : D) :
  to (coend_fubini_abstract W V) ∘ @coend_inj _ _ _ W (c,d) ≈
    @coend_inj _ _ _ V c ∘ @wedge_map _ _ _ (@end_wedge _ _ _ (E (c,c))) d.
Proof.
  exact (unique_property (@ump_ends _ _ _ W
    (@double_wedge (C^op) (D^op) (X^op) O E (@end_wedge _ _ _ V))) (c,d)).
Qed.

Context (E' : ∀ z, @Coend C X ((fibre (@fubini_reindex (D^op) (C^op) (X^op) S) z)^op)).
Local Abbreviation swapped_outer := ((@fubini_outer (D^op) (C^op) (X^op) S E')^op).
Definition coend_interchange_to (V : Coend coend_outer) : @Coend D X swapped_outer :=
  @end_interchange_to (C^op) (D^op) (X^op) O E E' V.

Definition coend_interchange_from (V' : @Coend D X swapped_outer) : Coend coend_outer :=
  @end_interchange_from (C^op) (D^op) (X^op) O E E' V'.

Definition coend_interchange
  (V : Coend coend_outer) (V' : @Coend D X swapped_outer) :
  coend_obj V ≅[X] coend_obj V'.
Proof.
  pose (e := @end_interchange (C^op) (D^op) (X^op) O E E' V V').
  exact (@Build_Isomorphism X _ _ (from e) (to e) (iso_to_from e) (iso_from_to e)).
Defined.
Lemma coend_interchange_inj
  (V : Coend coend_outer) (V' : @Coend D X swapped_outer)
  (c : C) (d : D) :
  to (coend_interchange V V') ∘ (@coend_inj _ _ _ V c ∘
    @wedge_map _ _ _ (@end_wedge _ _ _ (E (c,c))) d) ≈
    @coend_inj _ _ _ V' d ∘ @wedge_map _ _ _ (@end_wedge _ _ _ (E' (d,d))) c.
Proof.
  exact (@end_fubini_leg (C^op) (D^op) (X^op) O E
    (@unswap_end (C^op) (D^op) (X^op) O
      (@fubini_double_end (D^op) (C^op) (X^op) S E' V')) V c d).
Qed.
End CoendDual.

(** Specialization to completeness at the universes of the small indices. *)
Section CompleteTarget.
Context {C D : Category} {X : Category} (CX : @Complete X).
Context (H : (C ∏ D)^op ∏ (C ∏ D) ⟶ X).

Definition complete_inner_ends (z : C^op ∏ C) : End (fibre (fubini_reindex H) z) :=
  complete_has_ends CX (fibre (fubini_reindex H) z).

Definition complete_end_fubini :
  Wedge_to_obj _ (@end_wedge _ _ _ (complete_has_ends CX H)) ≅[X]
    Wedge_to_obj _ (@end_wedge _ _ _ (complete_has_ends CX (fubini_outer H complete_inner_ends))) :=
  end_fubini H complete_inner_ends (complete_has_ends CX H)
    (complete_has_ends CX (fubini_outer H complete_inner_ends)).
End CompleteTarget.
