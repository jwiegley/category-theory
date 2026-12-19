Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Morphisms.Stability.
Require Import Category.Construction.Opposite.
Require Import Category.Structure.Initial.
Require Import Category.Structure.Terminal.
Require Import Category.Structure.Cartesian.
Require Import Category.Structure.Cocartesian.
Require Import Category.Structure.Pullback.
Require Import Category.Structure.Pushout.
Require Import Category.Structure.Pullback.Reduction.

(** * Pushouts over an initial object and coproducts

    Fong and Spivak, Seven Sketches in Compositionality, Example 6.27 and
    Exercise 6.28 (https://arxiv.org/abs/1803.05316), give three steps:
    the coproduct square commutes by initiality; the copairing is its unique
    mediator; and a pushout over the initial object is itself a coproduct.
    [coproduct_initial_square], [coproduct_initial_mediator] and
    [pushout_over_initial_is_coproduct] name those steps separately.

    The first direction accepts an arbitrary apex-pinned coproduct, represented
    by the existing [IsCartesianProduct] in [C^op]; no globally chosen binary
    coproducts are needed.  The converse reuses [product_of_pullback] in
    [Structure/Pullback/Reduction.v], applied to [C^op] after converting the
    bundled pushout to its apex-pinned square.  Thus the iff states existence
    of either structure, without a [Cocartesian] hypothesis.  When a global
    coproduct exists, [pushout_coproduct_iso_any] has both injection laws;
    [pushout_coproduct_iso] specializes to a globally selected coproduct;
    the dual [pullback_product_iso_any] has both projection laws and the
    corresponding selected-product specialization.  The dual
    existence statements are read through [C^op], not reproved.

    The selected-coproduct wrapper repackages the existing [Cartesian] fields
    into [IsCartesianProduct] inline.  The same packaging is provided as
    [cartesian_IsCartesianProduct] in [Functor/Hom/Limit.v]; that higher
    functor layer is not imported solely for this field repackaging.  No new
    product or coproduct record is introduced.  Morphism comparisons use
    [≈]; equivalence of witnesses is not Leibniz equality of records. *)

Section ArbitraryCoproduct.
Context {C : Category} `{I : @Initial C} {x y P : C}.
Context (K : @IsCartesianProduct (C^op) x y P).

Lemma coproduct_initial_square :
  (@exl' (C^op) x y P K) ∘[C] (@zero C I x) ≈
  (@exr' (C^op) x y P K) ∘[C] (@zero C I y).
Proof. apply zero_unique. Qed.

Lemma coproduct_initial_mediator {Q : C} (u : x ~> Q) (v : y ~> Q) :
  ∃! h : P ~> Q,
    h ∘[C] (@exl' (C^op) x y P K) ≈ u ∧ h ∘[C] (@exr' (C^op) x y P K) ≈ v.
Proof.
  unshelve econstructor.
  - exact (@fork' (C^op) x y P K Q u v).
  - split.
    + exact (@exl'_fork (C^op) Q x y P K u v).
    + exact (@exr'_fork (C^op) Q x y P K u v).
  - intros h [H1 H2]; symmetry.
    exact (snd (@ump_product (C^op) x y P K Q u v h) (H1, H2)).
Defined.

Definition coproduct_is_pushout_over_initial :
  @IsPushout C (@initial_obj C I) x y (@zero C I x) (@zero C I y).
Proof using Type K.
  unshelve econstructor.
  - exact P.
  - exact (@exl' (C^op) x y P K).
  - exact (@exr' (C^op) x y P K).
  - apply coproduct_initial_square.
  - intros Q q1 q2 _; exact (coproduct_initial_mediator q1 q2).
Defined.
End ArbitraryCoproduct.

Section Converse.
Context {C : Category} `{I : @Initial C} {x y : C}.
Lemma pushout_over_initial_is_coproduct
  (P : @IsPushout C (@initial_obj C I) x y (@zero C I x) (@zero C I y)) :
  @IsCartesianProduct (C^op) x y (pushout_apex P).
Proof.
  exact (@product_of_pullback (C^op) I x y (pushout_apex P)
    (pushout_in1 P) (pushout_in2 P) (pullback_is_pullback _ _ P)).
Defined.
End Converse.

(** The comparison needs only this one coproduct, not a global
    [Cocartesian] structure.  [pullback_transport] also records both
    injection equations. *)
Section ArbitraryComparison.
Context {C : Category} `{I : @Initial C} {x y Q : C}.
Context (K : @IsCartesianProduct (C^op) x y Q).
Context (P : @IsPushout C (@initial_obj C I) x y (@zero C I x) (@zero C I y)).

Definition pushout_coproduct_transport_any :=
  @pullback_transport (C^op) x y (@initial_obj C I) (@zero C I x) (@zero C I y)
    (coproduct_is_pushout_over_initial K) P.

Definition pushout_coproduct_iso_any : pushout_apex P ≅ Q :=
  iso_sym (@Isomorphism_Opposite (C^op) Q (pushout_apex P)
    (transport_iso pushout_coproduct_transport_any)).

Lemma pushout_coproduct_iso_any_in1 :
  to pushout_coproduct_iso_any ∘[C] pushout_in1 P ≈[C] @exl' (C^op) x y Q K.
Proof. exact (transport_fst pushout_coproduct_transport_any). Qed.
Lemma pushout_coproduct_iso_any_in2 :
  to pushout_coproduct_iso_any ∘[C] pushout_in2 P ≈[C] @exr' (C^op) x y Q K.
Proof. exact (transport_snd pushout_coproduct_transport_any). Qed.
End ArbitraryComparison.

Section Chosen.
Context {C : Category} `{I : @Initial C} `{S : @Cocartesian C}.
Local Definition chosen_coproduct_data (x y : C) :
  @IsCartesianProduct (C^op) x y (x + y)%object :=
  @Build_IsCartesianProduct (C^op) x y (x + y)%object
    (fun a => @fork (C^op) S a x y) (@exl (C^op) S x y) (@exr (C^op) S x y)
    (fun a => @fork_respects (C^op) S a x y)
    (fun a => @ump_products (C^op) S a x y).

Definition chosen_coproduct_is_pushout (x y : C) :
  @IsPushout C (@initial_obj C I) x y (@zero C I x) (@zero C I y) :=
  @coproduct_is_pushout_over_initial C I x y (x + y)%object (chosen_coproduct_data x y).
End Chosen.

Section Compare.
Context {C : Category} `{I : @Initial C} `{S : @Cocartesian C}.
Context {x y : C}.
Definition pushout_coproduct_transport
  (P : @IsPushout C (@initial_obj C I) x y (@zero C I x) (@zero C I y)) :=
  @pushout_coproduct_transport_any C I x y (x + y)%object (chosen_coproduct_data x y) P.

Definition pushout_coproduct_iso
  (P : @IsPushout C (@initial_obj C I) x y (@zero C I x) (@zero C I y)) :
  pushout_apex P ≅ (x + y)%object :=
  @pushout_coproduct_iso_any C I x y (x + y)%object (chosen_coproduct_data x y) P.

Lemma pushout_coproduct_iso_in1
  (P : @IsPushout C (@initial_obj C I) x y (@zero C I x) (@zero C I y)) :
  to (pushout_coproduct_iso P) ∘ pushout_in1 P ≈ inl.
Proof. exact (@pushout_coproduct_iso_any_in1 C I x y (x + y)%object (chosen_coproduct_data x y) P). Qed.
Lemma pushout_coproduct_iso_in2
  (P : @IsPushout C (@initial_obj C I) x y (@zero C I x) (@zero C I y)) :
  to (pushout_coproduct_iso P) ∘ pushout_in2 P ≈ inr.
Proof. exact (@pushout_coproduct_iso_any_in2 C I x y (x + y)%object (chosen_coproduct_data x y) P). Qed.

End Compare.

Definition product_is_pullback_over_terminal {C : Category}
  (T : @Terminal C) (S : @Cartesian C) (x y : C) :
  @Pullback C x y (@terminal_obj C T) (@one C T x) (@one C T y) :=
  @chosen_coproduct_is_pushout (C^op) T S x y.

Definition pullback_over_terminal_is_product {C : Category}
  (T : @Terminal C) {x y : C}
  (P : @Pullback C x y (@terminal_obj C T) (@one C T x) (@one C T y)) :
  @IsCartesianProduct C x y (Pull _ _ P) :=
  @pushout_over_initial_is_coproduct (C^op) T x y P.

Definition initial_pushout_iff_coproduct {C : Category}
  (I : @Initial C) (x y : C) :
  @IsPushout C (@initial_obj C I) x y (@zero C I x) (@zero C I y) ↔
  { P : C & @IsCartesianProduct (C^op) x y P } :=
  ((fun P => (pushout_apex P; @pushout_over_initial_is_coproduct C I x y P)),
   (fun K => @coproduct_is_pushout_over_initial C I x y (`1 K) (`2 K))).

Definition terminal_pullback_iff_product {C : Category}
  (T : @Terminal C) (x y : C) :
  @Pullback C x y (@terminal_obj C T) (@one C T x) (@one C T y) ↔
  { P : C & @IsCartesianProduct C x y P } :=
  @initial_pushout_iff_coproduct (C^op) T x y.

Section ArbitraryPullbackComparison.
Context {C : Category} (T : @Terminal C) {x y Q : C}.
Context (K : @IsCartesianProduct C x y Q).
Context (P : @Pullback C x y (@terminal_obj C T) (@one C T x) (@one C T y)).

Definition pullback_product_transport_any :=
  @pullback_transport C x y (@terminal_obj C T) (@one C T x) (@one C T y)
    P (@coproduct_is_pushout_over_initial (C^op) T x y Q K).
Definition pullback_product_iso_any : Pull _ _ P ≅ Q :=
  transport_iso pullback_product_transport_any.
Lemma pullback_product_iso_any_fst :
  @exl' C x y Q K ∘[C] to pullback_product_iso_any ≈[C] pullback_fst _ _ P.
Proof. exact (transport_fst pullback_product_transport_any). Qed.
Lemma pullback_product_iso_any_snd :
  @exr' C x y Q K ∘[C] to pullback_product_iso_any ≈[C] pullback_snd _ _ P.
Proof. exact (transport_snd pullback_product_transport_any). Qed.
End ArbitraryPullbackComparison.

Section PullbackComparison.
Context {C : Category} (T : @Terminal C) (S : @Cartesian C) {x y : C}.
Definition pullback_product_transport
  (P : @Pullback C x y (@terminal_obj C T) (@one C T x) (@one C T y)) :=
  @pullback_product_transport_any C T x y (@product_obj C S x y)
    (@chosen_coproduct_data (C^op) S x y) P.
Definition pullback_product_iso
  (P : @Pullback C x y (@terminal_obj C T) (@one C T x) (@one C T y)) :
  Pull _ _ P ≅ @product_obj C S x y :=
  @pullback_product_iso_any C T x y (@product_obj C S x y)
    (@chosen_coproduct_data (C^op) S x y) P.
Lemma pullback_product_iso_fst
  (P : @Pullback C x y (@terminal_obj C T) (@one C T x) (@one C T y)) :
  @exl C S x y ∘ to (pullback_product_iso P) ≈ pullback_fst _ _ P.
Proof. exact (@pullback_product_iso_any_fst C T x y (@product_obj C S x y)
  (@chosen_coproduct_data (C^op) S x y) P). Qed.
Lemma pullback_product_iso_snd
  (P : @Pullback C x y (@terminal_obj C T) (@one C T x) (@one C T y)) :
  @exr C S x y ∘ to (pullback_product_iso P) ≈ pullback_snd _ _ P.
Proof. exact (@pullback_product_iso_any_snd C T x y (@product_obj C S x y)
  (@chosen_coproduct_data (C^op) S x y) P). Qed.

End PullbackComparison.

Section LegReadback.
Context {C : Category} `{I : @Initial C} {x y P : C}.
Context (K : @IsCartesianProduct (C^op) x y P).
Lemma coproduct_pushout_in1 :
  pushout_in1 (coproduct_is_pushout_over_initial K) ≈ @exl' (C^op) x y P K.
Proof. reflexivity. Qed.
Lemma coproduct_pushout_in2 :
  pushout_in2 (coproduct_is_pushout_over_initial K) ≈ @exr' (C^op) x y P K.
Proof. reflexivity. Qed.
End LegReadback.

Section ConverseReadback.
Context {C : Category} `{I : @Initial C} {x y : C}.
Context (P : @IsPushout C (@initial_obj C I) x y (@zero C I x) (@zero C I y)).
Lemma pushout_coproduct_in1 :
  @exl' (C^op) x y (pushout_apex P) (pushout_over_initial_is_coproduct P) ≈ pushout_in1 P.
Proof. reflexivity. Qed.
Lemma pushout_coproduct_in2 :
  @exr' (C^op) x y (pushout_apex P) (pushout_over_initial_is_coproduct P) ≈ pushout_in2 P.
Proof. reflexivity. Qed.
End ConverseReadback.

(** Reconstructing a coproduct witness through its pushout preserves both
    injections, the existing setoid on [IsCartesianProduct].  No equality
    of proof-bearing records is claimed. *)
Lemma coproduct_pushout_roundtrip {C : Category} (I : @Initial C)
  {x y P : C} (K : @IsCartesianProduct (C^op) x y P) :
  @equiv _ (@CartesianProductStructuresEquiv (C^op) x y P)
    (@pushout_over_initial_is_coproduct C I x y
      (@coproduct_is_pushout_over_initial C I x y P K)) K.
Proof. split; reflexivity. Qed.

Lemma product_pullback_roundtrip {C : Category} (T : @Terminal C)
  {x y P : C} (K : @IsCartesianProduct C x y P) :
  @equiv _ (@CartesianProductStructuresEquiv C x y P)
    (@pullback_over_terminal_is_product C T x y
      (@coproduct_is_pushout_over_initial (C^op) T x y P K)) K.
Proof. exact (@coproduct_pushout_roundtrip (C^op) T x y P K). Qed.
