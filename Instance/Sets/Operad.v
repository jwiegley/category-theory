Require Import Stdlib.Lists.List.
Require Stdlib.Logic.Eqdep.
Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Multicategory.
Require Import Category.Theory.Multicategory.Functor.
Require Import Category.Theory.Multicategory.Representable.
Require Import Category.Theory.Multicategory.Endomorphism.
Require Import Category.Structure.Cartesian.
Require Import Category.Structure.Terminal.
Require Import Category.Structure.Monoidal.Internal.Product.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Cartesian.

Import ListNotations.

(** * The many-coloured operad of sets

    Fong and Spivak, Seven Sketches in Compositionality, Rough Definition
    6.91 and Example 6.93 (printed pp. 213–215).  Colours are all objects
    of [Sets]; operations are proper functions on heterogeneous tuples,
    compared pointwise.  The empty product is the singleton, so the
    identity drops a trailing unit.  Symmetry has the witness-indexed
    meaning of [Multicategory].

    Direct product recursion (route (a) of #878) computes substitution
    without casts, but the class still requires [mcast_id] for arbitrary
    loops.  Reusing the derived [mcast_proof_irrel] (route (b))
    presupposes that very field.  [Sets_cast_forces_UIP] shows that even
    a custom recasting function with that one law implies UIP.  We reuse
    the cartesian representable construction with its explicit list UIP
    premise, discharging it only for the concrete instance by the stdlib
    [Eqdep.EqdepTheory.UIP].  This does not weaken the general construction.
    The qualification matters: the short name [EqdepTheory.UIP] can
    resolve to the stronger proof-irrelevance donor instead.

    On Rocq 9.3, [Print Assumptions] reports only [Eqdep.Eq_rect_eq.eq_rect_eq]
    for [SetsOperad], its four clauses, [EndOperad_inclusion],
    [EndOperad_is_SetsOperad_at] and
    [EndOperad_inclusion_map].  The obstruction and all three [_with_UIP]
    constructions are closed under the global context. *)

Local Abbreviation sets_tensor := (@CC_Monoidal Sets Sets_Cartesian Sets_Terminal).
Local Abbreviation sets_sym := (@CC_SymmetricMonoidal Sets Sets_Cartesian Sets_Terminal).
Local Abbreviation realize := (fun X : Sets => X).

(** The cartesian right fold: [SetsTuple []] is the singleton and
    [SetsTuple (X :: Γ)] is [X × SetsTuple Γ], both by conversion. *)
Definition SetsTuple (Γ : list Sets) : Sets :=
  @tfold Sets sets_tensor Sets realize Γ.

Section CastObstruction.

Variable recast : ∀ (Γ Δ : list Sets) (Y : Sets), Γ = Δ →
  (SetsTuple Γ ~{Sets}~> Y) → (SetsTuple Δ ~{Sets}~> Y).
Variable loop : ∀ Γ Y (e : Γ = Γ) f, recast Γ Γ Y e f ≈ f.

(** Test on the discrete setoid of paths.  Moving the domain of the
    singleton projection back from [y] to [x] and evaluating it at
    reflexivity recovers the path itself, by path induction. *)
Local Definition paths {A : Type} (x y : A) : Sets :=
  {| carrier := x = y; is_setoid := eq_Setoid (x = y) |}.

Local Lemma recast_path {A : Type} {x y : A} (p : x = y) :
  recast [paths x y] [paths x x] (paths x y)
    (f_equal (fun z => [paths x z]) (eq_sym p)) exl (eq_refl, ttt) = p.
Proof using loop.
  destruct p. exact (loop [paths x x] (paths x x) eq_refl exl (eq_refl, ttt)).
Qed.

Lemma Sets_cast_forces_UIP {A : Type} (x y : A) (p q : x = y) : p = q.
Proof using loop.
  destruct q. rewrite <- (recast_path p).
  exact (loop [paths x x] (paths x x) _ exl (eq_refl, ttt)).
Qed.

End CastObstruction.

Definition SetsOperad_with_UIP
  (luip : ∀ (Γ Δ : list Sets) (p q : Γ = Δ), p = q) : Multicategory :=
  @RepresentableMulticategory Sets sets_sym luip.

Definition SetsOperad := SetsOperad_with_UIP (Eqdep.EqdepTheory.UIP _).

Lemma SetsOperad_types : @mobj SetsOperad = obj[Sets].
Proof. reflexivity. Qed.

Lemma SetsOperad_operations (Γ : list Sets) (Y : Sets) :
  @mhom SetsOperad Γ Y = (SetsTuple Γ ~{Sets}~> Y).
Proof. reflexivity. Qed.

Definition tuple_append (Γ Δ : list Sets) :
  (SetsTuple Γ × SetsTuple Δ)%object ~{Sets}~> SetsTuple (Γ ++ Δ) :=
  @tfold_app_from Sets sets_tensor Sets realize Γ Δ.

Lemma tuple_append_nil (Δ : list Sets) (y : SetsTuple Δ) :
  tuple_append [] Δ (ttt, y) ≈ y.
Proof. reflexivity. Qed.

Lemma tuple_append_cons (X : Sets) (Γ Δ : list Sets)
  (x : X) (xs : SetsTuple Γ) (ys : SetsTuple Δ) :
  tuple_append (X :: Γ) Δ ((x, xs), ys) ≈ (x, tuple_append Γ Δ (xs, ys)).
Proof. reflexivity. Qed.

Lemma SetsOperad_identity (X : Sets) (x : X) :
  @mid SetsOperad X (x, ttt) ≈ x.
Proof. reflexivity. Qed.

(** The distinguished slot is immediately after [Γ]; its input is the
    value of [f] on the entire block [ws].  Any block may be empty. *)
Lemma SetsOperad_substitution (Γ Δ Λ : list Sets) (X Y : Sets)
  (g : @mhom SetsOperad (Γ ++ X :: Λ) Y) (f : @mhom SetsOperad Δ X)
  (xs : SetsTuple Γ) (ws : SetsTuple Δ) (ys : SetsTuple Λ) :
  @mcomp SetsOperad Γ Λ Δ X Y g f
    (tuple_append Γ (Δ ++ Λ) (xs, tuple_append Δ Λ (ws, ys))) ≈
  g (tuple_append Γ (X :: Λ) (xs, (f ws, ys))).
Proof.
  apply (proper_morphism g). clear g.
  induction Γ as [|A Γ IH].
  - exact (proper_morphism (split f (id[SetsTuple Λ])) _ _
      (@tfold_app_to_from Sets sets_tensor Sets realize Δ Λ (ws, ys))).
  - split; [reflexivity|]. apply (IH (snd xs)).
Qed.

(** ** The full one-coloured sub-operad at X

    [EndOperad] takes powers indexed by length, while [SetsOperad]
    folds the list itself.  [constant_tuple] identifies them factor by
    factor, without equating objects or assuming function extensionality. *)
Section ConstantColour.
Context (X : Sets).
Local Abbreviation colour := (fun _ : poly_unit => X).

Fixpoint constant_tuple (Γ : list poly_unit) :
  @Isomorphism Sets (SetsTuple (map colour Γ)) (pow X (length Γ)) :=
  match Γ with
  | [] => iso_id
  | _ :: Γ' => @prod_respects_iso Sets _ X X iso_id _ _ (constant_tuple Γ')
  end.

Local Abbreviation pack Γ := (to (constant_tuple Γ)).
Local Abbreviation tuple_cast := (@tcast Sets sets_tensor Sets realize _ _).
Local Abbreviation tuple_split := (@tfold_app_to Sets sets_tensor Sets realize).

Context (luip : ∀ (Γ Δ : list Sets) (p q : Γ = Δ), p = q).

Local Lemma tuple_cast_head {Γ Δ : list Sets} (e : Γ = Δ)
  (p : X :: Γ = X :: Δ) :
  tuple_cast p ≈ second (z:=X) (tuple_cast e).
Proof using luip.
  rewrite (luip _ _ p (f_equal (cons X) e)).
  exact (@tcast_cons Sets sets_tensor Sets realize X Γ Δ e).
Qed.

(** Splitting a constant-colour tuple before or after packing it into a
    power gives the same pair.  The boundary proofs need not compute. *)
Local Lemma pack_split (Γ Δ : list poly_unit)
  (e : length (Γ ++ Δ) = (length Γ + length Δ)%nat)
  (z : map colour Γ ++ map colour Δ = map colour (Γ ++ Δ)) :
  pow_split X (length Γ) (length Δ) ∘ pow_cast X e ∘ pack (Γ ++ Δ) ∘ tuple_cast z
    ≈ split (pack Γ) (pack Δ) ∘ tuple_split (map colour Γ) (map colour Δ).
Proof using luip.
  induction Γ as [|a Γ IH].
  - change (length Δ = length Δ) in e.
    change (map colour Δ = map colour Δ) in z.
    rewrite (luip _ _ z eq_refl), pow_cast_refl. intro xs. split; reflexivity.
  - rewrite (pow_cast_S X (len_app Γ Δ) e),
      (tuple_cast_head (eq_sym (map_app_t colour Γ Δ)) z).
    intro xs.
    specialize (IH (len_app Γ Δ) (eq_sym (map_app_t colour Γ Δ)) (snd xs)).
    split; [split; [reflexivity | exact (fst IH)] | exact (snd IH)].
Qed.

(** The two zipper operations commute with packing: only the chosen
    slot is changed, using [pack_split] once at the end of the prefix. *)
Local Lemma pack_graft (Γ Δ Λ : list poly_unit) (b : poly_unit)
  (g : pow X (length Δ) ~{Sets}~> X)
  (e : length (Γ ++ Δ ++ Λ) = (length Γ + (length Δ + length Λ))%nat)
  (d : length (Γ ++ b :: Λ) = (length Γ + S (length Λ))%nat)
  (z : map colour Γ ++ map colour Δ ++ map colour Λ = map colour (Γ ++ Δ ++ Λ))
  (w : map colour Γ ++ X :: map colour Λ = map colour (Γ ++ b :: Λ)) :
  graft X (length Γ) (length Δ) (length Λ) g ∘ pow_cast X e
      ∘ pack (Γ ++ Δ ++ Λ) ∘ tuple_cast z
    ≈ pow_cast X d ∘ pack (Γ ++ b :: Λ) ∘ tuple_cast w
      ∘ @msplice Sets sets_tensor Sets realize (map colour Γ) (map colour Λ)
          (map colour Δ) X (g ∘ pack Δ).
Proof using luip.
  induction Γ as [|a Γ IH].
  - change (S (length Λ) = S (length Λ)) in d.
    change (X :: map colour Λ = X :: map colour Λ) in w.
    rewrite (luip _ _ w eq_refl), (pow_cast_refl X d).
    intro xs.
    exact (proper_morphism (first (z:=pow X (length Λ)) g) _ _
      (pack_split Δ Λ e z xs)).
  - pose (z' := mf_eq_splice colour Γ Δ Λ).
    pose (w' := eq_sym (mf_eq_slot colour Γ Λ b)).
    rewrite (pow_cast_S X (len_splice Γ Δ Λ) e), (pow_cast_S X (len_zip Γ Λ b) d),
      (tuple_cast_head z' z), (tuple_cast_head w' w).
    intro xs. split; [reflexivity|].
    exact (IH (len_splice Γ Δ Λ) (len_zip Γ Λ b) z' w' (snd xs)).
Qed.

Local Lemma pack_perm {Γ Δ : list poly_unit} (p : tperm Γ Δ) :
  perm_act X p ∘ pack Δ ≈
  pack Γ ∘ @perm_arrow Sets sets_sym Sets realize _ _ (perm_map colour p).
Proof.
  induction p as [|a Γ Δ p IH|a b Γ|Γ Δ Λ p IHp q IHq].
  - reflexivity.
  - intro xs. split; [reflexivity | exact (IH (snd xs))].
  - intro xs. split; [reflexivity|]. split; reflexivity.
  - intro xs. transitivity (perm_act X p
      (pack Δ (@perm_arrow Sets sets_sym Sets realize _ _ (perm_map colour q) xs))).
    + exact (proper_morphism (perm_act X p) _ _ (IHq xs)).
    + exact (IHp (@perm_arrow Sets sets_sym Sets realize _ _ (perm_map colour q) xs)).
Qed.

Local Lemma power_cancel {m n : nat} (e : m = n) :
  pow_cast X (eq_sym e) ∘ pow_cast X e ≈ id.
Proof. destruct e. reflexivity. Qed.

Local Abbreviation target := (SetsOperad_with_UIP luip).

Local Lemma tuple_recast {Γ Δ : list Sets} (e : Γ = Δ)
  (f : SetsTuple Γ ~{Sets}~> X) :
  @mcast target Γ Δ X e f ≈ f ∘ tuple_cast (eq_sym e).
Proof. destruct e. reflexivity. Qed.

(** Precomposition with the packing isomorphism preserves identity,
    substitution (for arbitrary boundary proofs) and the symmetric action. *)
Definition EndOperad_inclusion_with_UIP : MultiFunctor (EndOperad X) target.
Proof.
  refine (@Build_MultiFunctor (EndOperad X) target colour
    (fun Γ c f => f ∘ pack Γ) _ _ _ _).
  - intros Γ c f g H xs. exact (H (pack Γ xs)).
  - intros a xs. reflexivity.
  - intros Γ Λ Δ b c f g ez es.
    symmetry. apply (snd (mcast_flip _ _ _)).
    rewrite !tuple_recast.
    intro xs. symmetry. apply (proper_morphism f).
    pose proof (pack_graft Γ Δ Λ b g (len_splice Γ Δ Λ) (len_zip Γ Λ b)
      (eq_sym (eq_sym es)) (eq_sym ez) xs) as H.
    refine (transitivity
      (proper_morphism (pow_cast X (eq_sym (len_zip Γ Λ b))) _ _ H) _).
    apply (power_cancel (len_zip Γ Λ b)).
  - intros Γ Δ c p f xs. exact (proper_morphism f _ _ (pack_perm p xs)).
Defined.

(** Full faithfulness in every arity, including zero.  The forward map
    is the multifunctor itself; the inverse unpacks the power. *)
Definition EndOperad_at_with_UIP (Γ : list poly_unit) (c : poly_unit) :
  @mhom (EndOperad X) Γ c ≊ @mhom target (map colour Γ) X.
Proof.
  refine (@Build_Isomorphism Sets {| carrier := @mhom (EndOperad X) Γ c |}
    {| carrier := @mhom target (map colour Γ) X |}
    {| morphism := @mf_map _ _ EndOperad_inclusion_with_UIP Γ c |}
    {| morphism := fun g => g ∘ from (constant_tuple Γ);
       proper_morphism := fun g g' H xs => H (from (constant_tuple Γ) xs) |} _ _).
  - intros g xs. exact (proper_morphism g _ _ (iso_from_to (constant_tuple Γ) xs)).
  - intros f xs. exact (proper_morphism f _ _ (iso_to_from (constant_tuple Γ) xs)).
Defined.

End ConstantColour.

Definition EndOperad_inclusion (X : Sets) : MultiFunctor (EndOperad X) SetsOperad :=
  EndOperad_inclusion_with_UIP X (Eqdep.EqdepTheory.UIP _).

Definition EndOperad_is_SetsOperad_at (X : Sets) (Γ : list poly_unit) (c : poly_unit) :
  @mhom (EndOperad X) Γ c ≊ @mhom SetsOperad (map (fun _ => X) Γ) X :=
  EndOperad_at_with_UIP X (Eqdep.EqdepTheory.UIP _) Γ c.

Lemma EndOperad_inclusion_map (X : Sets) (Γ : list poly_unit) (c : poly_unit)
  (f : @mhom (EndOperad X) Γ c) :
  to (EndOperad_is_SetsOperad_at X Γ c) f ≈ mf_map (EndOperad_inclusion X) f.
Proof. reflexivity. Qed.
