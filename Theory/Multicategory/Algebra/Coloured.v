Require Import Stdlib.Lists.List.
Require Import Category.Lib.
Require Import Category.Lib.Setoid.Propositional.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Multicategory.
Require Import Category.Theory.Multicategory.Functor.
Require Import Category.Theory.Multicategory.Representable.
Require Import Category.Theory.Multicategory.Endomorphism.
Require Import Category.Theory.Multicategory.Operad.
Require Import Category.Theory.Multicategory.Algebra.
Require Import Category.Structure.Cartesian.
Require Import Category.Structure.Monoidal.Internal.Product.
Require Import Category.Construction.Product.Indexed.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Cartesian.
Require Import Category.Instance.Sets.Operad.
Require Import Category.Instance.CMon.

Import ListNotations.

(** * Algebras for coloured operads

    Fong and Spivak, Seven Sketches in Compositionality, §6.5.3,
    Definition 6.99 (printed p. 217).  An algebra is a multifunctor
    into the operad of sets.  Its object map assigns a set of fillers
    to each box type.  Each operation assembles a tuple of fillers into
    one filler at its output type.  We use the witness-indexed symmetry
    of [Multicategory] and keep the list UIP premise of Instance/Sets/Operad.v
    explicit throughout, including in the comparison at one colour. *)

Definition ColouredOperadAlgebra (M : Multicategory)
  (luip : ∀ (Γ Δ : list Sets) (p q : Γ = Δ), p = q) : Type :=
  MultiFunctor M (SetsOperad_with_UIP luip).

Section Actions.
Context {M : Multicategory}.
Local Abbreviation tensor := (@CC_Monoidal Sets Sets_Cartesian Sets_Terminal).
Local Abbreviation symmetric := (@CC_SymmetricMonoidal Sets Sets_Cartesian Sets_Terminal).
Local Abbreviation realize := (fun X : Sets => X).

(** Splice a tuple operation into the slot after the prefix [Γ].
    The two reindexings only distribute [map] over concatenation. *)
Definition tuple_graft (X : @mobj M → Sets) (Γ Λ Δ : list (@mobj M))
  (b : @mobj M) (g : SetsTuple (map X Δ) ~{Sets}~> X b) :
  SetsTuple (map X (Γ ++ Δ ++ Λ)) ~{Sets}~> SetsTuple (map X (Γ ++ b :: Λ)) :=
  @tcast Sets tensor Sets realize _ _ (eq_sym (mf_eq_slot X Γ Λ b)) ∘
  @msplice Sets tensor Sets realize (map X Γ) (map X Λ) (map X Δ) (X b) g ∘
  @tcast Sets tensor Sets realize _ _ (eq_sym (mf_eq_splice X Γ Δ Λ)).

#[export] Instance tuple_graft_respects (X : @mobj M → Sets) Γ Λ Δ b :
  Proper (equiv ==> equiv) (tuple_graft X Γ Λ Δ b).
Proof.
  intros g h H. unfold tuple_graft.
  now rewrite (@msplice_respects Sets tensor Sets realize (map X Γ) (map X Λ)
    (map X Δ) (X b) g h H).
Qed.

Record ColouredOperadAction : Type := {
  colour_carrier : @mobj M → Sets;
  coloured_oact {Γ c} : @mhom M Γ c →
    (SetsTuple (map colour_carrier Γ) ~{Sets}~> colour_carrier c);
  coloured_oact_respects {Γ c} : Proper (equiv ==> equiv) (@coloured_oact Γ c);
  coloured_oact_id (a : @mobj M) : coloured_oact (mid a) ≈ exl;
  coloured_oact_comp {Γ Λ Δ b c} (f : @mhom M (Γ ++ b :: Λ) c) (g : mhom Δ b) :
    coloured_oact (mcomp f g) ≈
      coloured_oact f ∘ tuple_graft colour_carrier Γ Λ Δ b (coloured_oact g);
  coloured_oact_sym {Γ Δ c} (p : tperm Γ Δ) (f : @mhom M Γ c) :
    coloured_oact (msym p f) ≈ coloured_oact f ∘
      @perm_arrow Sets symmetric Sets realize _ _ (perm_map colour_carrier p)
}.

Context (luip : ∀ (Γ Δ : list Sets) (p q : Γ = Δ), p = q).
Local Abbreviation target := (SetsOperad_with_UIP luip).

Definition coloured_alg_act (A : ColouredOperadAlgebra M luip)
  {Γ c} (f : @mhom M Γ c) : SetsTuple (map (mf_obj A) Γ) ~{Sets}~> mf_obj A c :=
  mf_map A f.

#[export] Instance coloured_alg_act_respects (A : ColouredOperadAlgebra M luip) Γ c :
  Proper (equiv ==> equiv) (@coloured_alg_act A Γ c) := @mf_map_respects M target A Γ c.

Definition Build_ColouredOperadAlgebra (α : ColouredOperadAction) :
  ColouredOperadAlgebra M luip.
Proof.
  refine (@Build_MultiFunctor M target (colour_carrier α) (@coloured_oact α)
    (@coloured_oact_respects α) (coloured_oact_id α) _ (@coloured_oact_sym α)).
  intros Γ Λ Δ b c f g ez es.
  rewrite (luip _ _ ez (mf_eq_slot (colour_carrier α) Γ Λ b)),
    (luip _ _ es (mf_eq_splice (colour_carrier α) Γ Δ Λ)).
  cbn [mcast mcomp SetsOperad_with_UIP RepresentableMulticategory Fold_Multicategory].
  rewrite !mhcast_tcast. apply coloured_oact_comp.
Defined.

Lemma coloured_alg_act_Build (α : ColouredOperadAction) {Γ c} (f : @mhom M Γ c) :
  coloured_alg_act (Build_ColouredOperadAlgebra α) f ≈ coloured_oact α f.
Proof. reflexivity. Qed.

End Actions.

Arguments ColouredOperadAction M : clear implicits.
#[export] Existing Instance coloured_oact_respects.

(** ** The category of algebras

    Objects of the base are families of sets indexed by colours, arrows
    are families of proper functions, and equivalence is pointwise. *)
Definition ColourFamilies (M : Multicategory) := PiCat (fun _ : @mobj M => Sets).

Section AlgebraHoms.
Context {M : Multicategory}.

Fixpoint tuple_map {X Y : ColourFamilies M} (Γ : list (@mobj M))
  (h : X ~{ColourFamilies M}~> Y) : SetsTuple (map X Γ) ~{Sets}~> SetsTuple (map Y Γ) :=
  match Γ with
  | [] => id[SetsTuple []]
  | b :: Δ => Cartesian.split (h b) (tuple_map Δ h)
  end.

Lemma tuple_map_id (X : ColourFamilies M) (Γ : list (@mobj M)) :
  tuple_map Γ (id[X]) ≈ id.
Proof.
  induction Γ as [|b Γ IH]; [reflexivity|].
  intro xs. split; [reflexivity|exact (IH (snd xs))].
Qed.

Lemma tuple_map_comp {X Y Z : ColourFamilies M} (g : Y ~> Z) (h : X ~> Y)
  (Γ : list (@mobj M)) : tuple_map Γ (g ∘ h) ≈ tuple_map Γ g ∘ tuple_map Γ h.
Proof.
  induction Γ as [|b Γ IH]; [reflexivity|].
  intro xs. split; [reflexivity|exact (IH (snd xs))].
Qed.

#[export] Instance tuple_map_respects {X Y : ColourFamilies M} (Γ : list (@mobj M)) :
  Proper (equiv ==> equiv) (@tuple_map X Y Γ).
Proof.
  intros h k H. induction Γ as [|b Γ IH]; [reflexivity|].
  intro xs. split; [exact (H b (fst xs))|exact (IH (snd xs))].
Qed.

Context {luip : ∀ (Γ Δ : list Sets) (p q : Γ = Δ), p = q}.

Record ColouredOperadAlgebraHom (A B : ColouredOperadAlgebra M luip) := {
  coloured_alg_hom : mf_obj A ~{ColourFamilies M}~> mf_obj B;
  coloured_alg_commutes {Γ c} (f : @mhom M Γ c) :
    coloured_alg_hom c ∘ mf_map A f ≈ mf_map B f ∘ tuple_map Γ coloured_alg_hom
}.

End AlgebraHoms.

Arguments coloured_alg_hom {M luip A B} _.
Arguments coloured_alg_commutes {M luip A B} _ {Γ c} _.

Section Algebras.
Context (M : Multicategory) (luip : ∀ (Γ Δ : list Sets) (p q : Γ = Δ), p = q).

Local Obligation Tactic := idtac.

Program Definition ColouredOperadAlgebras : Category := {|
  obj := ColouredOperadAlgebra M luip;
  hom := ColouredOperadAlgebraHom;
  homset := fun _ _ => {| equiv := fun h k => coloured_alg_hom h ≈ coloured_alg_hom k |};
  id := fun _ => {| coloured_alg_hom := id |};
  compose := fun _ _ _ g h => {| coloured_alg_hom := coloured_alg_hom g ∘ coloured_alg_hom h |}
|}.
Next Obligation.
  intros A B. constructor.
  - intro h; reflexivity.
  - intros h k H; symmetry; exact H.
  - intros h k l H K; transitivity (coloured_alg_hom k); assumption.
Qed.
Next Obligation. intros. rewrite tuple_map_id. reflexivity. Qed.
Next Obligation.
  intros A B C g h Γ c f. rewrite tuple_map_comp.
  intro xs. refine (transitivity (proper_morphism (coloured_alg_hom g c) _ _
    (coloured_alg_commutes h f xs)) _).
  exact (coloured_alg_commutes g f (tuple_map Γ (coloured_alg_hom h) xs)).
Qed.
Next Obligation.
  intros A B C g g' Hg h h' Hh c. exact (compose_respects _ _ (Hg c) _ _ (Hh c)).
Qed.
Next Obligation. intros. intro c. reflexivity. Qed.
Next Obligation. intros. intro c. reflexivity. Qed.
Next Obligation. intros. intro c. reflexivity. Qed.
Next Obligation. intros. intro c. reflexivity. Qed.

Program Definition ColouredOperadAlgebras_forget : ColouredOperadAlgebras ⟶ ColourFamilies M := {|
  fobj := fun A => mf_obj A;
  fmap := fun _ _ h => coloured_alg_hom h
|}.
Next Obligation. intros A B h k H. exact H. Qed.
Next Obligation. intros. reflexivity. Qed.
Next Obligation. intros. reflexivity. Qed.

End Algebras.

(** ** Recovery at one colour

    We factor through [EndOperad_inclusion_with_UIP].  Its inverse on
    each hom-setoid takes care of the change from tuples to powers.
    The remaining issue is that a functor out of a one-coloured source
    is only *pointwise* constant on objects.  The following local
    argument reflects the three laws through the inclusion without
    identifying functions or assuming that a permutation is determined
    by its endpoints. *)
Section Factor.
Context {M N P : Multicategory} (I : MultiFunctor N P).
Context (back : ∀ Γ c, @mhom P (map (mf_obj I) Γ) (mf_obj I c) → @mhom N Γ c)
  (section_map : ∀ Γ c f, mf_map I (back Γ c f) ≈ f)
  (reflect : ∀ Γ c (f g : @mhom N Γ c), mf_map I f ≈ mf_map I g → f ≈ g).

Section Lift.
Context (F : MultiFunctor M P) (φ : @mobj M → @mobj N)
  (e : ∀ a, mf_obj F a = mf_obj I (φ a)).

(* A transparent cons congruence makes the transport compute on the
   skip and swap constructors of a permutation. *)
Local Definition factor_cons {a b : @mobj P} {Γ Δ : list (@mobj P)}
  (p : a = b) (q : Γ = Δ) : a :: Γ = b :: Δ.
Proof. destruct p, q. reflexivity. Defined.

Local Fixpoint factor_ctx (Γ : list (@mobj M)) :
  map (mf_obj F) Γ = map (mf_obj I) (map φ Γ) :=
  match Γ with
  | [] => eq_refl
  | a :: Δ => factor_cons (e a) (factor_ctx Δ)
  end.

Local Definition factor_map {Γ c} (f : @mhom M Γ c) : @mhom N (map φ Γ) (φ c) :=
  back _ _ (mcast (factor_ctx Γ) (mtarget_cast (e c) (mf_map F f))).

Local Lemma factor_image {Γ c} (f : @mhom M Γ c) :
  mf_map I (factor_map f) ≈ mcast (factor_ctx Γ) (mtarget_cast (e c) (mf_map F f)).
Proof using section_map. apply section_map. Qed.

Local Lemma factor_identity {a b : @mobj P} (p : a = b) (z : [a] = [b]) :
  mcast z (mtarget_cast p (mid a)) ≈ mid b.
Proof. destruct p. apply mcast_id. Qed.

Local Lemma factor_splice {Γ Γ' Λ Λ' Δ Δ' T Z : list (@mobj P)}
  {b b' c c' : @mobj P} (eΓ : Γ = Γ') (eΛ : Λ = Λ') (eΔ : Δ = Δ')
  (eb : b = b') (ec : c = c') (z : Z = Γ ++ b :: Λ) (z' : Z = Γ' ++ b' :: Λ')
  (s : Γ ++ Δ ++ Λ = T) (s' : Γ' ++ Δ' ++ Λ' = T) (f : mhom Z c) (g : mhom Δ b) :
  mcast s (mtarget_cast ec (mcomp (mcast z f) g)) ≈
  mcast s' (mcomp (mcast z' (mtarget_cast ec f)) (mcast eΔ (mtarget_cast eb g))).
Proof.
  destruct eΓ, eΛ, eΔ, eb, ec. cbn [mtarget_cast].
  rewrite (mcast_proof_irrel z z'), (mcast_proof_irrel s s'), mcast_id. reflexivity.
Qed.

Local Lemma factor_skip {a a' : @mobj P} {Γ Γ' Δ Δ' : list (@mobj P)}
  (ea : a = a') (u : Γ = Γ') (v : Δ = Δ') (p : tperm Γ Δ) :
  pcast (factor_cons ea u) (factor_cons ea v) (tperm_skip a p) =
  tperm_skip a' (pcast u v p).
Proof. destruct ea, u, v. reflexivity. Qed.

Local Lemma factor_swap {a a' b b' : @mobj P} {Γ Γ' : list (@mobj P)}
  (ea : a = a') (eb : b = b') (u : Γ = Γ') :
  pcast (factor_cons eb (factor_cons ea u))
        (factor_cons ea (factor_cons eb u)) (tperm_swap a b Γ) =
  tperm_swap a' b' Γ'.
Proof. destruct ea, eb, u. reflexivity. Qed.

Local Lemma factor_perm {Γ Δ : list (@mobj M)} (p : tperm Γ Δ) :
  pcast (factor_ctx Γ) (factor_ctx Δ) (perm_map (mf_obj F) p) =
  perm_map (mf_obj I) (perm_map φ p).
Proof.
  induction p as [|a Γ Δ p IH|a b Γ|Γ Δ Λ p IH q JH]; cbn [factor_ctx perm_map map].
  - reflexivity.
  - now rewrite (factor_skip (e a) (factor_ctx Γ) (factor_ctx Δ)), IH.
  - apply factor_swap.
  - now rewrite (pcast_ptrans _ (factor_ctx Δ) _), IH, JH.
Qed.

Local Lemma factor_symmetry {Γ Γ' Δ Δ' : list (@mobj P)} {c c' : @mobj P}
  (u : Γ = Γ') (v : Δ = Δ') (w : c = c') (p : tperm Γ Δ) (f : mhom Γ c) :
  mcast v (mtarget_cast w (msym p f)) ≈ msym (pcast u v p) (mcast u (mtarget_cast w f)).
Proof. destruct w. symmetry. apply msym_pcast. Qed.

Local Definition factor_algebra : MultiFunctor M N.
Proof using section_map reflect e.
  refine (@Build_MultiFunctor M N φ (@factor_map) _ _ _ _).
  - intros Γ c f g H. apply reflect. now rewrite !factor_image, H.
  - intro a. apply reflect. rewrite factor_image, (mf_id F).
    transitivity (mid (mf_obj I (φ a))); [apply factor_identity|symmetry; apply mf_id].
  - intros Γ Λ Δ b c f g ez es. apply reflect.
    rewrite factor_image, (mf_comp_kit F), <- mcast_mtarget_cast.
    rewrite (mf_map_cast I), (mf_comp_kit I), (mf_map_cast I), !factor_image.
    rewrite !mcast_trans.
    apply (factor_splice (factor_ctx Γ) (factor_ctx Λ) (factor_ctx Δ)).
  - intros Γ Δ c p f. apply reflect.
    rewrite (mf_sym I), !factor_image, (mf_sym F), <- (factor_perm p).
    apply factor_symmetry.
Defined.

Local Lemma factor_roundtrip : F ≈ MultiCompose I factor_algebra.
Proof.
  exists e. intros Γ c f. cbn [MultiCompose factor_algebra mf_map].
  rewrite factor_image, mcast_trans. apply mcast_proof_irrel.
Qed.

End Lift.

Local Lemma factor_retraction
  (A : MultiFunctor M N) (φ : @mobj M → @mobj N)
  (e : ∀ a, mf_obj (MultiCompose I A) a = mf_obj I (φ a))
  (q : ∀ a, mf_obj A a = φ a) (H : ∀ a, f_equal (mf_obj I) (q a) = e a) :
  A ≈ factor_algebra (MultiCompose I A) φ e.
Proof.
  exists q. intros Γ c f. apply reflect. cbn [factor_algebra mf_map].
  rewrite factor_image, mf_map_cast.
  cbn [MultiCompose factor_algebra mf_map mf_obj].
  rewrite <- (H c), <- mcast_mtarget_cast, mcast_trans.
  generalize (q c). generalize (φ c). intros b p. destruct p.
  apply mcast_proof_irrel.
Qed.

End Factor.

Section OneColour.
Context (luip : ∀ (Γ Δ : list Sets) (p q : Γ = Δ), p = q).
Local Abbreviation incl X := (EndOperad_inclusion_with_UIP X luip).
Local Abbreviation comparison X Γ c := (EndOperad_at_with_UIP X luip Γ c).

Local Lemma inclusion_reflects (X : Sets) Γ c (f g : @mhom (EndOperad X) Γ c) :
  mf_map (incl X) f ≈ mf_map (incl X) g → f ≈ g.
Proof.
  intro H. pose (i := comparison X Γ c).
  refine (transitivity (symmetry (iso_from_to i f)) _).
  exact (transitivity (proper_morphism (from i) _ _ H) (iso_from_to i g)).
Qed.

Context {O : Operad}.
Local Abbreviation MO := (operad_multi O).

Definition OperadAlgebra_to_coloured {X : Sets} (A : OperadAlgebra O X) :
  ColouredOperadAlgebra MO luip := MultiCompose (incl X) A.

Definition coloured_to_OperadAlgebra (F : ColouredOperadAlgebra MO luip) :
  OperadAlgebra O (mf_obj F (operad_pt O)) :=
  let X := mf_obj F (operad_pt O) in
  factor_algebra (incl X) (fun Γ c => from (comparison X Γ c))
    (fun Γ c => iso_to_from (comparison X Γ c)) (inclusion_reflects X)
    F (oalg_obj O) (fun a => f_equal (mf_obj F) (operad_obj_contr O a)).

Lemma coloured_algebra_roundtrip (F : ColouredOperadAlgebra MO luip) :
  OperadAlgebra_to_coloured (coloured_to_OperadAlgebra F) ≈ F.
Proof. symmetry. apply factor_roundtrip. Qed.

Local Lemma constant_path {A B : Type} (y : B) {a b : A} (p : a = b) :
  f_equal (fun _ => y) p = eq_refl.
Proof. destruct p. reflexivity. Qed.

Lemma OperadAlgebra_roundtrip {X : Sets} (A : OperadAlgebra O X) :
  coloured_to_OperadAlgebra (OperadAlgebra_to_coloured A) ≈ A.
Proof.
  symmetry. apply factor_retraction with
    (q := fun a => unit_transport_contr eq_refl (mf_obj A a)).
  intro a. cbn [OperadAlgebra_to_coloured MultiCompose mf_obj EndOperad_inclusion_with_UIP].
  now rewrite !constant_path.
Qed.

End OneColour.

(** The [PropEquiv] hypothesis is exactly the one required by the
    existing passage to [CMonObject], not a restriction on algebras. *)
Definition coloured_Comm_algebra_to_CMon
  {luip : ∀ (Γ Δ : list Sets) (p q : Γ = Δ), p = q}
  (F : ColouredOperadAlgebra (operad_multi Comm) luip)
  (PX : PropEquiv (is_setoid (mf_obj F (operad_pt Comm)))) : CMonObject :=
  Comm_algebra_to_CMon PX (coloured_to_OperadAlgebra luip F).
