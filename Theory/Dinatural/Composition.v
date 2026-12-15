Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Theory.Dinatural.
Require Import Category.Construction.Product.
Require Import Category.Construction.Opposite.
Require Import Category.Theory.Dinatural.MultiVariable.
Require Import Category.Instance.One.
Require Import Category.Functor.Bifunctor.
Require Import Category.Functor.Bifunctor.Partial.
Require Import Category.Instance.Fun.Discrete.
Require Import Category.Structure.Coend.
Require Export Category.Theory.Dinatural.Composition.Odd.
Require Export Category.Theory.Dinatural.Composition.Separation.
Require Export Category.Theory.Dinatural.Composition.Counterexample.

(** * Composition with natural transformations (Mac Lane §IX.4)

    On the incoming side the naturality squares meet at [(y,x)]; on
    the outgoing side they meet at [(x,y)]. This is why an arbitrary
    second dinatural, whose components live only on the diagonal,
    cannot supply either step. *)
Section Whiskering.
Universes o h d k.
Context {C : Category@{o h h}} {B : Category@{d k k}} {R S T U : C^op ∏ C ⟶ B}.

Definition dinatural_pre (α : @Dinatural C B S T) (σ : R ⟹ S) :
  @Dinatural C B R T.
Proof.
  refine (@Build_Dinatural C B R T
    (fun c => ditransform[α] (x:=c) ∘ σ (c,c)) _).
  intros x y f; unfold prod_split.
  rewrite <- !comp_assoc.
  rewrite (naturality_sym σ (y,x) (y,y) (id,f)),
          (naturality_sym σ (y,x) (x,x) (op f,id)).
  rewrite !comp_assoc.
  apply compose_respects; [exact (@dinaturality _ _ _ _ α x y f)|reflexivity].
Defined.

Definition dinatural_post (τ : T ⟹ U) (α : @Dinatural C B S T) :
  @Dinatural C B S U.
Proof.
  refine (@Build_Dinatural C B S U
    (fun c => τ (c,c) ∘ ditransform[α] (x:=c)) _).
  intros x y f; unfold prod_split.
  rewrite !comp_assoc.
  rewrite (naturality τ (y,y) (x,y) (op f,id)),
          (naturality τ (x,x) (x,y) (id,f)).
  rewrite <- !comp_assoc.
  apply compose_respects; [reflexivity|].
  rewrite !comp_assoc; exact (@dinaturality _ _ _ _ α x y f).
Defined.

#[export] Instance dinatural_pre_respects :
  Proper (equiv ==> equiv ==> equiv) dinatural_pre.
Proof. intros α β e σ τ h c; apply compose_respects; [apply e|apply h]. Qed.

#[export] Instance dinatural_post_respects :
  Proper (equiv ==> equiv ==> equiv) dinatural_post.
Proof. intros σ τ h α β e c; apply compose_respects; [apply h|apply e]. Qed.

End Whiskering.

Section Both.
Universes o h d k.
Context {C : Category@{o h h}} {B : Category@{d k k}} {R S T U : C^op ∏ C ⟶ B}.

Definition dinatural_whisker_natural (τ : T ⟹ U) (α : @Dinatural C B S T)
  (σ : R ⟹ S) : @Dinatural C B R U := dinatural_post τ (dinatural_pre α σ).

#[export] Instance dinatural_whisker_respects :
  Proper (equiv ==> equiv ==> equiv ==> equiv) dinatural_whisker_natural.
Proof.
  intros τ τ' h α β e σ σ' k; apply dinatural_post_respects; [exact h|].
  now apply dinatural_pre_respects.
Qed.
End Both.

(** * Mac Lane §IX.4, Proposition 1

    [F] has slots [(+,−,+)]. The two ways of reading it as the middle
    of an extranatural composite differ by moving the free argument
    from the first to the last place. [Extranatural] always lists the
    contravariant member of a pair first. *)
Section Triple.
Context {C B : Category} {R T : C ⟶ B} (F : C ∏ (C^op ∏ C) ⟶ B).

Program Definition dinatural_pair_first : (C^op ∏ C) ∏ C ⟶ C ∏ (C^op ∏ C) := {|
  fobj := fun p => (snd (fst p), (fst (fst p), snd p));
  fmap := fun _ _ f => (snd (fst f), (fst (fst f), snd f))
|}.

Context (ρ : @Extranatural _1 C C B (R ◯ @Snd (_1^op ∏ _1) C) F).
Context (σ : @Extranatural C C _1 B (F ◯ dinatural_pair_first) (T ◯ @Fst C (_1^op ∏ _1))).

Definition triple_in : @PathIn C B 1 F R.
Proof using Type ρ.
  refine (@Build_PathIn C B 1 F R
    (fun x ds => extra_component ρ ttt x (fst ds)) _ _).
  - intros x y f ds; exact (extra_natural ρ ttt (fst ds) x y f).
  - intro x; split.
    + intros a b f ds; exact (extra_target ρ x ttt a b f).
    + intro; exact I.
Defined.

Definition triple_out : @PathOut C B 1 F T.
Proof using Type σ.
  refine (@Build_PathOut C B 1 F T
    (fun x ds => extra_component σ (fst ds) x ttt) _ _).
  - intros x y f ds; exact (extra_natural σ (fst ds) ttt x y f).
  - intro x; split.
    + intros a b f ds; exact (extra_source σ x ttt a b f).
    + intro; exact I.
Defined.

Definition diagonal_composite_natural : R ⟹ T.
Proof using Type ρ σ.
  refine (@Build_Transform' _ _ R T (fun x =>
    extra_component σ x x ttt ∘ extra_component ρ ttt x x) _).
  intros x y f; pose proof (naturality (odd_composite triple_in triple_out) x y f) as e.
  simpl in e; rewrite !fmap_id, !id_right in e; exact e.
Defined.
End Triple.

#[export] Instance diagonal_composite_respects {C B : Category} {R T : C ⟶ B}
  (F : C ∏ (C^op ∏ C) ⟶ B) :
  Proper (equiv ==> equiv ==> equiv) (@diagonal_composite_natural C B R T F).
Proof.
  intros ρ ρ' e σ σ' h x; apply compose_respects.
  - exact (h x x ttt).
  - exact (e ttt x x).
Qed.

(** * A many-variable composition rule (Mac Lane §IX.4, Exercise 6)

    A sufficient rule, not a characterization. Let the two outside
    mixed variables range independently over arbitrary products. The
    shared natural parameter follows an alternating path of any odd
    length through the middle functor. Fix the outside variables and
    slide along that path; fix the natural parameter and paste the
    outside (co)wedge squares. The latter may be checked factor by
    factor by [cowedge_separate] and [wedge_separate]. No cyclic
    identification of the two outside variables is allowed. *)
Section ManyVariables.
Context {I C K B : Category} {n : nat} {F : Odd C n ⟶ B}.
Context {R : (I^op ∏ I) ∏ C ⟶ B} {T : C ∏ (K^op ∏ K) ⟶ B}.
Context (ρ : ∀ i : I, PathIn F (Partial_r R (i,i)))
        (σ : ∀ k : K, PathOut F (Partial_l T (k,k))).

Definition many_source (x : C) (ds : Pow C n) :=
  Cowedge_cond (Partial_l R x) (F (odd_incoming C n x ds))
    (fun i => path_in (ρ i) x ds).

Definition many_target (x : C) (ds : Pow C n) :=
  ∀ k l (f : k ~{K}~> l),
    bimap[Partial_r T x] (op f) id ∘ path_out (σ l) x ds ≈
    bimap[Partial_r T x] id f ∘ path_out (σ k) x ds.

Definition many_composite (hu : ∀ x ds, many_source x ds)
  (hv : ∀ x ds, many_target x ds) : Extranatural R T.
Proof.
  refine (@Build_Extranatural I C K B R T (fun i x k =>
    path_out (σ k) x (odd_copies C n x) ∘ fmap[F] (join_slots C n x) ∘
    path_in (ρ i) x (odd_copies C n x)) _ _ _).
  - intros i k; exact (naturality (odd_composite (ρ i) (σ k))).
  - intros x k i j f; rewrite <- !comp_assoc.
    apply compose_respects; [reflexivity|].
    apply compose_respects; [reflexivity|exact (hu x _ i j f)].
  - intros x i k l f; rewrite !comp_assoc.
    apply compose_respects; [|reflexivity].
    apply compose_respects; [symmetry; exact (hv x _ k l f)|reflexivity].
Defined.
End ManyVariables.

(** A path with a pair of variables at each outside end. Use the
    separate squares, not joint (co)wedge hypotheses, to compose it. *)
Section Outside.
Context {U V C W Z B : Category} {n : nat} {F : Odd C n ⟶ B}.
Local Abbreviation P := (U ∏ V).
Local Abbreviation Q := (W ∏ Z).
Context {R : (P^op ∏ P) ∏ C ⟶ B} {T : C ∏ (Q^op ∏ Q) ⟶ B}.
Context (ρ : ∀ i : P, PathIn F (Partial_r R (i,i)))
        (σ : ∀ k : Q, PathOut F (Partial_l T (k,k))).
Local Abbreviation source_square := (fun x ds => @cowedge_square P B (Partial_l R x)
  (F (odd_incoming C n x ds)) (fun i => path_in (ρ i) x ds)).
Local Abbreviation target_square := (fun x ds => @wedge_square W Z B (Partial_r T x)
  (F (odd_outgoing C n ds x)) (fun k => path_out (σ k) x ds)).

Definition separated_composite
  (hu : ∀ x ds (v : V) (a b : U) (f : a ~> b), source_square x ds (a,v) (b,v) (f,id))
  (hv : ∀ x ds (u : U) (a b : V) (f : a ~> b), source_square x ds (u,a) (u,b) (id,f))
  (hw : ∀ x ds (z : Z) (a b : W) (f : a ~> b), target_square x ds (a,z) (b,z) (f,id))
  (hz : ∀ x ds (w : W) (a b : Z) (f : a ~> b), target_square x ds (w,a) (w,b) (id,f)) :
  Extranatural R T.
Proof.
  refine (@many_composite P C Q B n F R T ρ σ _ _).
  - intros x ds; exact (snd (@cowedge_separate U V B (Partial_l R x) _
      (fun i => path_in (ρ i) x ds)) (hu x ds,hv x ds)).
  - intros x ds; exact (snd (@wedge_separate W Z B (Partial_r T x) _
      (fun k => path_out (σ k) x ds)) (hw x ds,hz x ds)).
Defined.
End Outside.
