Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Theory.Dinatural.
Require Import Category.Theory.Dinatural.MultiVariable.
Require Import Category.Construction.Product.
Require Import Category.Construction.Opposite.
Require Import Category.Functor.Diagonal.
Require Import Category.Functor.Hom.
Require Import Category.Functor.Construction.Product.
Require Import Category.Functor.Product.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Fun.
Require Import Category.Instance.Fun.Discrete.
Require Import Category.Structure.Wedge.Examples.
Require Import Category.Instance.One.
Require Import Category.Instance.Two.
Require Import Category.Theory.Dinatural.Composition.

Section LargerTarget.
Universes o h d k.
Constraint h < k.
Context {C : Category@{o h h}} {B : Category@{d k k}} {R S T U : C^op ∏ C ⟶ B}.

Example larger_whisker (τ : T ⟹ U) (α : @Dinatural C B S T) (σ : R ⟹ S) (x : C) :
  ditransform[dinatural_whisker_natural τ α σ] (x:=x) ≈
  τ (x,x) ∘ (ditransform[α] (x:=x) ∘ σ (x,x)).
Proof. reflexivity. Qed.

Example larger_whisker_proper : Proper (equiv ==> equiv ==> equiv ==> equiv)
  (@dinatural_whisker_natural C B R S T U).
Proof. typeclasses eauto. Qed.
End LargerTarget.

Example triple_proper {C B : Category} {R T : C ⟶ B} (F : C ∏ (C^op ∏ C) ⟶ B) :
  Proper (equiv ==> equiv ==> equiv) (@diagonal_composite_natural C B R T F).
Proof. typeclasses eauto. Qed.

(** Whiskering changes both the function being evaluated and the result. *)
Example whisker_evaluation {X A B D : Sets} (h : X ~> A) (k : A ~> B) (l : B ~> D)
  (x : X) :
  ditransform[dinatural_whisker_natural (fmap[Diagonal _] l)
    (eval_dinatural B) (eval_post k)] (x:=X) (h,x) ≈ l (k (h x)).
Proof. reflexivity. Qed.

(** Five alternating slots. On [(A,B,C,D,E)] take
    [A × (Hom(B,C) × Hom(D,E))]. Insert two identities on the incoming
    diagonal and evaluate twice on the outgoing one. *)
Local Abbreviation J := (Odd Sets 2).
Local Abbreviation H := (Sets^op ∏ Sets).
Local Abbreviation K := (Sets^op ∏ Odd Sets 1).

Definition five_slots : J ⟶ Sets :=
  let A := @Fst Sets K in
  let rest := @Snd Sets K in
  let B := @Fst (Sets^op) (Odd Sets 1) ◯ rest in
  let CDE := @Snd (Sets^op) (Odd Sets 1) ◯ rest in
  let C := @Fst Sets H ◯ CDE in
  let DE := @Snd Sets H ◯ CDE in
  let BC := (B ∏⟶ C) ◯ Diagonal_Product J in
  @Product.Product J Sets Sets_Product_Monoidal A
    (@Product.Product J Sets Sets_Product_Monoidal (Hom Sets ◯ BC) (Hom Sets ◯ DE)).

Definition insert_identities : @PathIn Sets Sets 2 five_slots Id.
Proof.
  unshelve refine (@Build_PathIn Sets Sets 2 five_slots Id (fun X ds =>
    {| morphism := fun x => (x, (@id Sets (fst ds), @id Sets (fst (snd ds)))) |}) _ _).
  - intros x y e; split; [exact e|reflexivity].
  - intros X Y f ds x; reflexivity.
  - intro X; split.
    + intros A B f ds x; split; [reflexivity|split; reflexivity].
    + intro A; split; [intros B C f ds x; split; [reflexivity|split; reflexivity]|intro; exact I].
Defined.

Local Definition apply_twice (A B X : Sets)
  (p : (carrier A * ((A ~> B) * (B ~> X)))%type) : X :=
  snd (snd p) (fst (snd p) (fst p)).

Definition evaluate_twice : @PathOut Sets Sets 2 five_slots Id.
Proof.
  unshelve refine (@Build_PathOut Sets Sets 2 five_slots Id (fun X ds =>
    {| morphism := apply_twice (fst ds) (fst (snd ds)) X |}) _ _).
  - intros [x [f g]] [x' [f' g']] [e [ef eg]].
    transitivity (g (f' x')); [apply proper_morphism|exact (eg (f' x'))].
    transitivity (f x'); [apply proper_morphism; exact e|exact (ef x')].
  - intros X Y f ds p; reflexivity.
  - intro X; split.
    + intros A B f ds p; reflexivity.
    + intro A; split; [intros B C f ds p; reflexivity|intro; exact I].
Defined.

Example five_diagonal (X : Sets) (x : X) :
  transform (odd_composite insert_identities evaluate_twice) X x ≈ x.
Proof. reflexivity. Qed.

(** The five-slot specialization for arbitrary data, not just the
    evaluation example. The connecting tuple reduces to the identity. *)
Example five_component {C B : Category} {R T : C ⟶ B}
  {F : C ∏ (C^op ∏ (C ∏ (C^op ∏ C))) ⟶ B}
  (ρ : @PathIn C B 2 F R) (σ : @PathOut C B 2 F T) (x : C) :
  transform (odd_composite ρ σ) x ≈
  path_out σ x (x,(x,ttt)) ∘ path_in ρ x (x,(x,ttt)).
Proof. simpl; rewrite fmap_id, id_right; reflexivity. Qed.

Example triple_component {C B : Category} {R T : C ⟶ B}
  (F : C ∏ (C^op ∏ C) ⟶ B)
  (ρ : @Extranatural _1 C C B (R ◯ @Snd (_1^op ∏ _1) C) F)
  (σ : @Extranatural C C _1 B (F ◯ dinatural_pair_first) (T ◯ @Fst C (_1^op ∏ _1)))
  (x : C) :
  transform (diagonal_composite_natural F ρ σ) x ≈
  extra_component σ x x ttt ∘ extra_component ρ ttt x x.
Proof. reflexivity. Qed.

Example distinct_colours :
  (ditransform[endomorphism_colour] (x:=TwoX)
    (ditransform[identity_dinatural _2] (x:=TwoX) ttt) ≈
   ditransform[endomorphism_colour] (x:=TwoY)
    (ditransform[identity_dinatural _2] (x:=TwoY) ttt)) → False.
Proof. discriminate. Qed.
