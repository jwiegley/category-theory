Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Morphisms.
Require Import Category.Theory.Morphisms.Classes.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Concrete.
Require Import Category.Theory.Concrete.Morphisms.
Require Import Category.Structure.Factorization.
Require Import Category.Construction.Reflective.Idempotent.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Image.
Require Import Category.Instance.Coq.
Require Import Category.Instance.Concrete.

Generalizable All Variables.

(** * Injective, surjective and bijective morphisms of a concrete category *)

(* nLab: https://ncatlab.org/nlab/show/concrete+category
   Book: Adámek, Herrlich, Strecker, "Abstract and Concrete Categories",
         TAC Reprints 17, Propositions 7.37 and 7.44, Definition 7.49
   Mathlib: CategoryTheory/MorphismProperty/Concrete.lean

   A morphism of a concrete category is injective, surjective or bijective
   when its underlying function is.  Each class respects ≈, contains the
   isomorphisms and is closed under composition.  Injective morphisms are
   monic and surjective ones epic.

   The underlying objects are setoids, so injectivity is f a ≈ f b → a ≈ b.
   Surjectivity gives a chosen preimage of every point, hence membership in
   [SurjectiveClass] and [BijectiveClass] is data.  The choice need not
   respect ≈, so surjectivity alone supplies no section in [Sets]: a
   uniform splitting of surjections would decide every proposition
   ([blanket_splitting_entails_LEM] in Instance/Sets/Regular.v).

   The opposite of the underlying functor of C lands in Sets^op and not in
   [Sets], so it is not itself a concrete structure on C^op, and the
   surjective half is proved separately rather than by duality.

   Functorial surjective-injective factorizations are not treated: the tree
   has no functorial factorizations (issue #2009). *)

Section ConcreteClasses.

Context {C : Category}.
Context `{Con : @Concrete C}.

Definition InjectiveClass : MorphismClass C :=
  fun _ _ f => injective (concrete_fun f).

Definition SurjectiveClass : MorphismClass C :=
  fun _ _ f => surjective (concrete_fun f).

Definition BijectiveClass : MorphismClass C :=
  fun x y f => (InjectiveClass x y f * SurjectiveClass x y f)%type.

Definition bijective_in_injective {x y : C} (f : x ~> y) :
  BijectiveClass x y f → InjectiveClass x y f := fst.

Definition bijective_in_surjective {x y : C} (f : x ~> y) :
  BijectiveClass x y f → SurjectiveClass x y f := snd.

Definition injective_surjective_in_bijective {x y : C} (f : x ~> y) :
  InjectiveClass x y f → SurjectiveClass x y f → BijectiveClass x y f := pair.

(** ** Closure under ≈ *)

Lemma injective_class_respects {x y : C} (f g : x ~> y) :
  f ≈ g → InjectiveClass x y f → InjectiveClass x y g.
Proof.
  intros E [I]; constructor; intros a b H.
  apply I.
  now rewrite !(concrete_fun_respects f g E).
Qed.

Lemma surjective_class_respects {x y : C} (f g : x ~> y) :
  f ≈ g → SurjectiveClass x y f → SurjectiveClass x y g.
Proof.
  intros E [S]; constructor; intro b.
  exists (`1 (S b)).
  rewrite <- (concrete_fun_respects f g E).
  exact (`2 (S b)).
Defined.

Lemma bijective_class_respects {x y : C} (f g : x ~> y) :
  f ≈ g → BijectiveClass x y f → BijectiveClass x y g.
Proof.
  intros E [I S]; split.
  - exact (injective_class_respects f g E I).
  - exact (surjective_class_respects f g E S).
Defined.

#[export] Instance InjectiveClass_Proper {x y : C} :
  Proper (equiv ==> iffT) (InjectiveClass x y).
Proof.
  intros f g E; split; apply injective_class_respects;
    [ exact E | symmetry; exact E ].
Qed.

#[export] Instance SurjectiveClass_Proper {x y : C} :
  Proper (equiv ==> iffT) (SurjectiveClass x y).
Proof.
  intros f g E; split; apply surjective_class_respects;
    [ exact E | symmetry; exact E ].
Defined.

#[export] Instance BijectiveClass_Proper {x y : C} :
  Proper (equiv ==> iffT) (BijectiveClass x y).
Proof.
  intros f g E; split; apply bijective_class_respects;
    [ exact E | symmetry; exact E ].
Defined.

(** ** Identities and composition *)

Lemma concrete_fun_id {x : C} (a : carrier (underlying x)) :
  concrete_fun (id[x]) a ≈ a.
Proof. exact (fmap_id (Functor:=underlying) a). Qed.

Lemma concrete_fun_comp {x y z : C} (g : y ~> z) (f : x ~> y)
  (a : carrier (underlying x)) :
  concrete_fun (g ∘ f) a ≈ concrete_fun g (concrete_fun f a).
Proof. exact (fmap_comp (Functor:=underlying) g f a). Qed.

Lemma injective_class_id {x : C} : InjectiveClass x x id.
Proof.
  constructor; intros a b H.
  now rewrite !concrete_fun_id in H.
Qed.

Lemma surjective_class_id {x : C} : SurjectiveClass x x id.
Proof.
  constructor; intro a.
  exists a; apply concrete_fun_id.
Defined.

Definition bijective_class_id {x : C} : BijectiveClass x x id :=
  (injective_class_id, surjective_class_id).

Lemma injective_class_comp {x y z : C} (g : y ~> z) (f : x ~> y) :
  InjectiveClass y z g → InjectiveClass x y f → InjectiveClass x z (g ∘ f).
Proof.
  intros [G] [F]; constructor; intros a b H.
  apply F, G.
  now rewrite <- !concrete_fun_comp.
Qed.

Lemma surjective_class_comp {x y z : C} (g : y ~> z) (f : x ~> y) :
  SurjectiveClass y z g → SurjectiveClass x y f → SurjectiveClass x z (g ∘ f).
Proof.
  intros [G] [F]; constructor; intro c.
  exists (`1 (F (`1 (G c)))).
  rewrite concrete_fun_comp, (`2 (F (`1 (G c)))).
  exact (`2 (G c)).
Defined.

Definition bijective_class_comp {x y z : C} (g : y ~> z) (f : x ~> y)
  (G : BijectiveClass y z g) (F : BijectiveClass x y f) :
  BijectiveClass x z (g ∘ f) :=
  (injective_class_comp g f (fst G) (fst F),
   surjective_class_comp g f (snd G) (snd F)).

(** ** Isomorphisms *)

Lemma iso_in_bijective {x y : C} (f : x ~> y) :
  IsoClass x y f → BijectiveClass x y f.
Proof.
  intro I.
  destruct (fmap_IsIsomorphism underlying f I) as [g R L].
  split; constructor.
  - intros a b H.
    rewrite <- (L a), <- (L b).
    exact (proper_morphism g _ _ H).
  - intro b; exists (g b); exact (R b).
Defined.

Definition iso_in_injective {x y : C} (f : x ~> y) (I : IsoClass x y f) :
  InjectiveClass x y f := fst (iso_in_bijective f I).

Definition iso_in_surjective {x y : C} (f : x ~> y) (I : IsoClass x y f) :
  SurjectiveClass x y f := snd (iso_in_bijective f I).

Definition injective_class_iso_post {x y z : C} (i : y ~> z) (f : x ~> y)
  (I : IsoClass y z i) (F : InjectiveClass x y f) :
  InjectiveClass x z (i ∘ f) :=
  injective_class_comp i f (iso_in_injective i I) F.

Definition injective_class_iso_pre {x y z : C} (f : y ~> z) (i : x ~> y)
  (I : IsoClass x y i) (F : InjectiveClass y z f) :
  InjectiveClass x z (f ∘ i) :=
  injective_class_comp f i F (iso_in_injective i I).

Definition surjective_class_iso_post {x y z : C} (i : y ~> z) (f : x ~> y)
  (I : IsoClass y z i) (F : SurjectiveClass x y f) :
  SurjectiveClass x z (i ∘ f) :=
  surjective_class_comp i f (iso_in_surjective i I) F.

Definition surjective_class_iso_pre {x y z : C} (f : y ~> z) (i : x ~> y)
  (I : IsoClass x y i) (F : SurjectiveClass y z f) :
  SurjectiveClass x z (f ∘ i) :=
  surjective_class_comp f i F (iso_in_surjective i I).

Definition bijective_class_iso_post {x y z : C} (i : y ~> z) (f : x ~> y)
  (I : IsoClass y z i) (F : BijectiveClass x y f) :
  BijectiveClass x z (i ∘ f) :=
  bijective_class_comp i f (iso_in_bijective i I) F.

Definition bijective_class_iso_pre {x y z : C} (f : y ~> z) (i : x ~> y)
  (I : IsoClass x y i) (F : BijectiveClass y z f) :
  BijectiveClass x z (f ∘ i) :=
  bijective_class_comp f i F (iso_in_bijective i I).

(** ** Monomorphisms and epimorphisms *)

Definition injective_in_mono {x y : C} (f : x ~> y) :
  InjectiveClass x y f → MonoClass x y f := concrete_injective_monic f.

Definition surjective_in_epi {x y : C} (f : x ~> y) :
  SurjectiveClass x y f → EpiClass x y f := concrete_surjective_epic f.

(** ** Surjective-injective factorizations *)

Definition HasSurjectiveInjectiveFactorization : Type :=
  ∀ (x y : C) (f : x ~> y), Factorization f SurjectiveClass InjectiveClass.

End ConcreteClasses.

Arguments InjectiveClass C {Con}.
Arguments SurjectiveClass C {Con}.
Arguments BijectiveClass C {Con}.
Arguments HasSurjectiveInjectiveFactorization C {Con}.

(** ** The classes in [Sets] *)

Theorem Sets_bijective_iff_iso {X Y : Sets} (f : X ~{Sets}~> Y) :
  BijectiveClass Sets X Y f ↔ IsoClass X Y f.
Proof.
  split.
  - intros [I S]; exact (bijective_is_iso f I S).
  - exact (iso_in_bijective f).
Defined.

Theorem Sets_injective_iff_mono {X Y : Sets} (f : X ~{Sets}~> Y) :
  InjectiveClass Sets X Y f ↔ MonoClass X Y f.
Proof.
  split.
  - exact (injective_in_mono f).
  - intro M; constructor; intros a b.
    exact (snd (injectivity_is_monic f) M a b).
Qed.

(* A point of the image stores its preimage, and two points of the image are
   compared in the codomain. *)
Definition Sets_SurjectiveInjectiveFactorization :
  HasSurjectiveInjectiveFactorization Sets.
Proof.
  intros X Y f.
  refine (@Build_Factorization Sets X Y f
            (SurjectiveClass Sets) (InjectiveClass Sets)
            (Sets_Image f) (Sets_Image_epi f) _ (Sets_Image_mono f) _
            (Sets_Image_comm f)).
  - constructor; intros [y [x H]].
    exists x; exact H.
  - constructor; intros p q H; exact H.
Defined.

(** ** Examples *)

Example Sets_negb_bijective : BijectiveClass Sets _ _ Sets_negb.
Proof.
  split; constructor.
  - intros [|] [|] H; simpl in *; congruence.
  - intro b; exists (negb b); destruct b; reflexivity.
Defined.

Example Coq_bool_to_nat_in_injective : InjectiveClass Coq bool nat bool_to_nat.
Proof. constructor; exact bool_to_nat_inj. Qed.

Example Coq_pred_in_surjective : SurjectiveClass Coq nat nat Nat.pred.
Proof. constructor; intro n; exists (S n); reflexivity. Defined.

Theorem Coq_pred_not_injective : InjectiveClass Coq nat nat Nat.pred → False.
Proof.
  intros [I].
  discriminate (I 0%nat 1%nat eq_refl).
Qed.

Theorem Coq_bool_to_nat_not_surjective :
  SurjectiveClass Coq bool nat bool_to_nat → False.
Proof.
  intros [S].
  destruct (S 2%nat) as [[|] H]; discriminate H.
Qed.
