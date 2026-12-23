Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Functor.Bifunctor.
Require Import Category.Construction.Product.
Require Import Category.Structure.Monoidal.
Require Import Category.Structure.Monoidal.Braided.
Require Import Category.Structure.Monoidal.Symmetric.
Require Import Category.Instance.Sets.
Require Import Category.Instance.CMon.
Require Import Category.Lib.Setoid.Propositional.
Require Import Stdlib.Arith.PeanoNat.
Require Import Category.Instance.CMon.Tensor.

(** * The symmetric tensor on CMon

    Following Instance/Ab/Monoidal.v, reduce coherence to equality on
    pure tensors. Here the scalar action is iteration, and the two
    zero laws are part of bilinearity rather than consequences of
    additive inverses. *)
#[local] Obligation Tactic := idtac.

Fixpoint nat_smul (A : CMonObject) (k : nat) (a : carrier A) : carrier A :=
  match k with
  | O   => cmon_zero A
  | S j => cmon_plus A a (nat_smul A j a)
  end.

Lemma nat_smul_respects (A : CMonObject) (k : nat) (a b : carrier A) :
  a ≈ b → nat_smul A k a ≈ nat_smul A k b.
Proof.
  intro Hab.
  induction k as [|j IH]; simpl.
  - reflexivity.
  - exact (cmon_plus_respects A _ _ Hab _ _ IH).
Qed.

Lemma nat_smul_add (A : CMonObject) (j k : nat) (a : carrier A) :
  nat_smul A (j + k) a
    ≈ cmon_plus A (nat_smul A j a) (nat_smul A k a).
Proof.
  induction j as [|j IH]; simpl.
  - symmetry; apply cmon_plus_zero_l.
  - rewrite IH.
    symmetry; apply cmon_plus_assoc.
Qed.

Lemma nat_smul_plus (A : CMonObject) (k : nat) (a b : carrier A) :
  nat_smul A k (cmon_plus A a b)
    ≈ cmon_plus A (nat_smul A k a) (nat_smul A k b).
Proof.
  induction k as [|j IH]; simpl.
  - symmetry; apply cmon_plus_zero_l.
  - rewrite IH.
    rewrite !cmon_plus_assoc.
    apply cmon_plus_respects; [ reflexivity | ].
    rewrite <- !cmon_plus_assoc.
    apply cmon_plus_respects; [ | reflexivity ].
    apply cmon_plus_comm.
Qed.

Lemma nat_smul_zero (A : CMonObject) (k : nat) :
  nat_smul A k (cmon_zero A) ≈ cmon_zero A.
Proof.
  induction k as [|j IH]; simpl.
  - reflexivity.
  - rewrite IH; apply cmon_plus_zero_l.
Qed.
Lemma nat_smul_hom {A B : CMonObject} (f : CMonHom A B) (k : nat)
      (a : carrier A) :
  cmon_map f (nat_smul A k a) ≈ nat_smul B k (cmon_map f a).
Proof.
  induction k as [|j IH]; simpl.
  - apply cmon_map_zero.
  - rewrite cmon_map_plus, IH; reflexivity.
Qed.

(** Nat_Rig fixes its equality universe to Set; the tensor unit must
    also inhabit CMon at larger proof universes. *)
Definition NMon@{s} : CMonObject@{s s s}.
Proof.
  unshelve refine (@Build_CMonObject@{s s s}
    (@Build_SetoidObject@{s s} nat (@Build_Setoid@{s s} nat (@eq nat) _))
    0%nat Nat.add _ _ _ _ _).
  - split; unfold Reflexive, Symmetric, Transitive; congruence.
  - intros x y E u v H; cbn in *; congruence.
  - intros a b c. symmetry. apply Nat.add_assoc.
  - intros a b. apply Nat.add_comm.
  - intro a. reflexivity.
  - refine (@PropEquiv_of_relation _ _ (@eq nat) _ _); intros x y e; exact e.
Defined.
Definition NMon_one : carrier NMon := 1%nat.
Lemma NMon_eq (n m : carrier NMon) : n ≈ m → n = m.
Proof. intro Hn; exact Hn. Qed.

Lemma nat_smul_one (A : CMonObject) (a : carrier A) : nat_smul A 1 a ≈ a.
Proof. apply cmon_plus_zero_r. Qed.

Lemma nat_smul_NMon_one (n : nat) : nat_smul NMon n NMon_one = n.
Proof. induction n; simpl; congruence. Qed.

Section TensorCalculus.
Context {G H : CMonObject}.
Lemma ts_interchange (s t u v : tsum G H) :
  ts_eq (ts_plus (ts_plus s t) (ts_plus u v))
        (ts_plus (ts_plus s u) (ts_plus t v)).
Proof.
  refine (te_trans (te_assoc s t (ts_plus u v)) _).
  refine (te_trans (te_plus (ts_refl s) (te_sym (te_assoc t u v))) _).
  refine (te_trans (te_plus (ts_refl s)
                     (te_plus (te_comm t u) (ts_refl v))) _).
  refine (te_trans (te_plus (ts_refl s) (te_assoc u t v)) _).
  exact (te_sym (te_assoc s u (ts_plus t v))).
Qed.
Lemma ts_gen_nat_smul_l (k : nat) (g : carrier G) (h : carrier H) :
  ts_eq (ts_gen (nat_smul G k g) h)
        (nat_smul (CMonTensor G H) k (ts_gen g h)).
Proof.
  induction k as [|j IH].
  - exact (ts_gen_zero_l h).
  - refine (te_trans (te_bilin_l g (nat_smul G j g) h) _).
    exact (te_plus (ts_refl (ts_gen g h)) IH).
Qed.

Lemma ts_gen_nat_smul_r (k : nat) (g : carrier G) (h : carrier H) :
  ts_eq (ts_gen g (nat_smul H k h))
        (nat_smul (CMonTensor G H) k (ts_gen g h)).
Proof.
  induction k as [|j IH].
  - exact (ts_gen_zero_r g).
  - refine (te_trans (te_bilin_r g h (nat_smul H j h)) _).
    exact (te_plus (ts_refl (ts_gen g h)) IH).
Qed.

Lemma ts_gen_nat_smul_balance (n : nat) (g : carrier G) (h : carrier H) :
  ts_eq (ts_gen (nat_smul G n g) h) (ts_gen g (nat_smul H n h)).
Proof. exact (te_trans (ts_gen_nat_smul_l n g h) (te_sym (ts_gen_nat_smul_r n g h))). Qed.
End TensorCalculus.

(** Agreement on generators propagates through sums in either input. *)
Section GeneratorClosure.

Context {G H K : CMonObject}.
Context (f g : CMonHom (CMonTensor G H) K).

Definition AgreeOnL (x : carrier G) : Type :=
  ∀ h : carrier H, cmon_map f (ts_gen x h) ≈ cmon_map g (ts_gen x h).

Definition AgreeOnR (u : carrier H) : Type :=
  ∀ x : carrier G, cmon_map f (ts_gen x u) ≈ cmon_map g (ts_gen x u).

Lemma agreeL_respects (x y : carrier G) : x ≈ y → AgreeOnL x → AgreeOnL y.
Proof.
  intros Hxy Hx h.
  refine (transitivity (proper_morphism (cmon_map f) _ _
                          (te_gen (symmetry Hxy) (reflexivity h))) _).
  refine (transitivity (Hx h) _).
  exact (proper_morphism (cmon_map g) _ _
           (te_gen Hxy (reflexivity h))).
Qed.

Lemma agreeL_zero : AgreeOnL (cmon_zero G).
Proof.
  intro h.
  refine (transitivity (proper_morphism (cmon_map f) _ _
                          (ts_gen_zero_l h)) _).
  refine (transitivity (cmon_map_zero f) _).
  refine (transitivity (symmetry (cmon_map_zero g)) _).
  exact (proper_morphism (cmon_map g) _ _ (te_sym (ts_gen_zero_l h))).
Qed.

Lemma agreeL_plus (x y : carrier G) :
  AgreeOnL x → AgreeOnL y → AgreeOnL (cmon_plus G x y).
Proof.
  intros Hx Hy h.
  refine (transitivity (proper_morphism (cmon_map f) _ _
                          (te_bilin_l x y h)) _).
  refine (transitivity (cmon_map_plus f _ _) _).
  refine (transitivity (cmon_plus_respects K _ _ (Hx h) _ _ (Hy h)) _).
  refine (transitivity (symmetry (cmon_map_plus g _ _)) _).
  exact (proper_morphism (cmon_map g) _ _ (te_sym (te_bilin_l x y h))).
Qed.
Lemma agreeR_zero : AgreeOnR (cmon_zero H).
Proof.
  intro x.
  refine (transitivity (proper_morphism (cmon_map f) _ _
                          (ts_gen_zero_r x)) _).
  refine (transitivity (cmon_map_zero f) _).
  refine (transitivity (symmetry (cmon_map_zero g)) _).
  exact (proper_morphism (cmon_map g) _ _ (te_sym (ts_gen_zero_r x))).
Qed.

Lemma agreeR_plus (u v : carrier H) :
  AgreeOnR u → AgreeOnR v → AgreeOnR (cmon_plus H u v).
Proof.
  intros Hu Hv x.
  refine (transitivity (proper_morphism (cmon_map f) _ _
                          (te_bilin_r x u v)) _).
  refine (transitivity (cmon_map_plus f _ _) _).
  refine (transitivity (cmon_plus_respects K _ _ (Hu x) _ _ (Hv x)) _).
  refine (transitivity (symmetry (cmon_map_plus g _ _)) _).
  exact (proper_morphism (cmon_map g) _ _ (te_sym (te_bilin_r x u v))).
Qed.
End GeneratorClosure.

Arguments AgreeOnL {G H K} f g x.
Arguments AgreeOnR {G H K} f g u.

(* Depth two, left-nested: agreeing on [(a ⊗ b) ⊗ c] suffices.  The outer
   [ts_gen] carries its indices explicitly: with them implicit, the inner
   generator would be elaborated at [tsum X Y] before the outer tensor is
   known, and [carrier ?G] does not unify with a bare [tsum]. *)
Lemma tensor_hom_ext2 {X Y Z K : CMonObject}
      (f g : CMonHom (CMonTensor (CMonTensor X Y) Z) K) :
  (∀ (a : carrier X) (b : carrier Y) (c : carrier Z),
      cmon_map f (@ts_gen (CMonTensor X Y) Z (ts_gen a b) c)
        ≈ cmon_map g (@ts_gen (CMonTensor X Y) Z (ts_gen a b) c)) →
  ∀ s, cmon_map f s ≈ cmon_map g s.
Proof.
  intros Hgen.
  apply (tensor_hom_ext f g).
  intros x c; revert c.
  change (AgreeOnL f g x).
  induction x as [a b| |x1 IH1 x2 IH2].
  - intro c; exact (Hgen a b c).
  - exact (agreeL_zero f g).
  - exact (agreeL_plus f g x1 x2 IH1 IH2).
Qed.

(* Depth two, right-nested: agreeing on [a ⊗ (b ⊗ c)] suffices. *)
Lemma tensor_hom_ext2r {X Y Z K : CMonObject}
      (f g : CMonHom (CMonTensor X (CMonTensor Y Z)) K) :
  (∀ (a : carrier X) (b : carrier Y) (c : carrier Z),
      cmon_map f (@ts_gen X (CMonTensor Y Z) a (ts_gen b c))
        ≈ cmon_map g (@ts_gen X (CMonTensor Y Z) a (ts_gen b c))) →
  ∀ s, cmon_map f s ≈ cmon_map g s.
Proof.
  intros Hgen.
  apply (tensor_hom_ext f g).
  intros a u; revert a.
  change (AgreeOnR f g u).
  induction u as [b c| |u1 IH1 u2 IH2].
  - intro a; exact (Hgen a b c).
  - exact (agreeR_zero f g).
  - exact (agreeR_plus f g u1 u2 IH1 IH2).
Qed.

(* Depth three, fully left-nested: what the pentagon needs. *)
Lemma tensor_hom_ext3 {X Y Z W K : CMonObject}
      (f g : CMonHom (CMonTensor (CMonTensor (CMonTensor X Y) Z) W) K) :
  (∀ (a : carrier X) (b : carrier Y) (c : carrier Z) (d : carrier W),
      cmon_map f (@ts_gen (CMonTensor (CMonTensor X Y) Z) W
                    (@ts_gen (CMonTensor X Y) Z (ts_gen a b) c) d)
        ≈ cmon_map g (@ts_gen (CMonTensor (CMonTensor X Y) Z) W
                        (@ts_gen (CMonTensor X Y) Z (ts_gen a b) c) d)) →
  ∀ s, cmon_map f s ≈ cmon_map g s.
Proof.
  intros Hgen.
  apply (tensor_hom_ext f g).
  intros t d; revert d.
  change (AgreeOnL f g t).
  induction t as [s c| |t1 IH1 t2 IH2].
  - induction s as [a b| |s1 IHs1 s2 IHs2].
    + intro d; exact (Hgen a b c d).
    + exact (agreeL_respects f g _ _
               (te_sym (@ts_gen_zero_l (CMonTensor X Y) Z c))
               (agreeL_zero f g)).
    + exact (agreeL_respects f g _ _
               (te_sym (@te_bilin_l (CMonTensor X Y) Z s1 s2 c))
               (agreeL_plus f g _ _ IHs1 IHs2)).
  - exact (agreeL_zero f g).
  - exact (agreeL_plus f g t1 t2 IH1 IH2).
Qed.

(** ** Unit and associativity comparisons *)
Program Definition CMon_lam@{s +} (A : CMonObject@{s s s}) :
  CMonHom (CMonTensor NMon@{s} A) A :=
  tensor_ump (@Build_Bilinear NMon@{s} A A (fun n a => nat_smul A n a) _ _ _ _ _).
Next Obligation.
  intros A n n' Hn a a' Ha.
  pose proof (NMon_eq n n' Hn) as Hn'.
  rewrite <- Hn'.
  exact (nat_smul_respects A n a a' Ha).
Qed.
Next Obligation.
  intros A n n' a.
  exact (nat_smul_add A n n' a).
Qed.
Next Obligation.
  intros A n a a'.
  exact (nat_smul_plus A n a a').
Qed.

Next Obligation. intros; reflexivity. Qed.
Next Obligation. intros; apply nat_smul_zero. Qed.

Program Definition CMon_lam_inv@{s +} (A : CMonObject@{s s s}) :
  CMonHom A (CMonTensor NMon@{s} A) := {|
  cmon_map := {| morphism := fun a : carrier A => @ts_gen NMon@{s} A NMon_one a |}
|}.
Next Obligation.
  intros A a a' Ha.
  exact (te_gen (reflexivity NMon_one) Ha).
Qed.
Next Obligation.
  intros A.
  exact (ts_gen_zero_r NMon_one).
Qed.
Next Obligation.
  intros A a b.
  exact (te_bilin_r NMon_one a b).
Qed.

Program Definition CMon_rho@{s +} (A : CMonObject@{s s s}) :
  CMonHom (CMonTensor A NMon@{s}) A :=
  tensor_ump (@Build_Bilinear A NMon@{s} A (fun a n => nat_smul A n a) _ _ _ _ _).
Next Obligation.
  intros A a a' Ha n n' Hn.
  pose proof (NMon_eq n n' Hn) as Hn'.
  rewrite <- Hn'.
  exact (nat_smul_respects A n a a' Ha).
Qed.
Next Obligation.
  intros A a a' n.
  exact (nat_smul_plus A n a a').
Qed.
Next Obligation.
  intros A a n n'.
  exact (nat_smul_add A n n' a).
Qed.

Next Obligation. intros; apply nat_smul_zero. Qed.
Next Obligation. intros; reflexivity. Qed.

Program Definition CMon_rho_inv@{s +} (A : CMonObject@{s s s}) :
  CMonHom A (CMonTensor A NMon@{s}) := {|
  cmon_map := {| morphism := fun a : carrier A => @ts_gen A NMon@{s} a NMon_one |}
|}.
Next Obligation.
  intros A a a' Ha.
  exact (te_gen Ha (reflexivity NMon_one)).
Qed.
Next Obligation.
  intros A.
  exact (ts_gen_zero_l NMon_one).
Qed.
Next Obligation.
  intros A a b.
  exact (te_bilin_l a b NMon_one).
Qed.

(** ** The associator

    Built in two stages.  For a fixed [c] the inner mediator sends
    [a ⊗ b] to [a ⊗ (b ⊗ c)]; the outer mediator then sends [s ⊗ c] to
    the value of the inner one at [s].  Bilinearity of the outer map in
    [c] is not a computation on generators — it is an induction over the
    formal sum [s], since [s] is what the inner mediator consumes. *)

Program Definition CMon_assoc_inner (X Y Z : CMonObject) (c : carrier Z) :
  CMonHom (CMonTensor X Y) (CMonTensor X (CMonTensor Y Z)) :=
  tensor_ump (@Build_Bilinear X Y (CMonTensor X (CMonTensor Y Z))
    (fun a b => @ts_gen X (CMonTensor Y Z) a (ts_gen b c)) _ _ _ _ _).
Next Obligation.
  intros X Y Z c a a' Ha b b' Hb.
  exact (@te_gen X (CMonTensor Y Z) a a' (ts_gen b c) (ts_gen b' c)
           Ha (te_gen Hb (reflexivity c))).
Qed.
Next Obligation.
  intros X Y Z c a a' b.
  exact (@te_bilin_l X (CMonTensor Y Z) a a' (ts_gen b c)).
Qed.
Next Obligation.
  intros X Y Z c a b b'.
  refine (te_trans
            (@te_gen X (CMonTensor Y Z)
               a a
               (ts_gen (cmon_plus Y b b') c)
               (cmon_plus (CMonTensor Y Z) (ts_gen b c) (ts_gen b' c))
               (reflexivity a) (te_bilin_l b b' c)) _).
  exact (@te_bilin_r X (CMonTensor Y Z) a (ts_gen b c) (ts_gen b' c)).
Qed.

Next Obligation. intros; apply ts_gen_zero_l. Qed.
Next Obligation. intros X Y Z c a.
  refine (te_trans (@te_gen X (CMonTensor Y Z) a a _ _ (reflexivity a) (ts_gen_zero_l c)) _).
  exact (@ts_gen_zero_r X (CMonTensor Y Z) a). Qed.

Lemma CMon_assoc_inner_respects (X Y Z : CMonObject) (c c' : carrier Z) :
  c ≈ c' →
  ∀ s : carrier (CMonTensor X Y),
    cmon_map (CMon_assoc_inner X Y Z c) s
      ≈ cmon_map (CMon_assoc_inner X Y Z c') s.
Proof.
  intros Hc.
  apply (tensor_hom_ext (CMon_assoc_inner X Y Z c) (CMon_assoc_inner X Y Z c')).
  intros a b; simpl.
  exact (@te_gen X (CMonTensor Y Z) a a (ts_gen b c) (ts_gen b c')
           (reflexivity a) (te_gen (reflexivity b) Hc)).
Qed.

Lemma CMon_assoc_inner_add_r (X Y Z : CMonObject) (c c' : carrier Z)
      (s : carrier (CMonTensor X Y)) :
  cmon_map (CMon_assoc_inner X Y Z (cmon_plus Z c c')) s
    ≈ cmon_plus (CMonTensor X (CMonTensor Y Z))
        (cmon_map (CMon_assoc_inner X Y Z c) s)
        (cmon_map (CMon_assoc_inner X Y Z c') s).
Proof.
  induction s as [a b| |s1 IH1 s2 IH2]; simpl.
  - refine (te_trans
              (@te_gen X (CMonTensor Y Z)
                 a a
                 (ts_gen b (cmon_plus Z c c'))
                 (cmon_plus (CMonTensor Y Z) (ts_gen b c) (ts_gen b c'))
                 (reflexivity a) (te_bilin_r b c c')) _).
    exact (@te_bilin_r X (CMonTensor Y Z) a (ts_gen b c) (ts_gen b c')).
  - exact (te_sym (te_zero_l ts_zero)).
  - refine (te_trans (te_plus IH1 IH2) _).
    exact (ts_interchange _ _ _ _).
Qed.

Program Definition CMon_assoc_to (X Y Z : CMonObject) :
  CMonHom (CMonTensor (CMonTensor X Y) Z) (CMonTensor X (CMonTensor Y Z)) :=
  tensor_ump (@Build_Bilinear (CMonTensor X Y) Z (CMonTensor X (CMonTensor Y Z))
    (fun s c => cmon_map (CMon_assoc_inner X Y Z c) s) _ _ _ _ _).
Next Obligation.
  intros X Y Z s s' Hs c c' Hc.
  refine (transitivity
            (proper_morphism (cmon_map (CMon_assoc_inner X Y Z c)) _ _ Hs) _).
  exact (CMon_assoc_inner_respects X Y Z c c' Hc s').
Qed.
Next Obligation.
  intros X Y Z s s' c.
  exact (cmon_map_plus (CMon_assoc_inner X Y Z c) s s').
Qed.
Next Obligation.
  intros X Y Z s c c'.
  exact (CMon_assoc_inner_add_r X Y Z c c' s).
Qed.

Next Obligation. intros; reflexivity. Qed.
Next Obligation. intros X Y Z s. induction s as [a b| |s IH t J]; simpl.
  - refine (te_trans (@te_gen X (CMonTensor Y Z) a a _ _ (reflexivity a) (ts_gen_zero_r b)) _).
    exact (@ts_gen_zero_r X (CMonTensor Y Z) a).
  - reflexivity.
  - exact (te_trans (te_plus IH J) (te_zero_l _)). Qed.

Program Definition CMon_assoc_from_inner (X Y Z : CMonObject) (a : carrier X) :
  CMonHom (CMonTensor Y Z) (CMonTensor (CMonTensor X Y) Z) :=
  tensor_ump (@Build_Bilinear Y Z (CMonTensor (CMonTensor X Y) Z)
    (fun b c => @ts_gen (CMonTensor X Y) Z (ts_gen a b) c) _ _ _ _ _).
Next Obligation.
  intros X Y Z a b b' Hb c c' Hc.
  exact (@te_gen (CMonTensor X Y) Z (ts_gen a b) (ts_gen a b') c c'
           (te_gen (reflexivity a) Hb) Hc).
Qed.
Next Obligation.
  intros X Y Z a b b' c.
  refine (te_trans
            (@te_gen (CMonTensor X Y) Z
               (ts_gen a (cmon_plus Y b b'))
               (cmon_plus (CMonTensor X Y) (ts_gen a b) (ts_gen a b'))
               c c
               (te_bilin_r a b b') (reflexivity c)) _).
  exact (@te_bilin_l (CMonTensor X Y) Z (ts_gen a b) (ts_gen a b') c).
Qed.
Next Obligation.
  intros X Y Z a b c c'.
  exact (@te_bilin_r (CMonTensor X Y) Z (ts_gen a b) c c').
Qed.

Next Obligation. intros X Y Z a c.
  refine (te_trans (@te_gen (CMonTensor X Y) Z _ _ c c (ts_gen_zero_r a) (reflexivity c)) _).
  exact (@ts_gen_zero_l (CMonTensor X Y) Z c). Qed.
Next Obligation. intros; apply ts_gen_zero_r. Qed.

Lemma CMon_assoc_from_inner_respects (X Y Z : CMonObject) (a a' : carrier X) :
  a ≈ a' →
  ∀ u : carrier (CMonTensor Y Z),
    cmon_map (CMon_assoc_from_inner X Y Z a) u
      ≈ cmon_map (CMon_assoc_from_inner X Y Z a') u.
Proof.
  intros Ha.
  apply (tensor_hom_ext (CMon_assoc_from_inner X Y Z a)
                        (CMon_assoc_from_inner X Y Z a')).
  intros b c; simpl.
  exact (@te_gen (CMonTensor X Y) Z (ts_gen a b) (ts_gen a' b) c c
           (te_gen Ha (reflexivity b)) (reflexivity c)).
Qed.

Lemma CMon_assoc_from_inner_add_l (X Y Z : CMonObject) (a a' : carrier X)
      (u : carrier (CMonTensor Y Z)) :
  cmon_map (CMon_assoc_from_inner X Y Z (cmon_plus X a a')) u
    ≈ cmon_plus (CMonTensor (CMonTensor X Y) Z)
        (cmon_map (CMon_assoc_from_inner X Y Z a) u)
        (cmon_map (CMon_assoc_from_inner X Y Z a') u).
Proof.
  induction u as [b c| |u1 IH1 u2 IH2]; simpl.
  - refine (te_trans
              (@te_gen (CMonTensor X Y) Z
                 (ts_gen (cmon_plus X a a') b)
                 (cmon_plus (CMonTensor X Y) (ts_gen a b) (ts_gen a' b))
                 c c
                 (te_bilin_l a a' b) (reflexivity c)) _).
    exact (@te_bilin_l (CMonTensor X Y) Z (ts_gen a b) (ts_gen a' b) c).
  - exact (te_sym (te_zero_l ts_zero)).
  - refine (te_trans (te_plus IH1 IH2) _).
    exact (ts_interchange _ _ _ _).
Qed.

Program Definition CMon_assoc_from (X Y Z : CMonObject) :
  CMonHom (CMonTensor X (CMonTensor Y Z)) (CMonTensor (CMonTensor X Y) Z) :=
  tensor_ump (@Build_Bilinear X (CMonTensor Y Z) (CMonTensor (CMonTensor X Y) Z)
    (fun a u => cmon_map (CMon_assoc_from_inner X Y Z a) u) _ _ _ _ _).
Next Obligation.
  intros X Y Z a a' Ha u u' Hu.
  refine (transitivity
            (proper_morphism (cmon_map (CMon_assoc_from_inner X Y Z a))
               _ _ Hu) _).
  exact (CMon_assoc_from_inner_respects X Y Z a a' Ha u').
Qed.
Next Obligation.
  intros X Y Z a a' u.
  exact (CMon_assoc_from_inner_add_l X Y Z a a' u).
Qed.
Next Obligation.
  intros X Y Z a u u'.
  exact (cmon_map_plus (CMon_assoc_from_inner X Y Z a) u u').
Qed.

Next Obligation. intros X Y Z u. induction u as [b c| |s IH t J]; simpl.
  - refine (te_trans (@te_gen (CMonTensor X Y) Z _ _ c c (ts_gen_zero_l b) (reflexivity c)) _).
    exact (@ts_gen_zero_l (CMonTensor X Y) Z c).
  - reflexivity.
  - exact (te_trans (te_plus IH J) (te_zero_l _)). Qed.
Next Obligation. intros; reflexivity. Qed.

(** ** The structural isomorphisms *)

Program Definition CMon_unit_left_iso@{s o + | s < o +} (x : CMonObject@{s s s}) :
  @Isomorphism CMon@{o s} (CMonTensor NMon@{s} x) x := {|
  to   := CMon_lam x;
  from := CMon_lam_inv x
|}.
Next Obligation.
  intros x a; simpl.
  exact (nat_smul_one x a).
Qed.
Next Obligation.
  intros x s; revert s.
  apply tensor_hom_ext.
  intros n a; simpl.
  refine (te_trans (te_sym (@ts_gen_nat_smul_balance NMon x n NMon_one a)) _).
  rewrite (nat_smul_NMon_one n).
  exact (ts_refl _).
Qed.

Program Definition CMon_unit_right_iso@{s o + | s < o +} (x : CMonObject@{s s s}) :
  @Isomorphism CMon@{o s} (CMonTensor x NMon@{s}) x := {|
  to   := CMon_rho x;
  from := CMon_rho_inv x
|}.
Next Obligation.
  intros x a; simpl.
  exact (nat_smul_one x a).
Qed.
Next Obligation.
  intros x s; revert s.
  apply tensor_hom_ext.
  intros a n; simpl.
  refine (te_trans (@ts_gen_nat_smul_balance x NMon n a NMon_one) _).
  rewrite (nat_smul_NMon_one n).
  exact (ts_refl _).
Qed.

Program Definition CMon_tensor_assoc_iso@{s o + | s < o +} (x y z : CMonObject@{s s s}) :
  @Isomorphism CMon@{o s} (CMonTensor (CMonTensor x y) z) (CMonTensor x (CMonTensor y z)) := {|
  to   := CMon_assoc_to x y z;
  from := CMon_assoc_from x y z
|}.
Next Obligation.
  intros x y z s; revert s.
  apply tensor_hom_ext2r.
  intros a b c; simpl.
  exact (ts_refl _).
Qed.
Next Obligation.
  intros x y z s; revert s.
  apply tensor_hom_ext2.
  intros a b c; simpl.
  exact (ts_refl _).
Qed.

(** ** The monoidal structure

    Each naturality square and each coherence law reduces, through the
    extensionality principles above, to a computation on generators. *)

#[export] Program Instance CMon_Monoidal@{s o + | s < o +} :
  @Monoidal CMon@{o s} := {|
  I            := NMon;
  tensor       := CMonTensor_Functor;
  unit_left    := CMon_unit_left_iso;
  unit_right   := CMon_unit_right_iso;
  tensor_assoc := CMon_tensor_assoc_iso
|}.
Next Obligation.
  (* to_unit_left_natural *)
  intros x y g s; revert s.
  apply tensor_hom_ext.
  intros n a; simpl.
  exact (nat_smul_hom g n a).
Qed.
Next Obligation.
  (* from_unit_left_natural *)
  intros x y g a; simpl.
  exact (ts_refl _).
Qed.
Next Obligation.
  (* to_unit_right_natural *)
  intros x y g s; revert s.
  apply tensor_hom_ext.
  intros a n; simpl.
  exact (nat_smul_hom g n a).
Qed.
Next Obligation.
  (* from_unit_right_natural *)
  intros x y g a; simpl.
  exact (ts_refl _).
Qed.
Next Obligation.
  (* to_tensor_assoc_natural *)
  intros x y z w v u g h i s; revert s.
  apply tensor_hom_ext2.
  intros a b c; simpl.
  exact (ts_refl _).
Qed.
Next Obligation.
  (* from_tensor_assoc_natural *)
  intros x y z w v u g h i s; revert s.
  apply tensor_hom_ext2r.
  intros a b c; simpl.
  exact (ts_refl _).
Qed.
Next Obligation.
  (* triangle_identity *)
  intros x y s; revert s.
  apply tensor_hom_ext2.
  intros a n b; simpl.
  exact (@ts_gen_nat_smul_balance x y n a b).
Qed.
Next Obligation.
  (* pentagon_identity *)
  intros x y z w s; revert s.
  apply tensor_hom_ext3.
  intros a b c d; simpl.
  exact (ts_refl _).
Qed.

(** ** The symmetry

    The braiding is the factorization of (a, b) ↦ b ⊗ a.  Its naturality,
    its involutivity and both hexagons are generator computations: each
    side sends a generator to the same term. *)

Program Definition CMon_braid (A B : CMonObject) :
  CMonHom (CMonTensor A B) (CMonTensor B A) :=
  tensor_ump (@Build_Bilinear A B (CMonTensor B A)
    (fun a b => ts_gen b a) _ _ _ _ _).
Next Obligation.
  intros A B a a' Ha b b' Hb.
  exact (te_gen Hb Ha).
Qed.
Next Obligation.
  intros A B a a' b.
  exact (te_bilin_r b a a').
Qed.
Next Obligation.
  intros A B a b b'.
  exact (te_bilin_l b b' a).
Qed.

Next Obligation. intros; apply ts_gen_zero_r. Qed.
Next Obligation. intros; apply ts_gen_zero_l. Qed.

#[export] Program Instance CMon_Braided@{s o + | s < o +} :
  @BraidedMonoidal CMon@{o s} := {|
  braided_is_monoidal := CMon_Monoidal;
  braid               := CMon_braid
|}.
Next Obligation.
  (* braid_natural *)
  intros x y g z w h s; revert s.
  apply tensor_hom_ext.
  intros a c; simpl.
  exact (ts_refl _).
Qed.
Next Obligation.
  (* hexagon_identity *)
  intros x y z s; revert s.
  apply tensor_hom_ext2.
  intros a b c; simpl.
  exact (ts_refl _).
Qed.
Next Obligation.
  (* hexagon_identity_sym *)
  intros x y z s; revert s.
  apply tensor_hom_ext2r.
  intros a b c; simpl.
  exact (ts_refl _).
Qed.

#[export] Program Instance CMon_Symmetric@{s o + | s < o +} :
  @SymmetricMonoidal CMon@{o s} := {|
  symmetric_is_braided := CMon_Braided
|}.
Next Obligation.
  (* braid_invol *)
  intros x y s; revert s.
  apply tensor_hom_ext.
  intros a b; simpl.
  exact (ts_refl _).
Qed.
