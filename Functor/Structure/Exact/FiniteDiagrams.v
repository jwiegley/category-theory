Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Construction.Quotient.
Require Import Category.Structure.Terminal.
Require Import Category.Structure.Cartesian.
Require Import Category.Structure.Cone.
Require Import Category.Structure.Limit.
Require Import Category.Structure.Limit.Preservation.
Require Import Category.Structure.Limit.Product.
Require Import Category.Structure.Limit.Product.Finite.
Require Import Category.Structure.Limit.FromProducts.
Require Import Category.Structure.Limit.Finite.
Require Import Category.Structure.Equalizer.Fork.
Require Import Category.Functor.Structure.Additive.
From Stdlib Require Import Vectors.Fin.

(** * Preservation of limits of finite diagrams

    The argument uses no enrichment. Finite products are folds of
    terminal and binary products. The object set of a finite category
    is a retract of its arrow enumeration; the enumeration need not be
    injective and no decidable equality of objects is required. *)

Section FiniteProducts.
Context {C D : Category} {TC : @Terminal C} {PC : @Cartesian C} (G : C ⟶ D).
Context (T : IsTerminalObj (G (@terminal_obj C TC))).
Context (B : ∀ x y : C, BinaryProductLegs
  (fmap[G] (@exl C PC x y)) (fmap[G] (@exr C PC x y))).

Definition mapped_fin_product (n : nat) (f : Fin.t n → C) :
  IsIndexedProduct (fun i => G (f i)) (G (fin_prod n f))
    (fun i => fmap[G] (fin_proj n f i)).
Proof using Type T B.
  revert f; induction n as [|n IH]; intro f; constructor; intros z h.
  - refine {| unique_obj := unique_obj (T z) |}.
    + intro i; destruct (Fin.case0 (fun _ => False) i).
    + intros v _; exact (uniqueness (T z) v I).
  - pose (tail := fun j : Fin.t n => f (Fin.FS j)).
    pose (U := iprod_desc (IH tail) (fun j => h (Fin.FS j))).
    pose (V := B (f Fin.F1) (fin_prod n tail) z (h Fin.F1) (unique_obj U)).
    destruct (unique_property V) as [V1 V2].
    refine {| unique_obj := unique_obj V |}.
    + intro i. refine (Fin.caseS' i
        (fun j => fmap[G] (fin_proj (S n) f j) ∘ unique_obj V ≈ h j) V1 _).
      intro j. change (fmap[G] (fin_proj n tail j ∘ exr) ∘ unique_obj V ≈ h (Fin.FS j)).
      rewrite fmap_comp, <- comp_assoc, V2; exact (unique_property U j).
    + intros v Hv; apply (uniqueness V); split; [exact (Hv Fin.F1) |].
      symmetry. apply (uniqueness U). intro j.
      rewrite comp_assoc, <- fmap_comp. exact (Hv (Fin.FS j)).
Defined.
End FiniteProducts.

Section Retract.
Context {C D : Category} (G : C ⟶ D).
Context {A B : Type} (down : A → B) (idx : B → A) (rt : ∀ b, down (idx b) = b).
Context (fam : B → C) {p q : C}
  (pp : ∀ b, p ~> fam b) (pq : ∀ a, q ~> fam (down a))
  (P : IsIndexedProduct fam p pp) (Q : IsIndexedProduct (fun a => fam (down a)) q pq).
Context (MQ : IsIndexedProduct (fun a => G (fam (down a))) (G q)
               (fun a => fmap[G] (pq a))).

Local Definition expand_product : p ~> q :=
  unique_obj (iprod_desc Q (fun a => pp (down a))).
Local Definition select_product : q ~> p :=
  unique_obj (iprod_desc P (fun b => rp_cast down idx rt fam b ∘ pq (idx b))).

Local Lemma expand_leg a : pq a ∘ expand_product ≈ pp (down a).
Proof. exact (unique_property (iprod_desc Q _) a). Qed.
Local Lemma select_leg b : pp b ∘ select_product ≈ rp_cast down idx rt fam b ∘ pq (idx b).
Proof. exact (unique_property (iprod_desc P _) b). Qed.
Local Lemma select_expand : select_product ∘ expand_product ≈ id.
Proof using Type P.
  apply (pe_iprod_ext P); intro b.
  rewrite comp_assoc, select_leg, <- comp_assoc, expand_leg, id_right.
  exact (rp_cast_family down idx rt fam pq Q pp b).
Qed.

Local Lemma mapped_cast {z : D} (h : ∀ b, z ~> G (fam b)) (b : B) :
  fmap[G] (rp_cast down idx rt fam b) ∘ h (down (idx b)) ≈ h b.
Proof.
  unfold rp_cast. generalize (rt b); generalize (down (idx b)).
  intros b' e; destruct e. rewrite fmap_id. apply id_left.
Qed.

(** Restrict a preserved product to a retract of its indices. The split
    pair is in the source; applying the functor preserves its split
    equation before any universal property is asked of the image. *)
Definition mapped_retract_product : IsIndexedProduct (fun b => G (fam b)) (G p)
  (fun b => fmap[G] (pp b)).
Proof using Type A P Q MQ down idx rt pq.
  constructor; intros z h.
  pose (U := iprod_desc MQ (fun a => h (down a))).
  refine {| unique_obj := fmap[G] select_product ∘ unique_obj U |}.
  - intro b. rewrite comp_assoc, <- fmap_comp, select_leg, fmap_comp,
      <- comp_assoc, (unique_property U (idx b)).
    apply mapped_cast.
  - intros v Hv.
    assert (M : unique_obj U ≈ fmap[G] expand_product ∘ v).
    { apply (uniqueness U); intro a. rewrite comp_assoc, <- fmap_comp, expand_leg.
      apply Hv. }
    rewrite M, comp_assoc, <- fmap_comp, select_expand, fmap_id; apply id_left.
Defined.
End Retract.

Section FiniteDiagrams.
Context {C D : Category} {TC : @Terminal C} {PC : @Cartesian C}
  (E : HasEqualizers C) (G : C ⟶ D)
  (T : IsTerminalObj (G (@terminal_obj C TC)))
  (B : ∀ x y : C, BinaryProductLegs
    (fmap[G] (@exl C PC x y)) (fmap[G] (@exr C PC x y)))
  (GE : PreservesEqualizers G).
Context {J : Category} (H : FiniteCategory J) (K : J ⟶ C).

Let P := @Cartesian_Terminal_HasFiniteProducts C PC TC.
Let pr := fl_P_proj P E H K.
Let qr := fl_Q_proj P H K.
Let s := fl_s P E H K.
Let t := fl_t P E H K.
Let e := fl_incl P E H K.

Local Definition object_product_image :
  IsIndexedProduct (fun x : J => G (K x)) (G (fl_P P E H K))
    (fun x => fmap[G] (pr x)) :=
  mapped_retract_product G (fc_dom H) (fc_obj_idx H) (fc_obj_rt H)
    (fun x : J => K x) pr (fl_P0_proj P H K)
    (fl_P_ump P E H K) (fl_P0_ump P H K)
    (mapped_fin_product G T B _ (fl_ofam H K)).

Local Definition arrow_product_image :
  IsIndexedProduct (fun i => G (K (fc_cod H i))) (G (fl_Q P H K))
    (fun i => fmap[G] (qr i)) :=
  mapped_fin_product G T B _ (fl_afam H K).

Local Lemma image_s_proj i :
  fmap[G] (qr i) ∘ fmap[G] s ≈ fmap[G] (pr (fc_cod H i)).
Proof. rewrite <- fmap_comp; apply fmap_respects, fl_s_proj. Qed.

Local Lemma image_t_proj i :
  fmap[G] (qr i) ∘ fmap[G] t ≈ fmap[G ◯ K] (fc_arrow H i) ∘ fmap[G] (pr (fc_dom H i)).
Proof.
  rewrite <- fmap_comp.
  transitivity (fmap[G] (fmap[K] (fc_arrow H i) ∘ pr (fc_dom H i))).
  - apply fmap_respects, fl_t_proj.
  - exact (@fmap_comp C D G _ _ _ (fmap[K] (fc_arrow H i)) (pr (fc_dom H i))).
Qed.

Local Definition image_cone : Cone (G ◯ K) :=
  pe_cone (G ◯ K) _ object_product_image (fc_Generates H) _ arrow_product_image
    (fmap[G] s) (fmap[G] t) image_s_proj image_t_proj (fmap[G] e)
    (GE _ _ s t _ e (fl_incl_IsEqualizer P E H K)).

Local Definition image_limiting : IsLimitCone image_cone :=
  pe_limiting (G ◯ K) _ object_product_image (fc_Generates H) _ arrow_product_image
    (fmap[G] s) (fmap[G] t) image_s_proj image_t_proj (fmap[G] e)
    (GE _ _ s t _ e (fl_incl_IsEqualizer P E H K)).

Local Definition image_cone_iso : ConeIso image_cone (FCone G (fl_cone P E H K)).
Proof.
  exists iso_id; intro x.
  change (fmap[G] (pr x ∘ e) ∘ id ≈ fmap[G] (pr x) ∘ fmap[G] e).
  rewrite id_right; apply fmap_comp.
Defined.

(** Preservation of terminal objects, binary products and equalizers
    suffices on every finite shape, at the actual image cone. *)
Definition finite_diagram_preservation : PreservesLimitCone K G :=
  fun N HN => limitcone_transport
    (FCone_iso G (limitcone_iso (fl_limiting P E H K) HN))
    (limitcone_transport image_cone_iso image_limiting).
End FiniteDiagrams.
