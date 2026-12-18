Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Construction.Comma.
Require Import Category.Functor.Diagonal.
Require Import Category.Instance.One.
Require Import Category.Theory.Universal.Arrow.
Require Import Category.Theory.WeaklyInitial.

(** * Weak universal arrows (Mac Lane §X.2)

    A weak universal arrow chooses factorizations, without asserting that
    any two choices are equivalent. It is a weakly initial object of the
    corresponding comma category. A family version permits a different
    member for each target, exactly as [WeaklyInitialFamily] does. *)
Section WeakUniversal.
Context {C D : Category} (G : D ⟶ C) (x : C).

Record WeakUniversalArrow := {
  weak_arrow_obj : D;
  weak_arrow : x ~{C}~> G weak_arrow_obj;
  weak_arrow_factor : ∀ (d : D) (f : x ~{C}~> G d),
    { g : weak_arrow_obj ~{D}~> d & f ≈ fmap[G] g ∘ weak_arrow }
}.


Definition weak_arrow_of_universal (U : UniversalArrow x G) : WeakUniversalArrow :=
  {| weak_arrow_obj := @arrow_obj C D x G U;
     weak_arrow := @arrow C D x G U;
     weak_arrow_factor := fun d f =>
       (unique_obj (@ump_universal_arrows _ _ x G U d f);
        unique_property (@ump_universal_arrows _ _ x G U d f)) |}.

Definition weak_arrow_comma_obj (U : WeakUniversalArrow) : (=(x) ↓ G) :=
  ((ttt,weak_arrow_obj U);weak_arrow U).

Definition weak_arrow_initial (U : WeakUniversalArrow) :
  WeaklyInitial (weak_arrow_comma_obj U).
Proof.
  intros [[[] d] f]. destruct (weak_arrow_factor U d f) as [g Hg].
  refine ((ttt,g); _); simpl. rewrite id_right. exact Hg.
Defined.

Definition weak_arrow_from_initial (j : (=(x) ↓ G)) (W : WeaklyInitial j) :
  WeakUniversalArrow.
Proof.
  destruct j as [[[] d] a].
  refine {| weak_arrow_obj := d; weak_arrow := a |}.
  intros e f. destruct (W ((ttt,e);f)) as [[[] g] Hg].
  exists g. simpl in Hg. rewrite id_right in Hg. exact Hg.
Defined.

Definition WeakUniversalFamily : Type := WeaklyInitialFamily (=(x) ↓ G).
Definition weak_arrow_family (U : WeakUniversalArrow) : WeakUniversalFamily :=
  wif_of_weakly_initial (weak_arrow_initial U).

Definition weak_family_arrow (W : WeakUniversalFamily) (d : D) (f : x ~{C}~> G d) :
  { i : wif_index W &
    { g : snd (`1 (wif_obj W i)) ~{D}~> d &
      f ≈ fmap[G] g ∘ `2 (wif_obj W i) } }.
Proof.
  destruct (wif_cover W ((ttt,d);f)) as [i [[[] g] Hg]].
  exists i, g. simpl in Hg. rewrite id_right in Hg. exact Hg.
Defined.
End WeakUniversal.

Arguments weak_arrow_obj {_ _ _ _} _.
Arguments weak_arrow {_ _ _ _} _.
Arguments weak_arrow_factor {_ _ _ _} _ _ _.

Section FamilyBridge.
Context {D : Category}.
Definition weak_family_from_wif (W : WeaklyInitialFamily D) :
  WeakUniversalFamily (Erase D) ttt.
Proof.
  refine (@Build_WeaklyInitialFamily (=(ttt : obj[_1]) ↓ Erase D) (wif_index W)
    (fun i => ((ttt,wif_obj W i); ttt)) _).
  intros [[[] d] []]. destruct (wif_cover W d) as [i f].
  exists i. exact ((ttt,f); eq_refl).
Defined.

Definition wif_from_weak_family (W : WeakUniversalFamily (Erase D) ttt) :
  WeaklyInitialFamily D.
Proof.
  refine {| wif_index := wif_index W;
            wif_obj := fun i => snd (`1 (wif_obj W i)) |}.
  intro d. destruct (weak_family_arrow (Erase D) ttt W d ttt) as [i [f _]].
  exact (i; f).
Defined.

Example wif_bridge_index (W : WeaklyInitialFamily D) :
  wif_index (wif_from_weak_family (weak_family_from_wif W)) = wif_index W := eq_refl.
Example wif_bridge_obj (W : WeaklyInitialFamily D) (i : wif_index W) :
  wif_obj (wif_from_weak_family (weak_family_from_wif W)) i = wif_obj W i := eq_refl.
End FamilyBridge.
