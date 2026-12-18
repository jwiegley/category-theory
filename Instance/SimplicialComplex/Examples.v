From Stdlib Require Import List.
Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Powerset.
Require Import Category.Instance.Powerset.
Require Import Category.Instance.Powerset.BooleanAlgebra.
Require Import Category.Instance.FinSet.Skeleton.
Require Import Category.Instance.Pos.
Require Import Category.Instance.SimplicialComplex.FiniteSubsets.
Require Import Category.Instance.SimplicialComplex.
Require Import Category.Instance.SimplicialComplex.Order.

(** On Fin n, every subset is bounded by the standard enumeration. *)
Section FiniteComplexes.
Local Abbreviation V := Powerset_Prop_fin_object.
Lemma finite_vertices_cover n (S : carrier (Powerset_Prop_obj (V n))) :
  subset_finitely_bounded S.
Proof.
  exists (fin_enum n); intros x hx; exists x; split; [apply fin_enum_full|constructor; reflexivity].
Qed.

Definition sc_simplex (n : nat) : SimplicialComplex := bundle_complex (complex_top (V n)).
Lemma sc_simplex_faces n (S : carrier (Powerset_Prop_obj (V n))) :
  sc_face (sc_simplex n) S <-> subset_inhabited S.
Proof.
  split; [apply sc_face_inhabited|].
  intro hs; repeat split; [exact hs|apply finite_vertices_cover|intros []].
Qed.

(** A face of the boundary has a witnessed omitted vertex. Mere negation
    of full membership does not construct such a witness for an arbitrary
    predicate, even on these finite vertex sets. *)
Definition finite_boundary_faces (n : nat) : FacesOn (V n).
Proof.
  unshelve refine {| fixed_face := fun S => subset_inhabited S /\ ex (fun x : V n => ~ S x) |}.
  - intros S T e; split; intros [h [x hx]]; split.
    + exact (proj1 (subset_inhabited_respects S T e) h).
    + exists x; intro ht; exact (hx (proj2 (e x) ht)).
    + exact (proj2 (subset_inhabited_respects S T e) h).
    + exists x; intro hs; exact (hx (proj1 (e x) hs)).
  - intros S [h _]; exact h.
  - intros; apply finite_vertices_cover.
  - intros S T [_ [x hx]] inc h; split; [exact h|].
    exists x; intro ht; exact (hx (inc x ht)).
Defined.

(** The boundary contains every vertex when there are at least two.
    Its omitted vertex is given explicitly, not by excluded middle. *)
Definition sc_boundary (n : nat) (two : le 2 n) : SimplicialComplex.
Proof.
  refine (bundle_complex {| complex_faces := finite_boundary_faces n |}).
  destruct n as [|[|n]]; [exfalso; inversion two | exfalso; inversion two; inversion H0 |].
  intro v; split.
  - exists v; apply Powerset_squash_intro; reflexivity.
  - apply (Fin.caseS' v (fun v => ex (fun x : V (S (S n)) => ~ @Powerset_Prop_singleton_map (V (S (S n))) v x))).
    + exists (Fin.FS Fin.F1); intro h.
      change (Powerset_squash (@eq (Fin.t (S (S n))) Fin.F1 (Fin.FS Fin.F1))) in h.
      apply h; discriminate.
    + intro w; exists Fin.F1; intro h.
      change (Powerset_squash (@eq (Fin.t (S (S n))) (Fin.FS w) Fin.F1)) in h.
      apply h; discriminate.
Defined.

Definition sc_boundary_inclusion (n : nat) (two : le 2 n) :
  SimplicialMap (sc_boundary n two) (sc_simplex n).
Proof.
  unshelve refine (@Build_SimplicialMap (sc_boundary n two) (sc_simplex n) setoid_morphism_id _).
  intros S h; apply (proj2 (sc_simplex_faces _ _)), subset_inhabited_image.
  exact (sc_face_inhabited (sc_boundary n two) S h).
Defined.

Local Definition two_le_three : le 2 3 := le_S _ _ (le_n 2).
Lemma sc_simplex3_no_boundary_identity (f : SimplicialMap (sc_simplex 3) (sc_boundary 3 two_le_three)) :
  (∀ x : V 3, sc_map f x ≈ x) -> False.
Proof.
  intro H.
  assert (h : sc_face (sc_simplex 3) (@subset_top (V 3))).
  { apply (proj2 (sc_simplex_faces 3 _)); exists Fin.F1; apply subset_top_at; exact I. }
  destruct (sc_map_faces f _ h) as [_ [x hx]].
  apply hx, Powerset_squash_intro; exists x; split;
    [apply subset_top_at; exact I | exact (H x)].
Qed.

Definition sc_simplex_collapse : SimplicialMap (sc_simplex 2) (sc_simplex 1).
Proof.
  unshelve refine (@Build_SimplicialMap (sc_simplex 2) (sc_simplex 1)
    (@Build_SetoidMorphism (V 2) (is_setoid (V 2)) (V 1) (is_setoid (V 1)) (fun _ => Fin.F1) _) _).
  - intros x y e; reflexivity.
  - intros S h; apply (proj2 (sc_simplex_faces _ _)), subset_inhabited_image.
    exact (sc_face_inhabited (sc_simplex 2) S h).
Defined.

Example sc_collapse_identifies_vertices :
  sc_map sc_simplex_collapse Fin.F1 ≈ sc_map sc_simplex_collapse (Fin.FS Fin.F1).
Proof. reflexivity. Qed.
Lemma sc_collapse_image_singleton :
  Powerset_Prop_image (sc_map sc_simplex_collapse) (@subset_top (V 2))
  ≈ @Powerset_Prop_singleton_map (V 1) Fin.F1.
Proof.
  intro y; split.
  - intro h; apply h; intros [x [_ e]]; apply Powerset_squash_intro; exact e.
  - intro h; change (Powerset_squash (@eq (Fin.t 1) Fin.F1 y)) in h.
    apply h; intro e; apply Powerset_squash_intro.
    exists Fin.F1; split; [apply subset_top_at; exact I|exact e].
Qed.
End FiniteComplexes.

(** An order complex has as faces the finite inhabited chains. The
    chain condition is Prop-valued, so image witnesses can be eliminated
    into it without choosing representatives of the vertices. *)
Section OrderComplexes.
Context (P : PosetObject).
Local Abbreviation V := (pos_setoid P).
Local Abbreviation Sub := (carrier (Powerset_Prop_obj V)).
Definition chain_subset (S : Sub) : Prop :=
  ∀ x y : V, S x -> S y -> pos_le P x y \/ pos_le P y x.

Definition order_faces : FacesOn V.
Proof.
  unshelve refine {| fixed_face := fun S => subset_inhabited S /\ subset_finitely_bounded S /\ chain_subset S |}.
  - intros S T e; split; intros [h [b c]]; repeat split.
    + exact (proj1 (subset_inhabited_respects S T e) h).
    + exact (proj1 (subset_finitely_bounded_respects S T e) b).
    + intros x y hx hy; apply c; [apply (proj2 (e x))|apply (proj2 (e y))]; assumption.
    + exact (proj2 (subset_inhabited_respects S T e) h).
    + exact (proj2 (subset_finitely_bounded_respects S T e) b).
    + intros x y hx hy; apply c; [apply (proj1 (e x))|apply (proj1 (e y))]; assumption.
  - intros S [h _]; exact h.
  - intros S [_ [h _]]; exact h.
  - intros S T [_ [b c]] sub inh; repeat split; [exact inh|eapply subset_finitely_bounded_down; eauto|].
    intros x y hx hy; exact (c x y (sub x hx) (sub y hy)).
Defined.

Definition sc_order_complex : SimplicialComplex.
Proof using P.
  refine (bundle_complex {| complex_faces := order_faces |}).
  intro v; repeat split.
  - exists v; apply Powerset_squash_intro; reflexivity.
  - apply subset_finitely_bounded_singleton.
  - intros x y hx hy.
    change (Powerset_squash (@equiv _ (is_setoid V) v x)) in hx.
    change (Powerset_squash (@equiv _ (is_setoid V) v y)) in hy.
    apply hx; intro evx; apply hy; intro evy; left.
    apply (proj1 (pos_le_respects P v x evx v y evy)), pos_refl.
Defined.
End OrderComplexes.

Definition sc_monotone_map {P Q : PosetObject} (f : MonoHom P Q) :
  SimplicialMap (sc_order_complex P) (sc_order_complex Q).
Proof.
  refine (@Build_SimplicialMap (sc_order_complex P) (sc_order_complex Q) (mono_fn f) _).
  intros S [h [b c]]; repeat split.
  - now apply subset_inhabited_image.
  - now apply subset_finitely_bounded_image.
  - intros y z hy hz; apply hy; intros [x [hx exy]].
    apply hz; intros [w [hw ewz]].
    destruct (c x w hx hw) as [xw|wx].
    + left; apply (proj1 (pos_le_respects Q (f x) y exy (f w) z ewz)), (mono_le f); exact xw.
    + right; apply (proj1 (pos_le_respects Q (f w) z ewz (f x) y exy)), (mono_le f); exact wx.
Defined.

#[local] Obligation Tactic := idtac.
Program Definition SCpx_OrderComplex : Pos ⟶ SCpx := {|
  fobj := sc_order_complex;
  fmap := fun _ _ f => sc_monotone_map f
|}.
Next Obligation. intros P Q f g e x; exact (e x). Qed.
Next Obligation. intros P x; reflexivity. Qed.
Next Obligation. intros P Q R f g x; reflexivity. Qed.
