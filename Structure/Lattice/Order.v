Require Import Category.Lib.
Require Import Category.Instance.Sets.
Require Import Category.Structure.Lattice.

(** The order of a bounded setoid lattice.  Both descriptions of [x ≤ y]
    below are equations in the given setoid: neither needs Leibniz equality
    of elements, nor a second, independently specified order. *)
Section LatticeOrder.
Context (L : SetoidLattice).
Local Infix "⊓" := (sl_meet L) (at level 40).
Local Infix "⊔" := (sl_join L) (at level 50).

Definition lattice_le (x y : carrier L) := x ⊓ y ≈ x.

#[export] Instance lattice_le_respects : Proper (equiv ==> equiv ==> iffT) lattice_le.
Proof.
  intros x x' hx y y' hy; unfold lattice_le; split; intro h.
  - rewrite <- hx, <- hy; exact h.
  - rewrite hx, hy; exact h.
Qed.

Lemma lattice_le_join (x y : carrier L) : lattice_le x y ↔ x ⊔ y ≈ y.
Proof.
  unfold lattice_le; split; intro h.
  - transitivity (y ⊔ (y ⊓ x)).
    + rewrite (sl_meet_comm L y x), h; apply sl_join_comm.
    + apply sl_absorb_join.
  - transitivity (x ⊓ (x ⊔ y)).
    + rewrite h; reflexivity.
    + apply sl_absorb_meet.
Qed.

Lemma lattice_le_refl (x : carrier L) : lattice_le x x.
Proof. apply sl_meet_idem. Qed.

Lemma lattice_le_trans (x y z : carrier L) :
  lattice_le x y → lattice_le y z → lattice_le x z.
Proof.
  unfold lattice_le; intros h k. transitivity ((x ⊓ y) ⊓ z).
  - rewrite h; reflexivity.
  - now rewrite sl_meet_assoc, k.
Qed.

Lemma lattice_le_antisym (x y : carrier L) :
  lattice_le x y → lattice_le y x → x ≈ y.
Proof.
  intros h k; transitivity (x ⊓ y); [symmetry; exact h|].
  rewrite sl_meet_comm; exact k.
Qed.

Lemma lattice_bot_le (x : carrier L) : lattice_le (sl_bot L) x.
Proof.
  destruct (lattice_le_join (sl_bot L) x) as [_ le_of_join].
  apply le_of_join, sl_join_bot_l.
Qed.

Lemma lattice_le_top (x : carrier L) : lattice_le x (sl_top L).
Proof. apply sl_meet_top_r. Qed.

Lemma lattice_le_meet (x y z : carrier L) :
  lattice_le x (y ⊓ z) ↔ (lattice_le x y ∧ lattice_le x z).
Proof.
  split.
  - intro h; split.
    + eapply lattice_le_trans; [exact h|].
      unfold lattice_le; rewrite (sl_meet_comm L (y ⊓ z) y), <- sl_meet_assoc,
        sl_meet_idem; reflexivity.
    + eapply lattice_le_trans; [exact h|].
      unfold lattice_le; rewrite sl_meet_assoc, sl_meet_idem; reflexivity.
  - intros [h k]; unfold lattice_le in *. now rewrite <- sl_meet_assoc, h.
Qed.

Lemma lattice_join_le (x y z : carrier L) :
  lattice_le (x ⊔ y) z ↔ (lattice_le x z ∧ lattice_le y z).
Proof.
  split.
  - intro h; split.
    + eapply lattice_le_trans; [|exact h]; apply sl_absorb_meet.
    + eapply lattice_le_trans; [|exact h].
      unfold lattice_le; rewrite (sl_join_comm L x y); apply sl_absorb_meet.
  - intros [h k].
    destruct (lattice_le_join (x ⊔ y) z) as [_ le_of_join].
    destruct (lattice_le_join x z) as [join_x _].
    destruct (lattice_le_join y z) as [join_y _].
    apply le_of_join. now rewrite sl_join_assoc, (join_y k), (join_x h).
Qed.

(** The arrows of the binary product and coproduct in the order. *)
Lemma lattice_meet_l (x y : carrier L) : lattice_le (x ⊓ y) x.
Proof.
  destruct (lattice_le_meet (x ⊓ y) x y) as [bounds _].
  now destruct (bounds (lattice_le_refl _)).
Qed.

Lemma lattice_meet_r (x y : carrier L) : lattice_le (x ⊓ y) y.
Proof.
  destruct (lattice_le_meet (x ⊓ y) x y) as [bounds _].
  now destruct (bounds (lattice_le_refl _)).
Qed.

Lemma lattice_pair (x y z : carrier L) :
  lattice_le x y → lattice_le x z → lattice_le x (y ⊓ z).
Proof.
  intros h k; destruct (lattice_le_meet x y z) as [_ pair]; exact (pair (h,k)).
Qed.

Lemma lattice_join_l (x y : carrier L) : lattice_le x (x ⊔ y).
Proof. apply sl_absorb_meet. Qed.

Lemma lattice_join_r (x y : carrier L) : lattice_le y (x ⊔ y).
Proof. unfold lattice_le; rewrite sl_join_comm; apply sl_absorb_meet. Qed.

Lemma lattice_merge (x y z : carrier L) :
  lattice_le x z → lattice_le y z → lattice_le (x ⊔ y) z.
Proof.
  intros h k; destruct (lattice_join_le x y z) as [_ merge]; exact (merge (h,k)).
Qed.

Lemma lattice_le_of_equiv (x y : carrier L) : x ≈ y → lattice_le x y.
Proof. intro e; unfold lattice_le; rewrite e; apply sl_meet_idem. Qed.

End LatticeOrder.
