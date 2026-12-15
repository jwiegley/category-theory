Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Construction.Product.
Require Import Category.Construction.Opposite.
Require Import Category.Functor.Bifunctor.
Require Import Category.Functor.Bifunctor.Partial.
Require Import Category.Instance.Fun.Discrete.

(** * Alternating paths (Mac Lane §IX.4, Exercise 4)

    [Odd n] has [2n+1] slots. On the way in, leave the first slot
    free and pair the remaining ones; on the way out, pair from the
    left and leave the last slot free. *)
Section Slots.
Context (C : Category).

Fixpoint Odd (n : nat) : Category :=
  match n with
  | O => C
  | S m => C ∏ (C^op ∏ Odd m)
  end.

Fixpoint odd_copies (n : nat) (x : C) : Pow C n :=
  match n return Pow C n with
  | O => ttt
  | S m => (x, odd_copies m x)
  end.

Fixpoint odd_incoming (n : nat) : C → Pow C n → Odd n :=
  match n return C → Pow C n → Odd n with
  | O => fun x _ => x
  | S m => fun x ds => (x, (fst ds, odd_incoming m (fst ds) (snd ds)))
  end.

Fixpoint odd_outgoing (n : nat) : Pow C n → C → Odd n :=
  match n return Pow C n → C → Odd n with
  | O => fun _ x => x
  | S m => fun ds x => (fst ds, (fst ds, odd_outgoing m (snd ds) x))
  end.

Definition odd_enter (n : nat) {x y : C} (f : x ~> y) (ds : Pow C n) :
  odd_incoming n x ds ~{Odd n}~> odd_incoming n y ds.
Proof. destruct n; [exact f|exact (f,id)]. Defined.

Fixpoint odd_leave (n : nat) {x y : C} (f : x ~> y) :
  ∀ ds, odd_outgoing n ds x ~{Odd n}~> odd_outgoing n ds y :=
  match n return ∀ ds, odd_outgoing n ds x ~{Odd n}~> odd_outgoing n ds y with
  | O => fun _ => f
  | S m => fun ds => (id,(id,odd_leave m f (snd ds)))
  end.

(** Both lists of arguments on the diagonal are all [x]. The identity
    tuple avoids a transport between the two recursive presentations. *)
Fixpoint join_slots (n : nat) (x : C) :
  odd_incoming n x (odd_copies n x) ~{Odd n}~> odd_outgoing n (odd_copies n x) x :=
  match n return odd_incoming n x (odd_copies n x) ~{Odd n}~> odd_outgoing n (odd_copies n x) x with
  | O => id
  | S m => (id,(id,join_slots m x))
  end.
End Slots.

Section Paths.
Context {C B : Category}.
Local Abbreviation P := (Pow C).
Local Abbreviation J := (Odd C).
Local Abbreviation L := (odd_incoming C).
Local Abbreviation R := (odd_outgoing C).
Local Abbreviation D := (odd_copies C).

Definition odd_fix_pair {n : nat} (F : J (S n) ⟶ B) (a b : C) : J n ⟶ B :=
  Partial_r (Partial_r F a) b.

(** A separate wedge or cowedge square at every adjacent pair on its
    respective side. After the first pair the same conditions apply to
    the shorter path, with the first two slots fixed. *)
Fixpoint odd_wedges (n : nat) : ∀ (F : J n ⟶ B) (s : B) (x : C),
  (∀ ds, s ~> F (L n x ds)) → Type :=
  match n return ∀ (F : J n ⟶ B) (s : B) (x : C),
    (∀ ds, s ~> F (L n x ds)) → Type with
  | O => fun _ _ _ _ => True
  | S m => fun F s x u =>
    ((∀ a b (f : a ~{C}~> b) (ds : P m),
       @fmap _ _ F (L (S m) x (a,ds)) (x,(a,L m b ds))
         (id,(id,odd_enter C m f ds)) ∘ u (a,ds) ≈
       @fmap _ _ F (L (S m) x (b,ds)) (x,(a,L m b ds))
         (id,(op f,id)) ∘ u (b,ds)) *
     (∀ a, odd_wedges m (odd_fix_pair F x a) s a (fun ds => u (a,ds))))%type
  end.

Fixpoint odd_cowedges (n : nat) : ∀ (F : J n ⟶ B) (t : B) (y : C),
  (∀ ds, F (R n ds y) ~> t) → Type :=
  match n return ∀ (F : J n ⟶ B) (t : B) (y : C),
    (∀ ds, F (R n ds y) ~> t) → Type with
  | O => fun _ _ _ _ => True
  | S m => fun F t y v =>
    ((∀ a b (f : a ~{C}~> b) (ds : P m),
       v (a,ds) ∘ @fmap _ _ F (a,(b,R m ds y)) (R (S m) (a,ds) y)
         (id,(op f,id)) ≈
       v (b,ds) ∘ @fmap _ _ F (a,(b,R m ds y)) (R (S m) (b,ds) y)
         (f,id)) *
     (∀ a, odd_cowedges m (odd_fix_pair F a a) t y (fun ds => v (a,ds))))%type
  end.

(** Move [f] from the first position to the last. Each induction step
    crosses one cowedge and one wedge, then fixes the first two slots. *)
Lemma odd_slide (n : nat) (s t : B) {x y : C} (f : x ~> y)
  (F : J n ⟶ B) (u : ∀ ds, s ~> F (L n x ds)) (v : ∀ ds, F (R n ds y) ~> t)
  (hu : odd_wedges n F s x u) (hv : odd_cowedges n F t y v) :
  v (D n y) ∘ fmap[F] (join_slots C n y) ∘ fmap[F] (odd_enter C n f (D n y)) ∘ u (D n y) ≈
  v (D n x) ∘ fmap[F] (odd_leave C n f (D n x)) ∘ fmap[F] (join_slots C n x) ∘ u (D n x).
Proof.
  revert F u v hu hv; induction n as [|n ih]; intros F u v hu hv.
  - simpl; rewrite !fmap_id, id_right, id_right; reflexivity.
  - destruct hu as [wu us]; destruct hv as [wv vs].
    specialize (ih (odd_fix_pair F x x) (fun ds => u (x,ds)) (fun ds => v (x,ds))
      (us x) (vs x)).
    etransitivity; [|exact ih].
    specialize (wu x y f (D n y)); specialize (wv x y f (D n y)).
    set (j := join_slots C n y).
    assert (swap_first :
      fmap[F] (join_slots C (S n) y) ∘ fmap[F] (odd_enter C (S n) f (D (S n) y)) ≈
      @fmap _ _ F (x,(y,R n (D n y) y)) (R (S n) (D (S n) y) y) (f,id) ∘
      fmap[odd_fix_pair F x y] j).
    { rewrite <- !fmap_comp; unfold odd_fix_pair; simpl; unfold bimap.
      rewrite <- fmap_comp; apply fmap_respects; split; [simpl; cat|split; simpl; cat]. }
    assert (swap_second :
      @fmap _ _ F (x,(y,R n (D n y) y)) (R (S n) (x,D n y) y) (id,(op f,id)) ∘
      fmap[odd_fix_pair F x y] j ≈
      fmap[odd_fix_pair F x x] j ∘
      @fmap _ _ F (L (S n) x (y,D n y)) (x,(x,L n y (D n y))) (id,(op f,id))).
    { unfold odd_fix_pair; simpl; unfold bimap; rewrite <- !fmap_comp.
      apply fmap_respects; split; [simpl; cat|split; simpl; cat]. }

    rewrite <- !comp_assoc.
    rewrite (comp_assoc (fmap[F] (join_slots C (S n) y)) _ _), swap_first.
    rewrite !comp_assoc, <- wv, <- !comp_assoc.
    rewrite (comp_assoc _ (fmap[odd_fix_pair F x y] j) _), swap_second.
    rewrite <- !comp_assoc, <- wu; reflexivity.
Qed.
End Paths.

(** Families natural at the free end and separately extranatural at
    every mixed pair. The powers index the pairs, not the free slot. *)
Section Ends.
Context {C B : Category} {n : nat} (F : Odd C n ⟶ B).

Record PathIn (R : C ⟶ B) := {
  path_in : ∀ x ds, R x ~> F (odd_incoming C n x ds);
  path_in_natural : ∀ x y (f : x ~> y) ds,
    fmap[F] (odd_enter C n f ds) ∘ path_in x ds ≈ path_in y ds ∘ fmap[R] f;
  path_in_wedges : ∀ x, odd_wedges n F (R x) x (path_in x)
}.

Record PathOut (T : C ⟶ B) := {
  path_out : ∀ y ds, F (odd_outgoing C n ds y) ~> T y;
  path_out_natural : ∀ x y (f : x ~> y) ds,
    fmap[T] f ∘ path_out x ds ≈ path_out y ds ∘ fmap[F] (odd_leave C n f ds);
  path_out_cowedges : ∀ y, odd_cowedges n F (T y) y (path_out y)
}.
End Ends.
Arguments path_in {_ _ _ _ _} _ _ _.
Arguments path_out {_ _ _ _ _} _ _ _.

Section OddComposition.
Context {C B : Category} {n : nat} {F : Odd C n ⟶ B} {R T : C ⟶ B}.
Context (ρ : PathIn F R) (σ : PathOut F T).

Definition odd_composite : R ⟹ T.
Proof using Type ρ σ.
  refine (@Build_Transform' _ _ R T (fun x =>
    path_out σ x (odd_copies C n x) ∘ fmap[F] (join_slots C n x) ∘
    path_in ρ x (odd_copies C n x)) _).
  intros x y f; rewrite !comp_assoc, (path_out_natural _ _ σ).
  symmetry; etransitivity; [|exact (odd_slide n _ _ f F (path_in ρ x) (path_out σ y)
    (path_in_wedges _ _ ρ x) (path_out_cowedges _ _ σ y))].
  rewrite <- !comp_assoc, (path_in_natural _ _ ρ); reflexivity.
Defined.
End OddComposition.
