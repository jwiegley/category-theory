Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Bool.Bool.
Require Import Stdlib.Lists.List.
Require Import Stdlib.Logic.Eqdep_dec.
Require Import Stdlib.Relations.Relation_Operators.
Require Import Stdlib.Vectors.Fin.
Require Import Category.Lib.
Require Import Category.Instance.FinSet.Skeleton.

(** * Finite acyclic port graphs

    Fong and Spivak, Seven Sketches in Compositionality, §5.2.2,
    Definition 5.13 and Example 5.14 (printed pp. 151–152). We take the
    finite version: vertices and the slots at each vertex are finite
    ordinals. The order on the vertices is immaterial; slot numbers and
    boundary positions, in contrast, are fixed by isomorphisms. This file
    defines the diagrams, not their composition as arrows of a PROP. *)

(** ** Wiring

    [PortInverse] stores the inverse function and its two pointwise laws.
    Equivalently each fibre has a unique element. As in [StrictPROP],
    [Unique] carries its witness, so this direction uses no choice. *)
Record PortInverse {A B : Set} (f : A -> B) : Set := {
  port_back : B -> A;
  port_back_forth : forall x, port_back (f x) = x;
  port_forth_back : forall y, f (port_back y) = y
}.

Arguments port_back {_ _ _} _ _.
Arguments port_back_forth {_ _ _} _ _.
Arguments port_forth_back {_ _ _} _ _.

Definition port_bijective {A B : Set} (f : A -> B) :=
  forall y, @Unique A (eq_Setoid A) (fun x => f x = y).

Definition port_bijective_iff {A B : Set} (f : A -> B) :
  port_bijective f ↔ PortInverse f.
Proof.
  split.
  - intro H. refine {| port_back := fun y => unique_obj (H y) |}.
    + intro x. exact (uniqueness (H (f x)) x eq_refl).
    + intro y. exact (unique_property (H y)).
  - intros g y. refine {| unique_obj := port_back g y;
                          unique_property := port_forth_back g y |}.
    intros x <-. exact (port_back_forth g x).
Defined.

Definition VertexPorts {k} (d : Fin.t k -> nat) :=
  { v : Fin.t k & Fin.t (d v) }.

Definition PortSource (m : nat) {k} (vout : Fin.t k -> nat) :=
  (Fin.t m + VertexPorts vout)%type.

Definition PortTarget (n : nat) {k} (vin : Fin.t k -> nat) :=
  (VertexPorts vin + Fin.t n)%type.

Section Flow.
  Context {m n k : nat} {vin vout : Fin.t k -> nat}
          (w : PortSource m vout -> PortTarget n vin).

  (** Parallel wires have distinct slot pairs. For reachability we need
      only the existence of such a pair. [clos_trans] has no reflexivity
      constructor: it is exactly the nonempty paths, including loops. *)
  Definition internal_flow (u v : Fin.t k) : Prop :=
    ex (fun i : Fin.t (vout u) => ex (fun j : Fin.t (vin v) =>
      w (inr (u; i)) = inl (v; j))).

  Definition portgraph_acyclic : Prop :=
    forall v, ~ clos_trans _ internal_flow v v.

  Definition internal_flowb (u v : Fin.t k) : bool :=
    existsb (fun i => match w (inr (u; i)) with
                     | inl p => Fin.eqb (projT1 p) v
                     | inr _ => false
                     end) (fin_enum (vout u)).

  Lemma internal_flowb_spec u v : internal_flowb u v = true <-> internal_flow u v.
  Proof.
    unfold internal_flowb. rewrite existsb_exists. split.
    - intros [i [_ E]]. destruct (w (inr (u; i))) as [[x j]|] eqn:W;
        [|discriminate].
      cbn in E. apply Fin.eqb_eq in E. subst x. now exists i, j.
    - intros [i [j W]]. exists i. split; [apply fin_enum_full |].
      rewrite W. apply Fin.eqb_eq. reflexivity.
  Qed.

  (** Warshall's recurrence, with the list giving the allowed intermediate
      vertices. The key invariant is closure under joining at any listed
      vertex. Thus completeness needs no bound on the length of a path.
      This is the direct recurrence, not a memoized matrix algorithm. *)
  Fixpoint flow_via (pivots : list (Fin.t k)) (u v : Fin.t k) : bool :=
    match pivots with
    | nil => internal_flowb u v
    | x :: xs => flow_via xs u v || (flow_via xs u x && flow_via xs x v)
    end.

  Lemma flow_via_join xs u v z :
    In v xs -> flow_via xs u v = true -> flow_via xs v z = true ->
    flow_via xs u z = true.
  Proof.
    revert u z. induction xs as [|x xs IH]; intros u z H; [contradiction |].
    cbn [flow_via]. rewrite !orb_true_iff, !andb_true_iff.
    destruct H as [->|H].
    - intros [A|[A _]] [B|[_ B]]; right; split; assumption.
    - intros [A|[A B]] [C|[C D]].
      + left. exact (IH u z H A C).
      + right. split; [exact (IH u x H A C) | exact D].
      + right. split; [exact A | exact (IH x z H B C)].
      + right. now split.
  Qed.

  Lemma flow_via_spec u v :
    flow_via (fin_enum k) u v = true <-> clos_trans _ internal_flow u v.
  Proof.
    split.
    - generalize (fin_enum k). intro xs. revert u v.
      induction xs as [|x xs IH]; intros u v; cbn [flow_via].
      + intro E. apply t_step. now apply internal_flowb_spec.
      + rewrite orb_true_iff, andb_true_iff. intros [E|[A B]].
        * exact (IH u v E).
        * eapply t_trans; [exact (IH u x A) | exact (IH x v B)].
    - intro p. induction p as [u v E|u v z p IH q JH].
      + generalize (fin_enum k). intro xs. induction xs; cbn [flow_via].
        * now apply internal_flowb_spec.
        * now rewrite IHxs.
      + exact (flow_via_join _ _ _ _ (fin_enum_full v) IH JH).
  Qed.

  Definition portgraph_acyclicb : bool :=
    forallb (fun v => negb (flow_via (fin_enum k) v v)) (fin_enum k).

  Lemma portgraph_acyclicb_spec : portgraph_acyclicb = true <-> portgraph_acyclic.
  Proof.
    unfold portgraph_acyclicb. rewrite forallb_forall. split.
    - intros H v p. specialize (H v (fin_enum_full v)).
      apply flow_via_spec in p. now rewrite p in H.
    - intros H v _. apply negb_true_iff. apply not_true_is_false.
      intro E. apply (H v). now apply flow_via_spec.
  Qed.

  Definition portgraph_acyclic_dec : {portgraph_acyclic} + {~ portgraph_acyclic}.
  Proof.
    destruct portgraph_acyclicb eqn:E.
    - left. now apply portgraph_acyclicb_spec.
    - right. intro H. apply portgraph_acyclicb_spec in H. congruence.
  Defined.
End Flow.

Record PortGraph (m n : nat) : Set := {
  vertex_count : nat;
  vin : Fin.t vertex_count -> nat;
  vout : Fin.t vertex_count -> nat;
  port_wire : PortSource m vout -> PortTarget n vin;
  wire_inverse : PortInverse port_wire;
  wire_acyclic : portgraph_acyclic port_wire
}.

Arguments vertex_count {_ _} _.
Arguments vin {_ _} _ _.
Arguments vout {_ _} _ _.
Arguments port_wire {_ _} _ _.
Arguments wire_inverse {_ _} _.
Arguments wire_acyclic {_ _} _.

Definition Vertex {m n} (G : PortGraph m n) := Fin.t (vertex_count G).

(** ** Renaming vertices

    A degree equality transports the slot to the same position at the
    renamed vertex. The only uniqueness of equality proofs needed below
    is decidable UIP for [nat], used when cancelling two renamings. *)
Definition rename_port {k l} {d : Fin.t k -> nat} {e : Fin.t l -> nat}
    (f : Fin.t k -> Fin.t l) (D : forall x, d x = e (f x))
    (p : VertexPorts d) : VertexPorts e :=
  match p with
  | (x; i) => (f x; eq_rect _ Fin.t i _ (D x))
  end.

Lemma rename_port_comp {k l r} {d : Fin.t k -> nat} {e : Fin.t l -> nat}
    {h : Fin.t r -> nat} (f : Fin.t k -> Fin.t l) (g : Fin.t l -> Fin.t r)
    (D : forall x, d x = e (f x)) (E : forall y, e y = h (g y))
    (p : VertexPorts d) :
  rename_port g E (rename_port f D p) =
  rename_port (fun x => g (f x)) (fun x => eq_trans (D x) (E (f x))) p.
Proof.
  destruct p as [x i]. cbn [rename_port]. f_equal.
  generalize (D x) (E (f x)). generalize (e (f x)) (h (g (f x))).
  intros a b [] []. reflexivity.
Qed.

Lemma rename_port_cancel {k l} {d : Fin.t k -> nat} {e : Fin.t l -> nat}
    (f : Fin.t k -> Fin.t l) (g : Fin.t l -> Fin.t k)
    (D : forall x, d x = e (f x)) (E : forall y, e y = d (g y))
    (gf : forall x, g (f x) = x) (p : VertexPorts d) :
  rename_port g E (rename_port f D p) = p.
Proof.
  rewrite rename_port_comp. destruct p as [x i]. cbn [rename_port].
  generalize (eq_trans (D x) (E (f x))). rewrite gf. intro P.
  now rewrite (UIP_dec Nat.eq_dec P eq_refl).
Qed.

Section Isomorphisms.
  Context {m n : nat}.

  Definition rename_source {G H : PortGraph m n} (f : Vertex G -> Vertex H)
      (D : forall x, vout G x = vout H (f x))
      (p : PortSource m (vout G)) : PortSource m (vout H) :=
    match p with
    | inl i => inl i
    | inr q => inr (rename_port f D q)
    end.

  Definition rename_target {G H : PortGraph m n} (f : Vertex G -> Vertex H)
      (D : forall x, vin G x = vin H (f x))
      (p : PortTarget n (vin G)) : PortTarget n (vin H) :=
    match p with
    | inl q => inl (rename_port f D q)
    | inr j => inr j
    end.

  Record PortGraphIso (G H : PortGraph m n) : Set := {
    vertex_map : Vertex G -> Vertex H;
    vertex_inverse : PortInverse vertex_map;
    preserves_vin : forall x, vin G x = vin H (vertex_map x);
    preserves_vout : forall x, vout G x = vout H (vertex_map x);
    wire_commutes : forall p,
      port_wire H (rename_source vertex_map preserves_vout p) =
      rename_target vertex_map preserves_vin (port_wire G p)
  }.

  Arguments vertex_map {_ _} _ _.
  Arguments vertex_inverse {_ _} _.
  Arguments preserves_vin {_ _} _ _.
  Arguments preserves_vout {_ _} _ _.
  Arguments wire_commutes {_ _} _ _.

  Definition port_iso_id (G : PortGraph m n) : PortGraphIso G G.
  Proof.
    refine {| vertex_map := fun x => x;
              vertex_inverse := {| port_back := fun x => x;
                                   port_back_forth := fun _ => eq_refl;
                                   port_forth_back := fun _ => eq_refl |};
              preserves_vin := fun _ => eq_refl;
              preserves_vout := fun _ => eq_refl |}.
    intros [i|[x i]]; cbn [rename_source rename_port eq_rect];
      destruct (port_wire G _) as [[y j]|]; reflexivity.
  Defined.

  Definition port_iso_comp {G H K : PortGraph m n}
      (b : PortGraphIso H K) (a : PortGraphIso G H) : PortGraphIso G K.
  Proof.
    refine {| vertex_map := fun x => vertex_map b (vertex_map a x);
              vertex_inverse := {| port_back := fun z => port_back (vertex_inverse a)
                                                (port_back (vertex_inverse b) z) |};
              preserves_vin := fun x => eq_trans (preserves_vin a x)
                                                 (preserves_vin b (vertex_map a x));
              preserves_vout := fun x => eq_trans (preserves_vout a x)
                                                  (preserves_vout b (vertex_map a x)) |}.
    - intro x. now rewrite !port_back_forth.
    - intro z. now rewrite !port_forth_back.
    - intro p.
      pose proof (wire_commutes b (rename_source _ (preserves_vout a) p)) as E.
      rewrite (wire_commutes a) in E.
      destruct p as [i|q]; destruct (port_wire G _) as [r|j];
        cbn [rename_source rename_target] in E |- *;
        now rewrite ?rename_port_comp in E.
  Defined.

  Definition port_iso_inv {G H : PortGraph m n}
      (a : PortGraphIso G H) : PortGraphIso H G.
  Proof.
    set (f := vertex_map a). set (g := port_back (vertex_inverse a)).
    assert (D : forall y, vin H y = vin G (g y)).
    { intro y. rewrite (preserves_vin a). unfold g. now rewrite port_forth_back. }
    assert (E : forall y, vout H y = vout G (g y)).
    { intro y. rewrite (preserves_vout a). unfold g. now rewrite port_forth_back. }
    refine {| vertex_map := g;
              vertex_inverse := {| port_back := f;
                                   port_back_forth := port_forth_back (vertex_inverse a);
                                   port_forth_back := port_back_forth (vertex_inverse a) |};
              preserves_vin := D; preserves_vout := E |}.
    intro p. pose proof (wire_commutes a (rename_source g E p)) as W.
    assert (C : rename_source f (preserves_vout a) (rename_source g E p) = p).
    { destruct p; [reflexivity |]. cbn [rename_source]. f_equal.
      apply rename_port_cancel. exact (port_forth_back (vertex_inverse a)). }
    unfold f in C. rewrite C in W. rewrite W.
    destruct (port_wire G _) as [q|j]; [|reflexivity]. cbn [rename_target].
    f_equal. symmetry. apply rename_port_cancel. exact (port_back_forth (vertex_inverse a)).
  Defined.

  #[export] Instance PortGraph_Setoid : Setoid (PortGraph m n).
  Proof.
    refine {| equiv := PortGraphIso |}. constructor.
    - exact port_iso_id.
    - exact (@port_iso_inv).
    - intros G H K a b. exact (port_iso_comp b a).
  Defined.

  (** Isomorphisms themselves agree when their forward vertex maps agree
      pointwise. This also determines the inverse maps. *)
  #[export] Instance PortGraphIso_Setoid (G H : PortGraph m n) :
      Setoid (PortGraphIso G H).
  Proof.
    refine {| equiv := fun a b => forall x, vertex_map a x = vertex_map b x |}.
    constructor.
    - intros a x. reflexivity.
    - intros a b E x. symmetry. apply E.
    - intros a b c E F x. now rewrite E, F.
  Defined.

  #[export] Instance port_iso_comp_Proper (G H K : PortGraph m n) :
      Proper (equiv ==> equiv ==> equiv) (@port_iso_comp G H K).
  Proof.
    intros b b' B a a' A x. cbn [port_iso_comp vertex_map].
    rewrite (A x). apply B.
  Qed.

  #[export] Instance port_iso_inv_Proper (G H : PortGraph m n) :
      Proper (equiv ==> equiv) (@port_iso_inv G H).
  Proof.
    intros a b E y. cbn [port_iso_inv vertex_map].
    rewrite <- (port_back_forth (vertex_inverse b) (port_back (vertex_inverse a) y)).
    now rewrite <- (E _), port_forth_back.
  Qed.

  Lemma port_iso_id_left {G H} (a : PortGraphIso G H) :
    port_iso_comp (port_iso_id H) a ≈ a.
  Proof. intro x. reflexivity. Qed.

  Lemma port_iso_id_right {G H} (a : PortGraphIso G H) :
    port_iso_comp a (port_iso_id G) ≈ a.
  Proof. intro x. reflexivity. Qed.

  Lemma port_iso_assoc {G H K L} (c : PortGraphIso K L)
      (b : PortGraphIso H K) (a : PortGraphIso G H) :
    port_iso_comp c (port_iso_comp b a) ≈ port_iso_comp (port_iso_comp c b) a.
  Proof. intro x. reflexivity. Qed.

  Lemma port_iso_inv_left {G H} (a : PortGraphIso G H) :
    port_iso_comp (port_iso_inv a) a ≈ port_iso_id G.
  Proof. exact (port_back_forth (vertex_inverse a)). Qed.

  Lemma port_iso_inv_right {G H} (a : PortGraphIso G H) :
    port_iso_comp a (port_iso_inv a) ≈ port_iso_id H.
  Proof. exact (port_forth_back (vertex_inverse a)). Qed.
End Isomorphisms.

Arguments vertex_map {_ _ _ _} _ _.
Arguments vertex_inverse {_ _ _ _} _.
Arguments preserves_vin {_ _ _ _} _ _.
Arguments preserves_vout {_ _ _ _} _ _.
Arguments wire_commutes {_ _ _ _} _ _.

(** ** Example 5.14, diagram (5.15)

    Tables are in the book's order, starting at slot 1 ([Fin.F1]).
    In particular a's second and third outputs go to b's *second*
    and *first* inputs respectively. The other input of b is external. *)
Module Example514.
  Local Open Scope nat_scope.
  Local Abbreviation one := Fin.F1.
  Local Abbreviation two := (Fin.FS one).
  Local Abbreviation three := (Fin.FS two).

  Definition a : Fin.t 3 := one.
  Definition b : Fin.t 3 := two.
  Definition c : Fin.t 3 := three.

  Definition by_vertex (P : Fin.t 3 -> Type) (A : P a) (B : P b) (C : P c)
      (x : Fin.t 3) : P x :=
    Fin.caseS' x P A (fun y =>
      Fin.caseS' y (fun i => P (Fin.FS i)) B (fun z =>
        Fin.caseS' z (fun i => P (Fin.FS (Fin.FS i))) C (Fin.case0 _))).

  Definition two_slots {T : Type} (x y : T) (i : Fin.t 2) : T :=
    Fin.caseS' i (fun _ => T) x (fun _ => y).
  Definition three_slots {T : Type} : T -> T -> T -> Fin.t 3 -> T :=
    by_vertex (fun _ => T).

  Definition inputs : Fin.t 3 -> nat := three_slots 1 3 2.
  Definition outputs : Fin.t 3 -> nat := three_slots 3 3 1.

  Definition input (v : Fin.t 3) (i : Fin.t (inputs v)) : PortTarget 3 inputs :=
    inl (v; i).
  Definition output (v : Fin.t 3) (i : Fin.t (outputs v)) : PortSource 2 outputs :=
    inr (v; i).

  Definition wiring (p : PortSource 2 outputs) : PortTarget 3 inputs :=
    match p with
    | inl i => two_slots (input a one) (input b three) i
    | inr (v; i) =>
      by_vertex (fun x => Fin.t (outputs x) -> PortTarget 3 inputs)
        (three_slots (input c one) (input b two) (input b one))
        (three_slots (input c two) (inr two) (inr three))
        (fun _ => inr one) v i
    end.

  Definition backwards (p : PortTarget 3 inputs) : PortSource 2 outputs :=
    match p with
    | inl (v; i) =>
      by_vertex (fun x => Fin.t (inputs x) -> PortSource 2 outputs)
        (fun _ => inl one)
        (three_slots (output a three) (output a two) (inl two))
        (two_slots (output a one) (output b one)) v i
    | inr j => three_slots (output c one) (output b two) (output b three) j
    end.

  (** Exhaust both tables by finite cases, reducing each entry by conversion. *)
  Local Ltac check_slots :=
    repeat first [reflexivity | exact (Fin.case0 _) |
      match goal with
      | |- forall i : Fin.t _, @?P i =>
          let i := fresh "i" in intro i; apply (Fin.caseS' i P); clear i
      end].

  Example backwards_wiring : forall p, backwards (wiring p) = p.
  Proof. intros [i|[v i]]; [revert i | revert v i]; check_slots. Qed.

  Example wiring_backwards : forall p, wiring (backwards p) = p.
  Proof. intros [[v i]|j]; [revert v i | revert j]; check_slots. Qed.

  Definition inverse : PortInverse wiring :=
    {| port_back := backwards; port_back_forth := backwards_wiring;
       port_forth_back := wiring_backwards |}.

  Example wiring_bijective : port_bijective wiring :=
    snd (port_bijective_iff wiring) inverse.

  Example acyclic_computes : portgraph_acyclicb wiring = true := eq_refl.
End Example514.

Definition example_5_14 : PortGraph 2 3 :=
  {| vertex_count := 3;
     vin := Example514.inputs;
     vout := Example514.outputs;
     port_wire := Example514.wiring;
     wire_inverse := Example514.inverse;
     wire_acyclic := proj1 (portgraph_acyclicb_spec _) Example514.acyclic_computes |}.
