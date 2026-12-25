Require Import Stdlib.Vectors.Fin.
Require Import Category.Lib.
Require Import Category.Construction.PROP.PortGraph.

(** #834. The decision procedure must compute before any graph or proof
    of acyclicity has been supplied. Exercise both branches. *)
Definition accepts {m n k} {d e : Fin.t k -> nat}
    (w : PortSource m d -> PortTarget n e) : bool :=
  if portgraph_acyclic_dec w then true else false.

Definition no_ports {k} (_ : Fin.t k) := 0%nat.
Definition one_port {k} (_ : Fin.t k) := 1%nat.
Definition pass_through {k} (p : PortSource 1 (@no_ports k)) :
    PortTarget 1 (@no_ports k) :=
  match p with
  | inl i => inr i
  | inr (_; j) => Fin.case0 _ j
  end.

Example empty_accepts : accepts (@pass_through 0) = true := eq_refl.
Example isolated_accepts : accepts (@pass_through 2) = true := eq_refl.

Definition feedback {k} (f : Fin.t k -> Fin.t k)
    (p : PortSource 0 (@one_port k)) : PortTarget 0 (@one_port k) :=
  match p with
  | inl i => Fin.case0 _ i
  | inr (v; j) => inl (f v; j)
  end.

Example self_loop_rejected :
  accepts (feedback (fun i : Fin.t 1 => i)) = false := eq_refl.

Import Example514.
Definition triangle := feedback (three_slots b c a).
Example triangle_rejected : accepts triangle = false := eq_refl.
Example triangle_has_no_loop :
  (internal_flowb triangle a a, internal_flowb triangle b b,
   internal_flowb triangle c c) = (false, false, false) := eq_refl.

(** The nine columns of the book's bijection, independent of the inverse. *)
Local Abbreviation p1 := Fin.F1.
Local Abbreviation p2 := (Fin.FS p1).
Local Abbreviation p3 := (Fin.FS p2).
Example book_degrees :
  (vin example_5_14 a, vin example_5_14 b, vin example_5_14 c,
   vout example_5_14 a, vout example_5_14 b, vout example_5_14 c) =
  (1, 3, 2, 3, 3, 1)%nat := eq_refl.
Example book_columns :
  let w := port_wire example_5_14 in
  (w (inl p1), w (inl p2),
   w (output a p1), w (output a p2), w (output a p3),
   w (output b p1), w (output b p2), w (output b p3), w (output c p1)) =
  (input a p1, input b p3,
   input c p1, input b p2, input b p1,
   input c p2, inr p2, inr p3, inr p1) := eq_refl.
Example book_accepted : accepts (port_wire example_5_14) = true := eq_refl.
Example book_fibre_computes :
  unique_obj (wiring_bijective (input b p1)) = output a p3 := eq_refl.
Example book_recovers_inverse :
  port_back (fst (port_bijective_iff wiring) wiring_bijective) (input b p2) =
  output a p2 := eq_refl.

(** Two unary vertices on parallel strands. Swap their names while fixing
    all boundary positions. A change at just one end is not a renaming. *)
Definition swap : Fin.t 2 -> Fin.t 2 := Example514.two_slots p2 p1.
Lemma swap_twice i : swap (swap i) = i.
Proof.
  apply (Fin.caseS' i (fun j => swap (swap j) = j)); [reflexivity |].
  intro j. apply (Fin.caseS' j (fun k => swap (swap (Fin.FS k)) = Fin.FS k));
    [reflexivity | exact (Fin.case0 _)].
Qed.

Section Parallel.
  Context (f g : Fin.t 2 -> Fin.t 2) (F : forall i, f (f i) = i)
          (G : forall i, g (g i) = i).
  Definition parallel_wires (p : PortSource 2 (@one_port 2)) :
      PortTarget 2 (@one_port 2) :=
    match p with
    | inl i => inl (f i; p1)
    | inr (v; _) => inr (g v)
    end.
  Definition parallel_back (p : PortTarget 2 (@one_port 2)) :
      PortSource 2 (@one_port 2) :=
    match p with
    | inl (v; _) => inl (f v)
    | inr j => inr (g j; p1)
    end.
  Definition parallel : PortGraph 2 2.
  Proof using F G.
    refine {| vertex_count := 2; vin := one_port; vout := one_port;
              port_wire := parallel_wires; wire_inverse := {| port_back := parallel_back |};
              wire_acyclic := proj1 (portgraph_acyclicb_spec parallel_wires) eq_refl |}.
    - intros [i|[v j]]; cbn; [now rewrite F | rewrite G].
      apply (Fin.caseS' j (fun x => inr (v; p1) = (inr (v; x) : PortSource 2 (@one_port 2))));
        [reflexivity | exact (Fin.case0 _)].
    - intros [[v j]|i]; cbn; [rewrite F | now rewrite G].
      apply (Fin.caseS' j (fun x => inl (v; p1) = (inl (v; x) : PortTarget 2 (@one_port 2))));
        [reflexivity | exact (Fin.case0 _)].
  Defined.
End Parallel.

Definition straight := parallel id id (fun _ => eq_refl) (fun _ => eq_refl).
Definition renamed := parallel swap swap swap_twice swap_twice.
Definition crossed := parallel swap id swap_twice (fun _ => eq_refl).

Definition exchange : PortGraphIso straight renamed.
Proof.
  refine (@Build_PortGraphIso 2 2 straight renamed swap
    {| port_back := swap; port_back_forth := swap_twice; port_forth_back := swap_twice |}
    (fun _ => eq_refl) (fun _ => eq_refl) _).
  intros [i|[v j]]; [reflexivity |].
  change (inr (swap (swap v)) = (inr v : PortTarget 2 (@one_port 2))).
  now rewrite swap_twice.
Defined.

Example exchange_equiv : straight ≈ renamed := exchange.
Example exchange_roundtrip : port_iso_comp (port_iso_inv exchange) exchange ≈ port_iso_id straight :=
  port_iso_inv_left exchange.
Example exchange_back_computes : vertex_map (port_iso_inv exchange) p1 = p2 := eq_refl.

Example crossing_not_renaming : straight ≈ crossed -> False.
Proof.
  intro a. pose proof (wire_commutes a (inl p1)) as L.
  pose proof (wire_commutes a (inr (p1; p1))) as R.
  change (inr (vertex_map a p1) = (inr p1 : PortTarget 2 (@one_port 2))) in R.
  injection R as R.
  pose (head := fun p : PortTarget 2 (@one_port 2) =>
    match p with inl (x; _) => x | inr y => y end).
  apply (f_equal head) in L. change (p2 = vertex_map a p1) in L.
  rewrite R in L. discriminate.
Qed.
