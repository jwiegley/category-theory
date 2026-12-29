Require Import Stdlib.Lists.List.
Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Construction.Free.Quiver.Presented.
Require Import Category.Instance.StrictCat.
Require Import Category.Instance.Square.
Require Import Category.Instance.Square.Free.

(** * Seven Sketches §3.2.2 and §3.3.2 (#804)

    Exercise the decisions by reduction on actual composites.  Testing
    only that a decision has the right type would miss an opaque index. *)
Example free_square_same_path :
  match free_square_equiv_dec (wsq_h ∘ wsq_f) square_diag_fh with
  | inl _ => true | inr _ => false
  end = true := eq_refl.

Example free_square_different_paths :
  match free_square_equiv_dec (wsq_h ∘ wsq_f) (wsq_k ∘ wsq_g) with
  | inl _ => true | inr _ => false
  end = false := eq_refl.

Example comm_square_same_class :
  match comm_square_equiv_dec (square_h ∘ square_f) (square_k ∘ square_g) with
  | inl _ => true | inr _ => false
  end = true := eq_refl.

(** The hom types coincide, but the two setoids do not. *)
Example free_square_parallel_probe :
  @equiv _ (@homset FreeSquare Sq_A Sq_D) square_diag_fh square_diag_gk → False :=
  free_square_parallel_distinct.
Example comm_square_parallel_probe :
  @equiv _ (@homset Square Sq_A Sq_D) square_diag_fh square_diag_gk :=
  square_relation_holds.
Example free_square_targets_differ : Sq_B = Sq_C → False :=
  fun e => free_square_nonparallel (f_equal (fun y => (Sq_A, y)) e).

Example free_square_codes :
  ((free_square_nf (@id FreeSquare Sq_A) = Fin.F1) *
   (free_square_nf wsq_f = Fin.F1) *
   (free_square_nf square_diag_fh = Fin.F1) *
   (free_square_nf square_diag_gk = Fin.FS Fin.F1))%type :=
  (eq_refl, eq_refl, eq_refl, eq_refl).
Example comm_square_codes :
  ((comm_square_nf (@id Square Sq_A) = Fin.F1) *
   (comm_square_nf square_f = Fin.F1) *
   (comm_square_nf square_diag_fh = Fin.F1) *
   (comm_square_nf square_diag_gk = Fin.F1))%type :=
  (eq_refl, eq_refl, eq_refl, eq_refl).
Example free_square_empty_code (p : Sq_B ~{FreeSquare}~> Sq_C) : Fin.t 0 :=
  free_square_nf p.
Example comm_square_empty_code (p : Sq_B ~{Square}~> Sq_C) : Fin.t 0 :=
  comm_square_nf p.

Example free_square_path_round (x y : SquareNode) (p : x ~{FreeSquare}~> y) :
  free_square_entry x y (free_square_nf p) ≈ p :=
  fst (fst free_square_ten_morphisms x y) p.
Example comm_square_path_round (x y : SquareNode) (p : x ~{Square}~> y) :
  comm_square_entry x y (comm_square_nf p) ≈ p :=
  fst (fst comm_square_nine_morphisms x y) p.

Example free_square_codes_exact (x y : SquareNode) (p q : x ~{FreeSquare}~> y) :
  ((p ≈ q → free_square_nf p = free_square_nf q) *
   (free_square_nf p = free_square_nf q → p ≈ q))%type :=
  enumerates_hom_iff _ _ (fst free_square_ten_morphisms x y) p q.
Example comm_square_codes_exact (x y : SquareNode) (p q : x ~{Square}~> y) :
  ((p ≈ q → comm_square_nf p = comm_square_nf q) *
   (comm_square_nf p = comm_square_nf q → p ≈ q))%type :=
  enumerates_hom_iff _ _ (fst comm_square_nine_morphisms x y) p q.

Example free_square_index_round (x y : SquareNode)
  (i : Fin.t (wsq_free_homcount x y)) :
  free_square_nf (free_square_entry x y i) = i :=
  enumerates_hom_index _ _ (fst free_square_ten_morphisms x y) i.

Example comm_square_index_round (x y : SquareNode)
  (i : Fin.t (wsq_homcount x y)) :
  comm_square_nf (comm_square_entry x y i) = i :=
  enumerates_hom_index _ _ (fst comm_square_nine_morphisms x y) i.

Example free_square_count : free_square_arrow_total = 10%nat :=
  snd (snd free_square_ten_morphisms).
Example comm_square_count : square_arrow_total = 9%nat :=
  snd (snd comm_square_nine_morphisms).

(** The two directions both quantify over *all* functors fixing the
    vertices.  The forward conclusion is strict, not up to isomorphism. *)
Example free_square_strict_unique (F : FreeSquare ⟶ Square)
  (H : ∀ x : SquareNode, fobj[F] x = x) :
  @equiv _ (@homset StrictCat FreeSquare Square) F free_to_comm_square :=
  free_to_comm_square_unique F H.

Example reverse_requires_only_objects (F : Square ⟶ FreeSquare) :
  (∀ x : SquareNode, fobj[F] x = x) → False :=
  no_object_preserving_comm_to_free F.

Example free_square_last_image :
  fmap[free_to_comm_square] (wsq_k ∘ wsq_g) ≈ square_diagonal :=
  snd free_to_comm_square_table.

(** Count generators and relations from the finite presentation, not
    from its quotient, which cannot see redundant generators. *)
Example diagonal_five_generators :
  fold_right (fun q n => fq_edges _ (fp_finite DiagonalPresentation)
                            (fst q) (snd q) + n)%nat 0%nat wsq_all_pairs = 5%nat :=
  eq_refl.

Example diagonal_two_relations :
  fold_right (fun q n => fe_count _ (fp_eqns DiagonalPresentation)
                            (fst q) (snd q) + n)%nat 0%nat wsq_all_pairs = 2%nat :=
  eq_refl.

Example diagonal_strict_iso : SquareWithDiagonal ≅[StrictCat] Square :=
  square_with_diagonal_presents_comm_square.

Example diagonal_both_round_trips :
  (@equiv _ (@homset StrictCat Square Square)
     (erase_diagonal ◯ include_square) (Id[Square]) *
   @equiv _ (@homset StrictCat SquareWithDiagonal SquareWithDiagonal)
     (include_square ◯ erase_diagonal) (Id[SquareWithDiagonal]))%type :=
  (iso_to_from diagonal_strict_iso, iso_from_to diagonal_strict_iso).

Example diagonal_fixed_nodes (x : SquareNode) :
  ((fobj[erase_diagonal] x = x) * (fobj[include_square] x = x))%type :=
  (eq_refl, eq_refl).

Example diagonal_fixed_sides {x y : SquareNode} (e : SquareEdge x y) :
  ((fmap[erase_diagonal] (diagonal_side e) ≈ @pgen SquareQuiver (fe_rel SquareEqns) x y e) *
   (fmap[include_square] (@pgen SquareQuiver (fe_rel SquareEqns) x y e)
      ≈ diagonal_side e))%type.
Proof. split; reflexivity. Qed.

Example diagonal_j_erased : fmap[erase_diagonal] diagonal_j ≈ square_diagonal.
Proof. reflexivity. Qed.

Example diagonal_representative :
  diagonal_entry Sq_A Sq_D (diagonal_nf diagonal_j) ≈ diagonal_j :=
  fst (fst square_with_diagonal_nine_morphisms Sq_A Sq_D) diagonal_j.
