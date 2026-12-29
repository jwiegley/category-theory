Require Import Stdlib.Lists.List.
Require Stdlib.Logic.Eqdep.
Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Multicategory.
Require Import Category.Theory.Multicategory.Functor.
Require Import Category.Theory.Multicategory.Representable.
Require Import Category.Theory.Multicategory.Algebra.Coloured.
Require Import Category.Structure.Monoidal.
Require Import Category.Structure.Monoidal.Braided.
Require Import Category.Structure.Monoidal.Symmetric.
Require Import Category.Structure.Monoidal.Internal.Product.
Require Import Category.Construction.Cospan.Hypergraph.
Require Import Category.Instance.FinSet.
Require Import Category.Instance.FinSet.Cospan.Operad.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Cartesian.
Require Import Category.Instance.Sets.Operad.
Require Import Category.Instance.Circuit.Marked.

Import ListNotations.
Local Open Scope nat_scope.

(** * Electric circuits as an algebra of the cospan operad

    Fong and Spivak, Seven Sketches in Compositionality, Example 6.100
    (printed pp. 217–218). Combine all fillers in parallel, then glue
    their terminals to the wires of the operation by pushout. Retain
    the output markings and all internal vertices of the result. *)
Local Abbreviation sum_ports := (fold_right Nat.add 0).
Local Abbreviation boxes := (List.map MarkedCirc).
Local Abbreviation fillers := (fun Γ => SetsTuple (boxes Γ)).
Local Abbreviation cart := (@CC_Monoidal Sets Sets_Cartesian Sets_Terminal).
Local Abbreviation sym := (@CC_SymmetricMonoidal Sets Sets_Cartesian Sets_Terminal).
Local Abbreviation realize := (fun X : Sets => X).
Local Abbreviation wires := (fun n : nat => n).
Local Abbreviation M := FinSetCospan_Symmetric.

Fixpoint gather (Γ : list nat) : fillers Γ → MarkedCirc (sum_ports Γ) :=
  match Γ with
  | [] => fun _ => empty_marked
  | _ :: Δ => fun xs => parallel_circuits (fst xs) (gather Δ (snd xs))
  end.

Lemma gather_respects (Γ : list nat) : Proper (equiv ==> equiv) (gather Γ).
Proof.
  induction Γ as [|n Γ IH]; intros x y H; [reflexivity|].
  apply parallel_respects; [exact (fst H)|apply IH; exact (snd H)].
Qed.

Definition assemble {Γ b} (f : @mhom CospanOperad Γ b) :
    fillers Γ ~{Sets}~> MarkedCirc b.
Proof.
  unshelve refine {| morphism := fun xs => wire_circuit f (gather Γ xs) |}.
  intros xs ys H; apply wire_respects; [reflexivity|exact (gather_respects Γ xs ys H)].
Defined.

Lemma assemble_respects {Γ b} : Proper (equiv ==> equiv) (@assemble Γ b).
Proof. intros f g H xs; apply wire_respects; [exact H|reflexivity]. Qed.

Lemma assemble_identity (a : nat) (x : MarkedCirc a) (u : SetsTuple []) :
    assemble (@mid CospanOperad a) (x,u) ≈ x.
Proof. apply wire_unit_right. Qed.

(** The two independent folds are compared on elements. A cast merely
    distributes [map] through concatenation. The only UIP premise is
    that of the operad of sets; in particular it never identifies graphs. *)
Section Substitution.
Local Abbreviation cast := (@tcast Sets cart Sets realize _ _).
Local Abbreviation separate := (@tfold_app_to Sets cart Sets realize).
Local Abbreviation divide := (@tfold_app_to FinSetCospan M nat wires).

Lemma gather_app (Γ Δ : list nat)
    (xs : fillers (Γ ++ Δ)) :
    let p := separate (boxes Γ) (boxes Δ) (cast (map_app_t MarkedCirc Γ Δ) xs) in
    wire_circuit (divide Γ Δ) (gather (Γ ++ Δ) xs) ≈
    parallel_circuits (gather Γ (fst p)) (gather Δ (snd p)).
Proof.
  induction Γ as [|a Γ IH].
  - exact (wire_inverse (@unit_left FinSetCospan M (sum_ports Δ)) _ _
             (wire_unit_left (gather Δ xs))).
  - destruct xs as [x xs].
    pose (p := separate (boxes Γ) (boxes Δ) (cast (map_app_t MarkedCirc Γ Δ) xs)).
    pose (y := gather Γ (fst p)); pose (z := gather Δ (snd p)).
    cbn [tfold_app_to List.app gather].
    etransitivity; [apply wire_comp|].
    transitivity (wire_circuit (from (@tensor_assoc FinSetCospan M a (sum_ports Γ) (sum_ports Δ)))
                    (parallel_circuits x (parallel_circuits y z))).
    + apply wire_respects; [reflexivity|].
      etransitivity; [apply wire_tensor|].
      apply parallel_respects; [apply wire_id|exact (IH xs)].
    + transitivity (parallel_circuits (parallel_circuits x y) z).
      * apply wire_inverse, wire_assoc.
      * pose proof (@tcast_cons Sets cart Sets realize (MarkedCirc a) _ _
                     (map_app_t MarkedCirc Γ Δ) (x,xs)) as H.
        pose proof (proper_morphism (separate (boxes (a::Γ)) (boxes Δ)) _ _ H) as E.
        symmetry; apply parallel_respects.
        -- exact (gather_respects (a::Γ) _ _ (fst E)).
        -- exact (gather_respects Δ _ _ (snd E)).
Qed.

(** The boundary equations here are the canonical ones in [tuple_graft].
    Peeling them by path induction keeps the action itself free of UIP. *)
Local Lemma splice_nil (Δ Λ : list nat) :
    eq_sym (mf_eq_splice MarkedCirc [] Δ Λ) = map_app_t MarkedCirc Δ Λ.
Proof.
  change (eq_sym (eq_sym (eq_trans eq_refl
    (f_equal (app []) (map_app_t MarkedCirc Δ Λ)))) = map_app_t MarkedCirc Δ Λ).
  generalize (map_app_t MarkedCirc Δ Λ); generalize (boxes Δ ++ boxes Λ).
  intros l p; subst l; reflexivity.
Qed.

Local Lemma splice_cons a (Γ Δ Λ : list nat) :
    eq_sym (mf_eq_splice MarkedCirc (a :: Γ) Δ Λ) =
    f_equal (cons (MarkedCirc a)) (eq_sym (mf_eq_splice MarkedCirc Γ Δ Λ)).
Proof.
  unfold mf_eq_splice; cbn [map_app_t map List.app].
  generalize (map_app_t MarkedCirc Γ (Δ ++ Λ)), (map_app_t MarkedCirc Δ Λ).
  generalize (boxes (Γ ++ Δ ++ Λ)), (boxes Δ ++ boxes Λ).
  intros l r p q; subst l r; reflexivity.
Qed.

Local Lemma slot_cons a (Γ Λ : list nat) b :
    eq_sym (mf_eq_slot MarkedCirc (a :: Γ) Λ b) =
    f_equal (cons (MarkedCirc a)) (eq_sym (mf_eq_slot MarkedCirc Γ Λ b)).
Proof.
  unfold mf_eq_slot; cbn [map_app_t map List.app].
  generalize (map_app_t MarkedCirc Γ (b :: Λ)). generalize (boxes (Γ ++ b :: Λ)).
  intros l p; subst l; reflexivity.
Qed.

Lemma gather_splice (Γ Λ Δ : list nat) b (g : @mhom CospanOperad Δ b)
    (xs : fillers (Γ ++ Δ ++ Λ)) :
    wire_circuit (@msplice FinSetCospan M nat wires Γ Λ Δ b g) (gather (Γ ++ Δ ++ Λ) xs) ≈
    gather (Γ ++ b :: Λ) (cast (eq_sym (mf_eq_slot MarkedCirc Γ Λ b))
      (@msplice Sets cart Sets realize (boxes Γ) (boxes Λ) (boxes Δ) (MarkedCirc b)
        (assemble g) (cast (eq_sym (mf_eq_splice MarkedCirc Γ Δ Λ)) xs))).
Proof.
  induction Γ as [|a Γ IH].
  - rewrite splice_nil.
    pose (p := separate (boxes Δ) (boxes Λ) (cast (map_app_t MarkedCirc Δ Λ) xs)).
    cbn [msplice List.app].
    etransitivity; [apply wire_comp|].
    transitivity (wire_circuit (@cospan_tensor FinSet FinSet_Cocartesian _ _ _ _ g
                                  (@id FinSetCospan (sum_ports Λ)))
      (parallel_circuits (gather Δ (fst p)) (gather Λ (snd p)))).
    + apply wire_respects; [reflexivity|exact (gather_app Δ Λ xs)].
    + etransitivity; [apply wire_tensor|].
      apply parallel_respects; [reflexivity|apply wire_id].
  - destruct xs as [x xs].
    pose (e' := eq_sym (mf_eq_splice MarkedCirc Γ Δ Λ)).
    pose (d' := eq_sym (mf_eq_slot MarkedCirc Γ Λ b)).
    rewrite splice_cons, slot_cons.
    pose (k := @msplice Sets cart Sets realize (boxes Γ) (boxes Λ) (boxes Δ)
                  (MarkedCirc b) (assemble g)).
    cbn [msplice List.app gather].
    etransitivity; [apply wire_tensor|].
    transitivity (parallel_circuits x (gather (Γ ++ b :: Λ) (cast d' (k (cast e' xs))))).
    + apply parallel_respects; [apply wire_id|exact (IH xs)].
    + pose (r := @msplice Sets cart Sets realize (boxes (a :: Γ)) (boxes Λ) (boxes Δ)
                    (MarkedCirc b) (assemble g) (cast (f_equal (cons (MarkedCirc a)) e') (x,xs))).
      symmetry; refine (gather_respects (a :: Γ ++ b :: Λ)
        (cast (f_equal (cons (MarkedCirc a)) d') r) (x,cast d' (k (cast e' xs))) _).
      etransitivity; [exact (@tcast_cons Sets cart Sets realize (MarkedCirc a) _ _ d' r)|].
      pose proof (@tcast_cons Sets cart Sets realize (MarkedCirc a) _ _ e' (x,xs)) as H.
      split; [exact (fst H)|exact (proper_morphism (cast d') _ _
               (proper_morphism k _ _ (snd H)))].
Qed.

Theorem assemble_substitution {Γ Λ Δ b c}
    (f : @mhom CospanOperad (Γ ++ b :: Λ) c) (g : @mhom CospanOperad Δ b) :
    assemble (@mcomp CospanOperad Γ Λ Δ b c f g) ≈
    assemble f ∘ @tuple_graft CospanOperad MarkedCirc Γ Λ Δ b (assemble g).
Proof.
  intro xs; etransitivity; [apply wire_comp|].
  apply wire_respects; [reflexivity|].
  exact (gather_splice Γ Λ Δ b g xs).
Qed.
End Substitution.

(** Symmetry is indexed by the [tperm] witness, as for [CospanOperad]. *)
Lemma gather_perm {Γ Δ : list nat} (p : tperm Γ Δ) (xs : fillers Δ) :
    wire_circuit (@perm_arrow FinSetCospan M nat wires _ _ p) (gather Δ xs) ≈
    gather Γ (@perm_arrow Sets sym Sets realize _ _ (perm_map MarkedCirc p) xs).
Proof.
  induction p as [|a Γ Δ p IH|a b Γ|Γ Δ Λ p IH q J].
  - apply wire_id.
  - destruct xs as [x xs]. cbn [perm_arrow gather].
    etransitivity; [apply wire_tensor|].
    apply parallel_respects; [apply wire_id|exact (IH xs)].
  - destruct xs as [x [y xs]]. cbn [perm_arrow gather].
    pose (z := gather Γ xs).
    etransitivity; [apply wire_comp|].
    etransitivity; [apply wire_comp|].
    transitivity (wire_circuit (to (@tensor_assoc FinSetCospan M b a (sum_ports Γ)))
                  (parallel_circuits (parallel_circuits y x) z)); [|apply wire_assoc].
    apply wire_respects; [reflexivity|].
    transitivity (wire_circuit (@cospan_tensor FinSet FinSet_Cocartesian _ _ _ _
                    (@braid FinSetCospan M a b) (@id FinSetCospan (sum_ports Γ)))
                  (parallel_circuits (parallel_circuits x y) z)).
    + apply wire_respects; [reflexivity|apply wire_inverse, wire_assoc].
    + etransitivity; [apply wire_tensor|].
      apply parallel_respects; [apply wire_braid|apply wire_id].
  - cbn [perm_arrow]. etransitivity; [apply wire_comp|].
    etransitivity; [apply wire_respects; [reflexivity|apply J]|apply IH].
Qed.

Theorem assemble_symmetry {Γ Δ c} (p : tperm Γ Δ) (f : @mhom CospanOperad Γ c) :
    assemble (@msym CospanOperad Γ Δ c p f) ≈ assemble f ∘
      @perm_arrow Sets sym Sets realize _ _ (perm_map MarkedCirc p).
Proof.
  intro xs; etransitivity; [apply wire_comp|].
  apply wire_respects; [reflexivity|apply gather_perm].
Qed.

Definition CircAction : ColouredOperadAction CospanOperad.
Proof.
  refine (@Build_ColouredOperadAction CospanOperad MarkedCirc (@assemble)
             (@assemble_respects) _ (@assemble_substitution) (@assemble_symmetry)).
  intros a [x u]; apply assemble_identity.
Defined.

Definition CircAlgebra_with_UIP (luip : ∀ (Γ Δ : list Sets) (p q : Γ = Δ), p = q) :
    ColouredOperadAlgebra CospanOperad luip :=
  Build_ColouredOperadAlgebra luip CircAction.

(** The concrete target [SetsOperad] uses the standard library's list UIP,
    just as in Instance/Sets/Operad.v. *)
Definition CircAlgebra : MultiFunctor CospanOperad SetsOperad :=
  CircAlgebra_with_UIP (Eqdep.EqdepTheory.UIP _).

Theorem assemble_decorated {Γ b} (f : @mhom CospanOperad Γ b) (xs : fillers Γ) :
    assemble f xs ≈ circuit_compose (empty_wiring f) (gather Γ xs).
Proof. symmetry; apply wire_decorated. Qed.

Theorem CircAlgebra_decorated {Γ b} (f : @mhom CospanOperad Γ b) (xs : fillers Γ) :
    mf_map CircAlgebra f xs ≈ circuit_compose (empty_wiring f) (gather Γ xs).
Proof. apply assemble_decorated. Qed.
