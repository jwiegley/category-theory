Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Morphisms.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Construction.Subcategory.
Require Import Category.Construction.Comma.
Require Import Category.Construction.Comma.Diagram.
Require Import Category.Construction.Arrow.
Require Import Category.Construction.Arrow.Functor.
Require Import Category.Construction.Ses.Ladder.
Require Import Category.Instance.Fun.Kernels.
Require Import Category.Structure.Abelian.
Require Import Category.Structure.Abelian.Snake.Connecting.

(** * Naturality of the snake boundary (CWM, §VIII.4, Exercise 4)

    An object of the index category is a ladder of short exact rows;
    its morphisms are commuting squares of ladders. Apply the right or
    left endpoint projection to the generic ladder. The pointwise kernel
    and cokernel functors then give the domain and codomain of [δ]. *)
Section Naturality.
Context {C : Category} (A : Abelian C).
Local Abbreviation S := (Ses A).
Local Abbreviation ladders := (@Arrow S).
Local Abbreviation underlying := (Incl ComposablePairs (Ses_Sub A)).
Local Abbreviation left_end :=
  (Diagram.Arrow_dom ◯ @comma_proj1 (@Arrow C) C C Diagram.Arrow_cod Id[C] ◯ underlying)%functor.
Local Abbreviation right_end :=
  (@comma_proj2 (@Arrow C) C C Diagram.Arrow_cod Id[C] ◯ underlying)%functor.
Local Abbreviation vertical := (Arrow_generic Id[ladders]).
Local Abbreviation rv := (whisker_left right_end vertical).
Local Abbreviation lv := (whisker_left left_end vertical).
Definition SnakeKernelRight : ladders ⟶ C := Fun_kernel rv.
Definition SnakeCokerLeft : ladders ⟶ C := Fun_cokernel lv.

Lemma snake_kernel_transport {U V : ladders} (s : U ~{ladders}~> V) :
  abelian_kernel (ses_right_map (`2 V)) ∘ fmap[SnakeKernelRight] s ≈
  ses_right_map (fmap[Diagram.Arrow_dom] s) ∘ abelian_kernel (ses_right_map (`2 U)).
Proof. exact (fun_kernel_map_commutes rv s). Qed.
Lemma snake_coker_transport {U V : ladders} (s : U ~{ladders}~> V) :
  fmap[SnakeCokerLeft] s ∘ abelian_coker (ses_left_map (`2 U)) ≈
  abelian_coker (ses_left_map (`2 V)) ∘ ses_left_map (fmap[Diagram.Arrow_cod] s).
Proof. exact (fun_cokernel_map_commutes lv s). Qed.

Lemma snake_naturality {U V : ladders} (s : U ~{ladders}~> V) :
  fmap[SnakeCokerLeft] s ∘ snake_connecting (`2 U) ≈
  snake_connecting (`2 V) ∘ fmap[SnakeKernelRight] s.
Proof.
  pose (top := fmap[Diagram.Arrow_dom] s). pose (bot := fmap[Diagram.Arrow_cod] s).
  pose (m := fmap[SnakeKernelRight] s). pose (n := fmap[SnakeCokerLeft] s).
  pose proof (snake_kernel_transport s) as K. fold m top in K.
  pose proof (snake_coker_transport s) as Q. fold n bot in Q.
  assert (M : ses_middle_map (`2 V) ∘ ses_middle_map top ≈ ses_middle_map bot ∘ ses_middle_map (`2 U))
    by exact (ses_middle_congr (Arrow_square U V s)).
  destruct (snake_local_zigzag (`2 U) id) as [z [v [x [y [Ev [E [F D]]]]]]].
  rewrite id_left in E, D. apply (@epic C _ _ _ Ev).
  change ((n ∘ snake_connecting (`2 U)) ∘ v ≈ (snake_connecting (`2 V) ∘ m) ∘ v).
  rewrite <- !comp_assoc, D, (comp_assoc n), Q, <- comp_assoc. symmetry.
  apply (snake_zigzag (`2 V) _ (ses_middle_map top ∘ x)).
  - rewrite (comp_assoc _ (ses_middle_map top) x), (ses_right_square top),
      <- (comp_assoc (ses_right_map top) _ x), E, (comp_assoc (ses_right_map top) _ v), <- K.
    apply comp_assoc_sym.
  - rewrite (comp_assoc _ (ses_middle_map top) x), M, <- (comp_assoc (ses_middle_map bot) _ x),
      F, (comp_assoc (ses_middle_map bot) _ y), <- (ses_left_square bot). apply comp_assoc_sym.
Qed.

Definition snake_connecting_natural : SnakeKernelRight ⟹ SnakeCokerLeft :=
  @Build_Transform' ladders C SnakeKernelRight SnakeCokerLeft
    (fun U => snake_connecting (`2 U)) (@snake_naturality).
End Naturality.
