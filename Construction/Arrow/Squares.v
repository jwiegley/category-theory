Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Morphisms.Stability.
Require Import Category.Construction.Arrow.
Require Import Category.Construction.Comma.
Require Import Category.Functor.Hom.
Require Import Category.Instance.Sets.
Require Import Category.Structure.Pullback.

(** * Commutative squares as a pullback (Riehl §3.2.iii)

    Use the actual hom of the arrow category. The comma condition has
    [g ∘ u] on the left, so order the cospan accordingly. Pairing the
    two maps with their agreement lands directly in the comma hom;
    uniqueness tests the two components and ignores the proof. *)
Section SquaresOfArrows.
Context {C : Category} {a b c d : C} (f : a ~> b) (g : c ~> d).
Local Abbreviation H := (Hom C).

Definition square_set : Sets :=
  Hom (@Arrow C) (((a,b);f), ((c,d);g)).

Definition square_post : H (a,c) ~{Sets}~> H (a,d).
Proof using Type g.
  refine {| morphism := fun u => g ∘ u |}.
  intros u v e; apply compose_respects; [reflexivity|exact e].
Defined.

Definition square_pre : H (b,d) ~{Sets}~> H (a,d).
Proof using Type f.
  refine {| morphism := fun v => v ∘ f |}.
  intros u v e; apply compose_respects; [exact e|reflexivity].
Defined.

Definition square_domain : square_set ~{Sets}~> H (a,c) :=
  {| morphism := fun s : carrier square_set => fst (`1 s);
     proper_morphism := fun (s t : carrier square_set)
       (e : @equiv _ square_set s t) => fst e |}.
Definition square_codomain : square_set ~{Sets}~> H (b,d) :=
  {| morphism := fun s : carrier square_set => snd (`1 s);
     proper_morphism := fun (s t : carrier square_set)
       (e : @equiv _ square_set s t) => snd e |}.

Definition square_is_pullback :
  IsPullback square_post square_pre square_set square_domain square_codomain.
Proof.
  constructor.
  - intro s; exact (`2 s).
  - intros Q u v h.
    unshelve refine (Build_Unique _ _ _
      {| morphism := fun q => ((u q,v q);h q) |} _ _).
    + intros q r e; split; [exact (proper_morphism u q r e)|exact (proper_morphism v q r e)].
    + split; intro q; reflexivity.
    + intros w [l r] q; split; symmetry; [exact (l q)|exact (r q)].
Defined.

Definition square_pullback : Pullback square_post square_pre :=
  is_pullback_pullback square_is_pullback.
End SquaresOfArrows.
