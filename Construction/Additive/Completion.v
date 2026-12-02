(** * The additive completion (Mac Lane VIII.2, Exercise 6)

    [Add_inclusion] embeds a category with abelian hom-groups as singleton
    tuples. [Add_universal] extends additive functors by finite biproducts.
    [Add_K_Matr] identifies the completion of a one-object commutative ring
    with the matrix category of [Category.Instance.Matr], up to isomorphism
    in [Cat], not equality of category records. *)
Require Import Category.Lib.
Require Export Category.Construction.Additive.Completion.Universal.
Require Export Category.Construction.Additive.Completion.RingMatrices.
