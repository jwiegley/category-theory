Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Structure.Terminal.
Require Import Category.Structure.Initial.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Preadditive.
Require Import Category.Structure.Preadditive.ZeroObject.

Section Consumers.
Context {C : Category} `{P : @Preadditive C}.

(** Start with a universal property on just one side. Use the other
    side of the constructed zero object at the caller's original object. *)
Example p533_into_initial (J : @Initial C) {x : C}
  (f g : x ~> @initial_obj C J) : f ≈ g :=
  @one_unique C (@zero_terminal C (preadditive_zero_from_initial J)) x f g.

Example p533_out_of_terminal (T : @Terminal C) {x : C}
  (f g : @terminal_obj C T ~> x) : f ≈ g :=
  @zero_unique C (@zero_initial C (preadditive_zero_from_terminal T)) x f g.

(** Test both directions of the endomorphism condition through the
    four-way characterization, including a composite between other objects. *)
Example p533_terminal_endomorphism {z : C} (T : IsTerminalObj z) (e : z ~> z) :
  e ≈ pzero.
Proof.
  destruct (preadditive_zero_object_iff z) as [[_ [term_id _]] [_ id_end]].
  exact (id_end (term_id T) e).
Qed.

Example p533_through_trivial_end {z x y : C} (E : ∀ e : z ~> z, e ≈ pzero)
  (f : x ~> z) (g : z ~> y) : g ∘ f ≈ pzero.
Proof.
  destruct (preadditive_zero_object_iff z) as [[_ [_ id_term]] [end_id _]].
  rewrite (is_terminal_unique (id_term (end_id E)) f pzero).
  apply compose_pzero_right.
Qed.

Example p533_tunnel_from_initial (J : @Initial C) (x y : C) :
  @zero_mor C (preadditive_zero_from_initial J) x y ≈ @pzero C P x y.
Proof. symmetry. apply pzero_zero_mor. Qed.

End Consumers.
