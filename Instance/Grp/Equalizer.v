Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Grp.
Require Import Category.Instance.Grp.Quotient.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Equalizer.Fork.
Require Import Category.Structure.Kernel.

(** * The equalizing subgroup (Riehl, Category Theory in Context, 3.1)

    Two homomorphisms agree on a subgroup, not in general a normal
    subgroup. Its inclusion is their equalizer. For one homomorphism
    against the trivial map we also give the fork on the library's
    existing [Grp_kernel_incl]. *)

Definition grp_equalizer_subgroup {G H : GrpObject} (f g : G ~{Grp}~> H) :
  Subgroup G.
Proof.
  unshelve refine {| sub_mem := fun a => grp_map f a ≈ grp_map g a |}.
  - intros a b Hab Ha; now rewrite <- Hab.
  - now rewrite (grp_map_unit f), (grp_map_unit g).
  - intros a b Ha Hb. now rewrite (grp_map_mul f), (grp_map_mul g), Ha, Hb.
  - intros a Ha. now rewrite (grp_map_inv f), (grp_map_inv g), Ha.
Defined.

(** An injective homomorphism presents the equalizer if it equalizes
    the pair and every agreeing element has a specified preimage.
    Injectivity proves the preimage map respects the group structure.
    This argument applies to both sigma presentations below without
    identifying their bundled group records. *)
Section Elementwise.
Context {G H K : GrpObject} (f g : G ~{Grp}~> H) (i : K ~{Grp}~> G).
Context (inj : ∀ a b : carrier K, grp_map i a ≈ grp_map i b → a ≈ b).
Context (lift : ∀ a : carrier G, grp_map f a ≈ grp_map g a → carrier K).
Context (over : ∀ a p, grp_map i (lift a p) ≈ a).

Local Definition grp_fork_lift {D : GrpObject} (h : D ~{Grp}~> G)
  (Hh : f ∘ h ≈ g ∘ h) : D ~{Grp}~> K.
Proof using inj over.
  unshelve refine (Build_GrpHom _ _
    {| morphism := fun a => lift (grp_map h a) (Hh a) |} _ _).
  - intros a b Hab; apply inj. rewrite !over. now rewrite Hab.
  - apply inj. etransitivity; [apply over|].
    transitivity (grp_unit G); [apply grp_map_unit | symmetry; apply grp_map_unit].
  - intros a b; apply inj. etransitivity; [apply over|].
    rewrite (grp_map_mul h), (grp_map_mul i).
    symmetry. apply grp_mul_respects; apply over.
Defined.

Local Definition grp_elementwise_equalizer (E : f ∘ i ≈ g ∘ i) :
  IsEqualizer f g K i.
Proof using inj lift over.
  constructor; [exact E|]. intros D h Hh.
  unshelve econstructor.
  - exact (grp_fork_lift h Hh).
  - intro a. apply over.
  - intros v Hv a. apply inj. transitivity (grp_map h a).
    + apply over.
    + symmetry. exact (Hv a).
Defined.
End Elementwise.

Definition grp_subgroup_equalizer {G H : GrpObject} (f g : G ~{Grp}~> H) :
  IsEqualizer f g _ (sub_incl (grp_equalizer_subgroup f g)).
Proof.
  pose (S := grp_equalizer_subgroup f g).
  apply (grp_elementwise_equalizer f g (sub_incl S) (sub_incl_injective S)
           (fun a p => (a; p))).
  - intros; reflexivity.
  - intro p; exact (projT2 p).
Defined.

Definition grp_kernel_is_kernel {G H : GrpObject} (f : G ~{Grp}~> H) :
  IsKernel f (Grp_kernel_incl f).
Proof.
  apply (grp_elementwise_equalizer f (@zero_mor Grp Grp_Zero G H)
           (Grp_kernel_incl f) (fun a b Hab => Hab) (fun a p => (a; p))).
  - intros; reflexivity.
  - intro p; exact (projT2 p).
Defined.
