Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Construction.Arrow.
Require Import Category.Construction.Ses.Ladder.
Require Import Category.Construction.Ses.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Kernel.
Require Import Category.Structure.Biproduct.
Require Import Category.Structure.Additive.
Require Import Category.Structure.Abelian.
Require Import Category.Structure.Additive.
Require Import Category.Structure.Abelian.Member.
Require Import Category.Structure.Additive.
Require Import Category.Structure.Abelian.Snake.
Require Import Category.Instance.Sets.
Require Import Category.Instance.CMon.
Require Import Category.Instance.Ab.Character.Finite.
Require Import Category.Instance.Ab.Finite.Abelian.

Section Cycles.
Context {C : Category} {A : Abelian C} {X Y : Ses A} (u : X ~{Ses A}~> Y).

(** Vanishing of the obstruction is sufficient to lift a member, but
    the lift is only asserted up to common epic refinement. *)
Example p555_lift_cycle (z : Member (abelian_kernel_obj (ses_right_map u)))
  (H : member_map (snake_connecting u) z ≡ₘ member_zero _) :
  ∃ y : Member (abelian_kernel_obj (ses_middle_map u)), member_map (snake_kernel_out u) y ≡ₘ z :=
  snd (fst (member_exact_at _ _) (fst (snd (snake_lemma u)))) z H.

Example p555_boundary_preimage (z : Member (abelian_coker_obj (ses_left_map u)))
  (H : member_map (snake_coker_in u) z ≡ₘ member_zero _) :
  ∃ y : Member (abelian_kernel_obj (ses_right_map u)), member_map (snake_connecting u) y ≡ₘ z :=
  snd (fst (member_exact_at _ _) (fst (snd (snd (snake_lemma u))))) z H.
End Cycles.

(** The switch ladder has [0 → x → x] above [x → x → 0], with
    identity middle vertical. Identify its right kernel and left
    cokernel using their universal properties, not their carriers. *)
Section Switch.
Context {C : Category} {A : Abelian C}.
Local Abbreviation S := (Ses A).
Local Abbreviation sw := (@ses_switch C A).
Let cycle_data (x : C) := kernel_desc (abelian_kernel_is (ses_right_map (sw x))) id (id_right _).
Let read_data (x : C) := cokernel_desc (abelian_coker_is (ses_left_map (sw x))) id (id_left _).
Let cycle (x : C) := unique_obj (cycle_data x).
Let read_class (x : C) := unique_obj (read_data x).

Local Lemma switch_class (x : C) :
  snake_connecting (sw x) ∘ cycle x ≈ abelian_coker (ses_left_map (sw x)).
Proof.
  transitivity (abelian_coker (ses_left_map (sw x)) ∘ id); [| apply id_right].
  apply (snake_zigzag (sw x) _ id id); [| reflexivity].
  transitivity (id[x]); [apply id_left | symmetry; exact (unique_property (cycle_data x))].
Qed.
Example p555_switch_value (x : C) :
  read_class x ∘ (snake_connecting (sw x) ∘ cycle x) ≈ id[x].
Proof. rewrite switch_class. apply (unique_property (read_data x)). Qed.

Let square_obj (x : C) : @Arrow S := ((ses_on_right x, ses_on_left x); sw x).
Context {x y : C} (i : x ~> y).
Let top : ses_on_right x ~{S}~> ses_on_right y.
Proof.
  refine (ses_ladder (X := ses_on_right x) (Y := ses_on_right y) zero_mor i i _ _).
  - etransitivity; [apply zero_mor_right | symmetry; apply zero_mor_left].
  - etransitivity; [apply id_left | symmetry; apply id_right].
Defined.
Let bot : ses_on_left x ~{S}~> ses_on_left y.
Proof.
  refine (ses_ladder (X := ses_on_left x) (Y := ses_on_left y) i i zero_mor _ _).
  - etransitivity; [apply id_left | symmetry; apply id_right].
  - etransitivity; [apply zero_mor_right | symmetry; apply zero_mor_left].
Defined.
Let square : square_obj x ~{@Arrow S}~> square_obj y.
Proof.
  refine ((top,bot); _). apply ses_middle_ext. change (id ∘ i ≈ i ∘ id).
  now rewrite id_left, id_right.
Defined.

(** Transport the cycle to a *different* ladder, then take the boundary
    and read the class. Naturality moves this computation to the source
    ladder and yields the supplied map [i], not just an abstract square. *)
Local Abbreviation ki := (@fmap (@Arrow S) C (SnakeKernelRight A) (square_obj x) (square_obj y) square).
Local Abbreviation qi := (@fmap (@Arrow S) C (SnakeCokerLeft A) (square_obj x) (square_obj y) square).
Definition switch_transport : x ~> y := read_class y ∘ (snake_connecting (sw y) ∘ (ki ∘ cycle x)).

Example p555_transport_class : switch_transport ≈ i.
Proof.
  unfold switch_transport. pose proof (naturality (snake_connecting_natural A) (square_obj x) (square_obj y) square) as N.
  change (qi ∘ snake_connecting (sw x) ≈
          snake_connecting (sw y) ∘ ki) in N.
  transitivity (read_class y ∘ (qi ∘ (snake_connecting (sw x) ∘ cycle x))).
  - apply compose_respects; [reflexivity |].
    transitivity ((snake_connecting (sw y) ∘ ki) ∘ cycle x); [apply comp_assoc |].
    rewrite <- N. apply comp_assoc_sym.
  - assert (Q : qi ∘ abelian_coker (ses_left_map (sw x)) ≈ abelian_coker (ses_left_map (sw y)) ∘ i)
      by exact (@snake_coker_transport C A (square_obj x) (square_obj y) square).
    rewrite switch_class, Q, comp_assoc. transitivity (id ∘ i); [| apply id_left].
    apply compose_respects; [exact (unique_property (read_data y)) | reflexivity].
Qed.
End Switch.

Section Finite.
Let T : FinAb := (ZMod2; ZMod2Finite).
Example p555_nonzero_boundary : snake_connecting (ses_switch (A := FinAb_Abelian) T) ≈ zero_mor → False.
Proof.
  intro Z. pose proof (@p555_switch_value FinAb FinAb_Abelian T) as E.
  rewrite Z, zero_mor_right, zero_mor_left in E. discriminate (E true).
Qed.

(** In particular, transport along the second-axis inclusion ℤ/2 → (ℤ/2)²
    carries the generator to [(false,true)], not the zero class. *)
Let axis := bi_inr (FinAb_Biproduct T T).
Example p555_transport_generator :
  (`1 (@switch_transport FinAb FinAb_Abelian T (finab_product T T) axis)) true ≈ (false, true).
Proof. exact (@p555_transport_class FinAb FinAb_Abelian T (finab_product T T) axis true). Qed.
End Finite.
