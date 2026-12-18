Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Theory.Adjunction.
Require Import Category.Theory.Kan.Extension.
Require Import Category.Construction.Deloop.
Require Import Category.Construction.Subcategory.
Require Import Category.Functor.Diagonal.
Require Import Category.Instance.Fun.
Require Import Category.Instance.One.
Require Import Category.Instance.Two.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Kan.
Require Import Category.Instance.Sets.Complete.
Require Import Category.Instance.Sets.Cocomplete.
Require Import Category.Structure.Limit.Kan.Existence.
Require Import Category.Structure.Limit.Kan.FullyFaithful.

(* The one-object Boolean xor group has distinct endomorphisms.
   Its collapse is full, not faithful, and as faithful as the
   constant Boolean diagram. *)
Local Abbreviation BG := (Deloop Bool_Xor).
Local Abbreviation E := (Erase BG).
Local Abbreviation TBool := (@Diagonal Sets _1 bool_setoid_object).
Local Abbreviation X := (TBool ◯ E).

Definition xor_erase_full : Functor.Full E.
Proof.
  unshelve econstructor.
  - intros [] [] []; exact false.
  - intros [] [] []; reflexivity.
Defined.

Lemma xor_erase_not_faithful : Faithful E → False.
Proof.
  intro H.
  pose proof (@fmap_inj _ _ E H ttt ttt false true (reflexivity _)) as Hbad.
  discriminate Hbad.
Qed.

Definition xor_erase_as_faithful : AsFaithfulAs E X.
Proof. intros a b f g H; exact (@fmap_respects _ _ TBool _ _ _ _ H). Defined.

Lemma xor_erase_not_as_faithful_as_id : AsFaithfulAs E Id[BG] → False.
Proof.
  intro H.
  apply xor_erase_not_faithful; exact {| fmap_inj := H |}.
Qed.

Local Abbreviation R := (sets_right_kan E).
Local Abbreviation U := (@Ran _ _ _ _ R).
Local Abbreviation AR := (@ran_adjoint _ _ _ _ R).
Definition xor_ulmer : U X ◯ E ≅[[BG, Sets]] X :=
  ulmer_ran_iso E X xor_erase_full xor_erase_as_faithful (@counit _ _ _ _ AR X)
    (complete_right_kan_pointwise E Sets_Complete X).
Example xor_ulmer_forward : to xor_ulmer ≈ @counit _ _ _ _ AR X.
Proof.
  change (@counit _ _ _ _ AR X ≈ @counit _ _ _ _ AR X).
  reflexivity.
Qed.

(* The full inclusion of the terminal vertex in the walking arrow.
   Test both global FF consequences and the local counit normalization. *)
Definition terminal_vertex : Subcategory _2 :=
  @Build_Subcategory _2 (fun a => match a with TwoX => False | TwoY => True end)
    (fun _ _ _ _ _ => True) (fun _ _ _ _ _ _ _ _ _ _ => I) (fun _ _ => I).
Definition terminal_vertex_full : Subcategory.Full _2 terminal_vertex := fun _ _ _ _ _ => I.
Local Abbreviation K := (Incl _2 terminal_vertex).
Local Abbreviation KF := (Full_Implies_Full_Functor _2 terminal_vertex terminal_vertex_full).
Local Abbreviation KA := (Incl_Faithful _2 terminal_vertex).
Local Abbreviation KL := (sets_left_kan K).
Local Abbreviation KR := (sets_right_kan K).
Local Abbreviation LanK := (@Lan _ _ _ _ KL).
Local Abbreviation RanK := (@Ran _ _ _ _ KR).
Local Abbreviation ResK := (@Induced _ _ K Sets).
Local Abbreviation Psh := [Sub _2 terminal_vertex, Sets].

Definition terminal_vertex_reflection : ResK ◯ RanK ≅[[Psh,Psh]] Id :=
  pointwise_ran_reflection K KF KA KR (complete_right_kan_pointwise K Sets_Complete).
Definition terminal_vertex_coreflection : Id ≅[[Psh,Psh]] ResK ◯ LanK :=
  pointwise_lan_coreflection K KF KA KL (cocomplete_left_kan_pointwise K Sets_Cocomplete).
Definition terminal_vertex_lan_ff : (Functor.Full LanK * Faithful LanK)%type :=
  pointwise_lan_fully_faithful K KF KA KL (cocomplete_left_kan_pointwise K Sets_Cocomplete).
Definition terminal_vertex_ran_ff : (Functor.Full RanK * Faithful RanK)%type :=
  pointwise_ran_fully_faithful K KF KA KR (complete_right_kan_pointwise K Sets_Complete).

Definition terminal_vertex_extension (T : Sub _2 terminal_vertex ⟶ Sets) :
  RanK T ◯ K ≅[Psh] T :=
  full_inclusion_ran terminal_vertex terminal_vertex_full
    (@counit _ _ _ _ (@ran_adjoint _ _ _ _ KR) T)
    (complete_right_kan_pointwise K Sets_Complete T).
Example terminal_vertex_actual_counit (T : Sub _2 terminal_vertex ⟶ Sets) :
  to (terminal_vertex_extension T) ≈ @counit _ _ _ _ (@ran_adjoint _ _ _ _ KR) T.
Proof.
  change (@counit _ _ _ _ (@ran_adjoint _ _ _ _ KR) T ≈
    @counit _ _ _ _ (@ran_adjoint _ _ _ _ KR) T).
  reflexivity.
Qed.

Example terminal_vertex_counit_normalized (T : Sub _2 terminal_vertex ⟶ Sets) :
  @counit _ _ _ _ (@ran_adjoint _ _ _ _ KR) T ∘[Psh] from (terminal_vertex_extension T)
    ≈ @id Psh T :=
  full_inclusion_ran_identity_counit terminal_vertex terminal_vertex_full
    (@counit _ _ _ _ (@ran_adjoint _ _ _ _ KR) T)
    (complete_right_kan_pointwise K Sets_Complete T).
