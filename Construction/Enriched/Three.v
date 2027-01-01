Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Structure.Thin.
Require Import Category.Structure.Monoidal.
Require Import Category.Construction.Enriched.
Require Import Category.Instance.Ordinal.
Require Import Category.Instance.Proset.Order.
Require Import Category.Instance.Three.
Require Import Category.Instance.Three.Monoidal.
From Stdlib Require Import Lia.

(** * Categories enriched in no < maybe < yes

    Seven Sketches Exercise 2.61 (printed p. 63). Such a category grades
    each pair of objects by a degree of certainty that the first is below
    the second. [eid] says yes <= X(x,x), which forces X(x,x) = yes
    ([tg_refl]); [ecompose] says min(X(x,y), X(y,z)) <= X(x,z), a
    three-valued transitivity ([tg_trans]). The enrichment laws hold
    because the base is thin. The translations preserve carrier and grades;
    equality of whole records is not claimed. *)

Lemma three_from_yes (x : Ord_obj 3) :
  thin_preorder (Ordinal 3) three_yes x -> x = three_yes.
Proof. intro h; pose proof (le_t_to_le (ord_bound x)); three_order. Qed.

Record ThreeGraded := {
  tg_carrier : Type;
  tg_grade : tg_carrier -> tg_carrier -> Ord_obj 3;
  tg_refl : forall x, tg_grade x x = three_yes;
  tg_trans : forall x y z, thin_preorder (Ordinal 3)
    (three_min (tg_grade x y) (tg_grade y z)) (tg_grade x z)
}.

Definition ThreeGraded_of_Enriched (E : @Enriched Three_Chain Three_Monoidal) :
  ThreeGraded.
Proof.
  unshelve refine {| tg_carrier := @eobj _ _ E;
                     tg_grade := fun x y => @ehom _ _ E x y |}.
  - intro x; exact (three_from_yes _ (@eid _ _ E x)).
  - intros x y z; rewrite three_min_comm; exact (@ecompose _ _ E x y z).
Defined.

Definition Enriched_of_ThreeGraded (G : ThreeGraded) :
  @Enriched Three_Chain Three_Monoidal.
Proof.
  unshelve refine (@Build_Enriched Three_Chain Three_Monoidal
    (tg_carrier G) (tg_grade G) _ _ _ _ _).
  - intro x; simpl; rewrite (tg_refl G x); apply three_yes_top.
  - intros x y z; simpl; rewrite three_min_comm; exact (tg_trans G x y z).
  - intros; apply (proset_thin three_order).
  - intros; apply (proset_thin three_order).
  - intros; apply (proset_thin three_order).
Defined.

(** The two translations fix carrier and grades by conversion. *)
Example three_graded_roundtrip (G : ThreeGraded) (x y : tg_carrier G) :
  tg_grade (ThreeGraded_of_Enriched (Enriched_of_ThreeGraded G)) x y =
    tg_grade G x y := eq_refl.
Example three_enriched_roundtrip (E : @Enriched Three_Chain Three_Monoidal)
  (x y : E) :
  @ehom _ _ (Enriched_of_ThreeGraded (ThreeGraded_of_Enriched E)) x y =
    @ehom _ _ E x y := eq_refl.

(** ** A worked example

    Rows are the first argument, columns the second:

              Ann    Bob    Cy
      Ann     yes    maybe  maybe
      Bob     no     yes    yes
      Cy      no     no     yes    *)
Inductive Suspect := Ann | Bob | Cy.
Definition suspect_grade (x y : Suspect) : Ord_obj 3 :=
  match x, y with
  | Ann, Ann => three_yes | Ann, Bob => three_maybe | Ann, Cy => three_maybe
  | Bob, Ann => three_no  | Bob, Bob => three_yes   | Bob, Cy => three_yes
  | Cy,  Ann => three_no  | Cy,  Bob => three_no    | Cy,  Cy => three_yes
  end.
Definition Suspects : ThreeGraded.
Proof.
  refine {| tg_carrier := Suspect; tg_grade := suspect_grade |}.
  - intros []; reflexivity.
  - intros [] [] []; apply three_le_iff; vm_compute; lia.
Defined.
Definition Suspects_Enriched := Enriched_of_ThreeGraded Suspects.
Example suspects_roundtrip (x y : Suspect) :
  tg_grade (ThreeGraded_of_Enriched Suspects_Enriched) x y = suspect_grade x y
  := eq_refl.
