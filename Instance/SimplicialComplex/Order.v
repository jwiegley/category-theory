Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Powerset.
Require Import Category.Instance.Powerset.
Require Import Category.Instance.Proset.
Require Import Category.Instance.Proset.Limit.
Require Import Category.Instance.SupLat.
Require Import Category.Instance.SimplicialComplex.FiniteSubsets.
Require Import Category.Instance.SimplicialComplex.
Require Import Category.Instance.SimplicialComplex.Closure.
Require Import Category.Instance.SimplicialComplex.Image.

(** Fixed-vertex structures reuse the same face record as the bundled
    category. In an empty meet, inhabitedness and finiteness remain, so
    the top contains exactly the admissible subsets. *)
Section FixedOrder.
Context (V : SetoidObject).
Local Abbreviation Sub := (carrier (Powerset_Prop_obj V)).

Definition faces_le (K L : FacesOn V) : Prop := ∀ S, fixed_face V K S -> fixed_face V L S.
Definition faces_le_preorder : RelationClasses.PreOrder faces_le.
Proof. split; [intros K S h; exact h|intros K L M h1 h2 S h; apply h2, h1, h]. Defined.
Definition PreComplexOrder : Category := Proset faces_le_preorder.

Definition faces_inf {I : Type} (F : I -> FacesOn V) : FacesOn V.
Proof.
  unshelve refine {| fixed_face := fun S => subset_inhabited S /\ subset_finitely_bounded S /\ ∀ i, fixed_face V (F i) S |}.
  - intros S T e; split; intros [h [b fs]]; repeat split.
    + exact (proj1 (subset_inhabited_respects S T e) h).
    + exact (proj1 (subset_finitely_bounded_respects S T e) b).
    + intro i; exact (proj1 (fixed_face_respects V (F i) S T e) (fs i)).
    + exact (proj2 (subset_inhabited_respects S T e) h).
    + exact (proj2 (subset_finitely_bounded_respects S T e) b).
    + intro i; exact (proj2 (fixed_face_respects V (F i) S T e) (fs i)).
  - intros S [h _]; exact h.
  - intros S [_ [h _]]; exact h.
  - intros S T [_ [fin faces]] sub inh; repeat split; [exact inh|eapply subset_finitely_bounded_down; eauto|].
    intro i; exact (fixed_face_down V (F i) S T (faces i) sub inh).
Defined.

Definition faces_sup {I : Type} (F : I -> FacesOn V) : FacesOn V.
Proof.
  unshelve refine {| fixed_face := fun S => ex (fun i => fixed_face V (F i) S) |}.
  - intros S T e; split; intros [i h]; exists i;
      [exact (proj1 (fixed_face_respects V (F i) S T e) h)|exact (proj2 (fixed_face_respects V (F i) S T e) h)].
  - intros S [i h]; exact (fixed_face_inhabited V (F i) S h).
  - intros S [i h]; exact (fixed_face_finite V (F i) S h).
  - intros S T [i h] sub inh; exists i; exact (fixed_face_down V (F i) S T h sub inh).
Defined.

Lemma faces_inf_lower {I : Type} (F : I -> FacesOn V) (i : I) : faces_le (faces_inf F) (F i).
Proof. intros S [_ [_ h]]; exact (h i). Qed.
Lemma faces_inf_greatest {I : Type} (F : I -> FacesOn V) (K : FacesOn V) :
  (∀ i, faces_le K (F i)) -> faces_le K (faces_inf F).
Proof. intros h S hs; repeat split; [apply (fixed_face_inhabited V K S hs)|apply (fixed_face_finite V K S hs)|intro i; exact (h i S hs)]. Qed.
Lemma faces_sup_upper {I : Type} (F : I -> FacesOn V) (i : I) : faces_le (F i) (faces_sup F).
Proof. intros S h; exists i; exact h. Qed.
Lemma faces_sup_least {I : Type} (F : I -> FacesOn V) (K : FacesOn V) :
  (∀ i, faces_le (F i) K) -> faces_le (faces_sup F) K.
Proof. intros h S [i hs]; exact (h i S hs). Qed.

Record ComplexOn := {
  complex_faces :> FacesOn V;
  complex_singleton : ∀ v : V, fixed_face V complex_faces (Powerset_Prop_singleton_map v)
}.
Definition complex_le (K L : ComplexOn) : Prop := faces_le K L.
Definition complex_le_preorder : RelationClasses.PreOrder complex_le.
Proof. split; [intros K S h; exact h|intros K L M h1 h2 S h; apply h2, h1, h]. Defined.
Definition ComplexOrder : Category := Proset complex_le_preorder.

Definition complex_inf {I : Type} (F : I -> ComplexOn) : ComplexOn.
Proof.
  refine {| complex_faces := faces_inf (fun i => complex_faces (F i)) |}.
  intro v; repeat split.
  - exists v; apply Powerset_squash_intro; reflexivity.
  - apply subset_finitely_bounded_singleton.
  - intro i; apply complex_singleton.
Defined.

Definition complex_sup {I : Type} (F : I -> ComplexOn) : ComplexOn.
Proof.
  pose (K := ({| sc_vertices := V; sc_data := faces_sup (fun i => complex_faces (F i)) |} : PreSimplicialComplex)).
  exact {| complex_faces := sc_data (sc_pre (sc_closure K)); complex_singleton := sc_singleton (sc_closure K) |}.
Defined.

Lemma complex_inf_lower {I : Type} (F : I -> ComplexOn) (i : I) : complex_le (complex_inf F) (F i).
Proof. exact (faces_inf_lower (fun j => complex_faces (F j)) i). Qed.
Lemma complex_inf_greatest {I : Type} (F : I -> ComplexOn) (K : ComplexOn) :
  (∀ i, complex_le K (F i)) -> complex_le K (complex_inf F).
Proof. exact (faces_inf_greatest (fun j => complex_faces (F j)) K). Qed.
Lemma complex_sup_upper {I : Type} (F : I -> ComplexOn) (i : I) : complex_le (F i) (complex_sup F).
Proof. intros S h; left; exists i; exact h. Qed.
Lemma complex_sup_least {I : Type} (F : I -> ComplexOn) (K : ComplexOn) :
  (∀ i, complex_le (F i) K) -> complex_le (complex_sup F) K.
Proof.
  intro h.
  refine (sc_closure_least (@Build_PreSimplicialComplex V (faces_sup (fun i => complex_faces (F i)))) (fixed_face V K) (fixed_face_respects V K)
    (complex_singleton K) _).
  exact (faces_sup_least (fun i => complex_faces (F i)) K h).
Qed.
(** Mutual inclusion is the object equivalence, not equality of records. *)
Definition faces_equiv (K L : FacesOn V) : Prop := faces_le K L /\ faces_le L K.
Definition complex_equiv (K L : ComplexOn) : Prop := faces_equiv K L.

#[export] Instance faces_inf_proper {I : Type} :
  Proper (pointwise_relation I faces_equiv ==> faces_equiv) (@faces_inf I).
Proof.
  intros F G e; split; apply faces_inf_greatest; intro i; intros S h;
    [apply (proj1 (e i))|apply (proj2 (e i))]; apply (faces_inf_lower _ i S h).
Qed.
#[export] Instance faces_sup_proper {I : Type} :
  Proper (pointwise_relation I faces_equiv ==> faces_equiv) (@faces_sup I).
Proof.
  intros F G e; split; apply faces_sup_least; intro i; intros S h;
    apply (faces_sup_upper _ i); [apply (proj1 (e i))|apply (proj2 (e i))]; exact h.
Qed.
#[export] Instance complex_inf_proper {I : Type} :
  Proper (pointwise_relation I complex_equiv ==> complex_equiv) (@complex_inf I).
Proof. intros F G e; exact (faces_inf_proper _ _ e). Qed.
#[export] Instance complex_sup_proper {I : Type} :
  Proper (pointwise_relation I complex_equiv ==> complex_equiv) (@complex_sup I).
Proof.
  intros F G e; split; apply complex_sup_least; intro i; intros S h;
    apply (complex_sup_upper _ i); [apply (proj1 (e i))|apply (proj2 (e i))]; exact h.
Qed.

Definition faces_top : FacesOn V := faces_inf (empty_family (A := FacesOn V)).
Definition faces_bottom : FacesOn V := faces_sup (empty_family (A := FacesOn V)).
Definition faces_meet (K L : FacesOn V) := faces_inf (pair_family K L).
Definition faces_join (K L : FacesOn V) := faces_sup (pair_family K L).
Definition complex_top : ComplexOn := complex_inf (empty_family (A := ComplexOn)).
Definition complex_bottom : ComplexOn := complex_sup (empty_family (A := ComplexOn)).
Definition complex_meet (K L : ComplexOn) := complex_inf (pair_family K L).
Definition complex_join (K L : ComplexOn) := complex_sup (pair_family K L).

#[export] Instance faces_meet_proper : Proper (faces_equiv ==> faces_equiv ==> faces_equiv) faces_meet.
Proof. intros K K' e L L' e'; apply faces_inf_proper; intros []; assumption. Qed.
#[export] Instance faces_join_proper : Proper (faces_equiv ==> faces_equiv ==> faces_equiv) faces_join.
Proof. intros K K' e L L' e'; apply faces_sup_proper; intros []; assumption. Qed.
#[export] Instance complex_meet_proper : Proper (complex_equiv ==> complex_equiv ==> complex_equiv) complex_meet.
Proof. intros K K' e L L' e'; apply complex_inf_proper; intros []; assumption. Qed.
#[export] Instance complex_join_proper : Proper (complex_equiv ==> complex_equiv ==> complex_equiv) complex_join.
Proof. intros K K' e L L' e'; apply complex_sup_proper; intros []; assumption. Qed.

Definition faces_has_all_meets : HasAllMeets faces_le.
Proof. intros I F; exists (faces_inf F); split; [exact (faces_inf_lower F)|exact (faces_inf_greatest F)]. Defined.
Definition faces_has_all_joins : HasAllJoins faces_le.
Proof. intros I F; exists (faces_sup F); split; [exact (faces_sup_upper F)|exact (faces_sup_least F)]. Defined.
Definition complex_has_all_meets : HasAllMeets complex_le.
Proof. intros I F; exists (complex_inf F); split; [exact (complex_inf_lower F)|exact (complex_inf_greatest F)]. Defined.
Definition complex_has_all_joins : HasAllJoins complex_le.
Proof. intros I F; exists (complex_sup F); split; [exact (complex_sup_upper F)|exact (complex_sup_least F)]. Defined.

Lemma complex_to_faces_le_iff (K L : ComplexOn) : faces_le K L <-> complex_le K L.
Proof. reflexivity. Qed.
End FixedOrder.


Section FacesSupLat.
Context (V : SetoidObject).
Local Instance FacesOn_Setoid : Setoid (FacesOn V).
Proof.
  refine {| equiv := faces_equiv V |}; constructor.
  - intro K; split; intros S h; exact h.
  - intros K L [h h']; exact (conj h' h).
  - intros K L M [h1 h2] [h3 h4]; split; intros S h;
      [apply h3, h1|apply h2, h4]; exact h.
Defined.
Local Definition FaceSetoid : SetoidObject :=
  {| carrier := FacesOn V; is_setoid := FacesOn_Setoid |}.

Local Definition face_sup_map : SetoidMorphism (Powerset_Prop_obj FaceSetoid) FaceSetoid.
Proof.
  unshelve refine {| morphism := fun S : carrier (Powerset_Prop_obj FaceSetoid) => faces_sup V (fun p : {K : FacesOn V | S K} => proj1_sig p) |}.
  intros S T e; split; apply faces_sup_least; intros [K hk]; simpl.
  - exact (faces_sup_upper V _ (exist _ K (proj1 (e K) hk))).
  - exact (faces_sup_upper V _ (exist _ K (proj2 (e K) hk))).
Defined.

(** The semilattice uses mutual face inclusion for its setoid equality.
    Its sup is [faces_sup] indexed by the members of the given subset. *)
Definition precomplex_SupLat : SupLatObject.
Proof using V.
  unshelve refine {| sl_set := FaceSetoid; sl_le := faces_le V; sl_sup := face_sup_map |}.
  - intros K S h; exact h.
  - intros K L M h h' S hs; exact (h' S (h S hs)).
  - intros K K' L L' [h h'] [g g'] k S hs; apply g, k, h'; exact hs.
  - intros K L h h'; exact (conj h h').
  - intros S K hk; exact (faces_sup_upper V _ (exist _ K hk)).
  - intros S K h; apply faces_sup_least; intros [L hl]; exact (h L hl).
Defined.
End FacesSupLat.

(** Properness across bundled constructions is stated at fixed vertex
    setoids, so that both face predicates have the same domain. *)
Definition bundle_pre {V : SetoidObject} (F : FacesOn V) : PreSimplicialComplex :=
  {| sc_vertices := V; sc_data := F |}.
Definition bundle_complex {V : SetoidObject} (F : ComplexOn V) : SimplicialComplex :=
  {| sc_pre := bundle_pre (complex_faces _ F); sc_singleton := complex_singleton _ F |}.

#[export] Instance sc_closure_proper (V : SetoidObject) :
  Proper (faces_equiv V ==> faces_equiv V)
    (fun F => sc_data (sc_pre (sc_closure (bundle_pre F)))).
Proof.
  intros K L [h h']; split; intros S [e|e]; [left; apply h|right|left; apply h'|right]; exact e.
Qed.

#[export] Instance sc_image_proper (V W : SetoidObject) :
  Proper (faces_equiv V ==> equiv ==> faces_equiv W)
    (fun F (f : SetoidMorphism V W) => sc_data (sc_image (bundle_pre F) W f)).
Proof.
  intros K L [h h'] f g ef; split; intros T [S [face e]];
    exists S; split; try solve [apply h; exact face | apply h'; exact face].
  - intro y; pose proof (Powerset_Prop_map_respects f g ef S y) as j.
    split; intro hy; [apply (proj1 (e y)), (proj2 j)|apply (proj1 j), (proj2 (e y))]; exact hy.
  - intro y; pose proof (Powerset_Prop_map_respects f g ef S y) as j.
    split; intro hy; [apply (proj1 (e y)), (proj1 j)|apply (proj2 j), (proj2 (e y))]; exact hy.
Qed.

Lemma sc_image_le_iff {V W : SetoidObject} (K : FacesOn V) (L : FacesOn W)
  (f : SetoidMorphism V W) :
  faces_le W (sc_data (sc_image (bundle_pre K) W f)) L <->
  (∀ S, fixed_face V K S -> fixed_face W L (Powerset_Prop_image f S)).
Proof.
  split.
  - intros h S hs; apply h; exact (sc_image_preserves_face (bundle_pre K) W f S hs).
  - exact (sc_image_least (bundle_pre K) W f (fixed_face W L) (fixed_face_respects W L)).
Qed.

Lemma sc_closure_le_iff {V : SetoidObject} (K : FacesOn V) (L : ComplexOn V) :
  faces_le V (sc_data (sc_pre (sc_closure (bundle_pre K)))) L <-> faces_le V K L.
Proof.
  split.
  - intros h S hs; apply h; exact (sc_closure_contains (bundle_pre K) S hs).
  - exact (sc_closure_least (bundle_pre K) (fixed_face V L)
      (fixed_face_respects V L) (complex_singleton V L)).
Qed.
