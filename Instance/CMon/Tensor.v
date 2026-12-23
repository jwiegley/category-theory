Require Import Category.Lib.
Require Import Category.Lib.Setoid.Propositional.
Require Import Category.Theory.Category.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Functor.
Require Import Category.Functor.Bifunctor.
Require Import Category.Construction.Product.
Require Import Category.Instance.Sets.
Require Import Category.Instance.CMon.

(** * The tensor product of commutative monoids (Seven Sketches, Example 5.73)

    As in Instance/Ab/Tensor.v we present the free sums by constructors
    and impose the laws as a propositional setoid. Without cancellation,
    additivity does not imply preservation of zero: both zero equations
    must be imposed separately. *)

#[local] Obligation Tactic := idtac.

(** ** Formal sums and the bilinearity quotient *)

Section Tensor.

Context (G H : CMonObject).

Inductive tsum : Type :=
  | ts_gen  : carrier G → carrier H → tsum
  | ts_zero : tsum
  | ts_plus : tsum → tsum → tsum.

Inductive ts_eq : tsum → tsum → Prop :=
  | te_gen {g g' : carrier G} {h h' : carrier H} :
      g ≈ g' → h ≈ h' → ts_eq (ts_gen g h) (ts_gen g' h')
  | te_plus {s s' t t'} :
      ts_eq s s' → ts_eq t t' → ts_eq (ts_plus s t) (ts_plus s' t')
  | te_assoc (s t u : tsum) :
      ts_eq (ts_plus (ts_plus s t) u) (ts_plus s (ts_plus t u))
  | te_comm (s t : tsum) : ts_eq (ts_plus s t) (ts_plus t s)
  | te_zero_l (s : tsum) : ts_eq (ts_plus ts_zero s) s
  | te_bilin_l (g g' : carrier G) (h : carrier H) :
      ts_eq (ts_gen (cmon_plus G g g') h)
            (ts_plus (ts_gen g h) (ts_gen g' h))
  | te_bilin_r (g : carrier G) (h h' : carrier H) :
      ts_eq (ts_gen g (cmon_plus H h h'))
            (ts_plus (ts_gen g h) (ts_gen g h'))
  | ts_gen_zero_l (h : carrier H) : ts_eq (ts_gen (cmon_zero G) h) ts_zero
  | ts_gen_zero_r (g : carrier G) : ts_eq (ts_gen g (cmon_zero H)) ts_zero
  | te_sym {s t} : ts_eq s t → ts_eq t s
  | te_trans {s t u} : ts_eq s t → ts_eq t u → ts_eq s u.

Lemma ts_refl (s : tsum) : ts_eq s s.
Proof.
  induction s.
  - exact (te_gen (reflexivity _) (reflexivity _)).
  - exact (te_trans (te_sym (te_zero_l ts_zero)) (te_zero_l ts_zero)).
  - exact (te_plus IHs1 IHs2).
Qed.

Lemma ts_eq_Equivalence : Equivalence ts_eq.
Proof.
  constructor.
  - exact ts_refl.
  - exact (fun s t => te_sym).
  - exact (fun s t u => te_trans).
Qed.

Definition ts_Setoid : Setoid tsum := {|
  equiv        := ts_eq;
  setoid_equiv := ts_eq_Equivalence
|}.

Definition CMonTensor : CMonObject := {|
    cmon_setoid := {| carrier := tsum; is_setoid := ts_Setoid |};
    cmon_zero := ts_zero;
    cmon_plus := ts_plus;
    cmon_plus_respects := fun _ _ Hs _ _ Ht => te_plus Hs Ht;
    cmon_plus_assoc := te_assoc;
    cmon_plus_comm := te_comm;
    cmon_plus_zero_l := te_zero_l;
    cmon_prop := @PropEquiv_of_relation _ ts_Setoid ts_eq
                   (fun _ _ h => h) (fun _ _ h => h)
|}.

(** ** Bilinear maps and the universal property *)

Record Bilinear (K : CMonObject) := {
  bilin_map : carrier G → carrier H → carrier K;
  bilin_respects :
    Proper (equiv ==> equiv ==> equiv) bilin_map;
  bilin_add_l (g g' : carrier G) (h : carrier H) :
    bilin_map (cmon_plus G g g') h
      ≈ cmon_plus K (bilin_map g h) (bilin_map g' h);
  bilin_add_r (g : carrier G) (h h' : carrier H) :
    bilin_map g (cmon_plus H h h')
      ≈ cmon_plus K (bilin_map g h) (bilin_map g h');
  bilin_zero_l (h : carrier H) : bilin_map (cmon_zero G) h ≈ cmon_zero K;
  bilin_zero_r (g : carrier G) : bilin_map g (cmon_zero H) ≈ cmon_zero K
}.

Arguments bilin_map {K} _ _ _.
Arguments bilin_respects {K} _.
Arguments bilin_add_l {K} _ _ _ _.
Arguments bilin_add_r {K} _ _ _ _.

Definition tensor_gen : Bilinear CMonTensor :=
  @Build_Bilinear CMonTensor ts_gen
    (fun _ _ Hg _ _ Hh => te_gen Hg Hh)
    te_bilin_l
    te_bilin_r ts_gen_zero_l ts_gen_zero_r.

Fixpoint tensor_med_fun {K : CMonObject} (β : Bilinear K) (s : tsum) :
  carrier K :=
  match s with
  | ts_gen g h  => bilin_map β g h
  | ts_zero     => cmon_zero K
  | ts_plus s t => cmon_plus K (tensor_med_fun β s) (tensor_med_fun β t)
  end.

(* Eliminate the propositional relation into the target’s Prop mirror. *)
Lemma tensor_med_respects {K : CMonObject} (β : Bilinear K) (s t : tsum) :
  ts_eq s t → tensor_med_fun β s ≈ tensor_med_fun β t.
Proof.
  intro He.
  apply pequiv_to.
  induction He as
    [ g g' h h' Hg Hh | s s' t t' _ IH1 _ IH2
    | s t u | s t | s | g g' h | g h h' | h | g
    | s t _ IH | s t u _ IH1 _ IH2 ]; simpl.
  - apply pequiv_from; exact (bilin_respects β _ _ Hg _ _ Hh).
  - apply pequiv_from.
    exact (cmon_plus_respects K _ _ (pequiv_to _ _ IH1)
                                _ _ (pequiv_to _ _ IH2)).
  - apply pequiv_from; exact (cmon_plus_assoc K _ _ _).
  - apply pequiv_from; exact (cmon_plus_comm K _ _).
  - apply pequiv_from; exact (cmon_plus_zero_l K _).
  - apply pequiv_from; exact (bilin_add_l β _ _ _).
  - apply pequiv_from; exact (bilin_add_r β _ _ _).
  - apply pequiv_from; exact (bilin_zero_l _ β _).
  - apply pequiv_from; exact (bilin_zero_r _ β _).
  - exact (symmetry IH).
  - exact (transitivity IH1 IH2).
Qed.

Program Definition tensor_ump {K : CMonObject} (β : Bilinear K) :
  CMonHom CMonTensor K := {|
  cmon_map := {| morphism := tensor_med_fun β |}
|}.
Next Obligation.
  intros K β s t He; exact (tensor_med_respects β s t He).
Qed.
Next Obligation.
  intros K β; simpl; reflexivity.
Qed.
Next Obligation.
  intros K β s t; simpl; reflexivity.
Qed.

Lemma tensor_ump_gen {K : CMonObject} (β : Bilinear K)
  (g : carrier G) (h : carrier H) :
  cmon_map (tensor_ump β) (ts_gen g h) ≈ bilin_map β g h.
Proof.
  simpl; reflexivity.
Qed.

Lemma tensor_ump_tensor_gen {K : CMonObject} (β : Bilinear K)
  (g : carrier G) (h : carrier H) :
  cmon_map (tensor_ump β) (bilin_map tensor_gen g h) ≈ bilin_map β g h.
Proof.
  exact (tensor_ump_gen β g h).
Qed.

Lemma tensor_hom_ext {K : CMonObject} (f g : CMonHom CMonTensor K) :
  (∀ (a : carrier G) (b : carrier H),
      cmon_map f (ts_gen a b) ≈ cmon_map g (ts_gen a b)) →
  ∀ s : tsum, cmon_map f s ≈ cmon_map g s.
Proof.
  intros Hgen s; induction s.
  - exact (Hgen c c0).
  - exact (transitivity (cmon_map_zero f)
             (symmetry (cmon_map_zero g))).
  - refine (transitivity (cmon_map_plus f s1 s2) _).
    refine (transitivity _ (symmetry (cmon_map_plus g s1 s2))).
    exact (cmon_plus_respects K _ _ IHs1 _ _ IHs2).
Qed.

Lemma tensor_ump_unique {K : CMonObject} (β : Bilinear K)
  (f : CMonHom CMonTensor K) :
  (∀ (a : carrier G) (b : carrier H),
      cmon_map f (ts_gen a b) ≈ bilin_map β a b) →
  f ≈ tensor_ump β.
Proof.
  intros Hgen s.
  refine (tensor_hom_ext f (tensor_ump β) _ s).
  intros a b.
  exact (transitivity (Hgen a b) (symmetry (tensor_ump_gen β a b))).
Qed.

End Tensor.

Arguments ts_gen {G H} g h.
Arguments ts_zero {G H}.
Arguments ts_plus {G H} s t.
Arguments ts_eq {G H} s t.
Arguments ts_gen_zero_l {G H} h.
Arguments ts_gen_zero_r {G H} g.
Arguments ts_refl {G H} s.
Arguments te_gen {G H g g' h h'} _ _.
Arguments te_plus {G H s s' t t'} _ _.
Arguments te_assoc {G H} s t u.
Arguments te_comm {G H} s t.
Arguments te_zero_l {G H} s.
Arguments te_bilin_l {G H} g g' h.
Arguments te_bilin_r {G H} g h h'.
Arguments te_sym {G H s t} _.
Arguments te_trans {G H s t u} _ _.

#[export] Instance ts_eq_Equivalence_Prop {G H : CMonObject} :
  RelationClasses.Equivalence (@ts_eq G H).
Proof.
  constructor.
  - exact ts_refl.
  - exact (fun s t => te_sym).
  - exact (fun s t u => te_trans).
Qed.

#[export] Existing Instance ts_eq_Equivalence.
Arguments CMonTensor G H : clear implicits.
Arguments Bilinear G H K : clear implicits.
Arguments bilin_map {G H K} _ _ _.
Arguments bilin_respects {G H K} _.
Arguments bilin_add_l {G H K} _ _ _ _.
Arguments bilin_add_r {G H K} _ _ _ _.
Arguments tensor_gen {G H}.
Arguments tensor_med_fun {G H K} β s.
Arguments tensor_ump {G H K} β.
Arguments tensor_ump_gen {G H K} β g h.
Arguments tensor_hom_ext {G H K} f g _ s.
Arguments tensor_ump_unique {G H K} β f _.

Arguments bilin_zero_l {G H K} _ _.
Arguments bilin_zero_r {G H K} _ _.

(** Restriction to pure tensors is inverse to extension. *)
Section Universal.
Context {A B C : CMonObject}.

Definition tensor_restrict (f : CMonHom (CMonTensor A B) C) : Bilinear A B C.
Proof.
  refine (@Build_Bilinear A B C (fun a b => f (ts_gen a b)) _ _ _ _ _).
  - intros a a' E b b' H. apply proper_morphism. exact (te_gen E H).
  - intros a a' b. etransitivity; [|apply (cmon_map_plus f (ts_gen a b) (ts_gen a' b))].
    apply proper_morphism. apply te_bilin_l.
  - intros a b b'. etransitivity; [|apply (cmon_map_plus f (ts_gen a b) (ts_gen a b'))].
    apply proper_morphism. apply te_bilin_r.
  - intro b. etransitivity; [|apply (cmon_map_zero f)]. apply proper_morphism. apply ts_gen_zero_l.
  - intro a. etransitivity; [|apply (cmon_map_zero f)]. apply proper_morphism. apply ts_gen_zero_r.
Defined.

Definition bilinear_set : SetoidObject.
Proof using A B C.
  unshelve refine {| carrier := Bilinear A B C;
    is_setoid := {| equiv := fun f g => ∀ a b, bilin_map f a b ≈ bilin_map g a b |} |}.
  all: try typeclasses eauto.
  split.
  - intros f a b. reflexivity.
  - intros f g E a b. symmetry. apply E.
  - intros f g h E H a b. transitivity (bilin_map g a b); [apply E|apply H].
Defined.

Definition tensor_universal :
    {| carrier := CMonHom (CMonTensor A B) C; is_setoid := CMonHom_Setoid |}
    ≅[Sets] bilinear_set.
Proof.
  unshelve refine (@Build_Isomorphism Sets
    {| carrier := CMonHom (CMonTensor A B) C; is_setoid := CMonHom_Setoid |}
    bilinear_set {| morphism := tensor_restrict |} {| morphism := tensor_ump |} _ _).
  - intros f g E a b. exact (E (ts_gen a b)).
  - intros f g E s. refine (tensor_hom_ext (tensor_ump f) (tensor_ump g) _ s). intros a b. exact (E a b).
  - intros f a b. reflexivity.
  - intro f. symmetry. apply (tensor_ump_unique (tensor_restrict f) f). intros a b. reflexivity.
Defined.
End Universal.

(** ** Bifunctoriality *)

Program Definition tensor_map {G G' H H' : CMonObject}
  (f : CMonHom G G') (k : CMonHom H H') :
  CMonHom (CMonTensor G H) (CMonTensor G' H') :=
  tensor_ump (@Build_Bilinear G H (CMonTensor G' H')
    (fun g h => ts_gen (cmon_map f g) (cmon_map k h)) _ _ _ _ _).
Next Obligation.
  intros G G' H H' f k g g' Hg h h' Hh.
  exact (te_gen (proper_morphism (cmon_map f) _ _ Hg)
                (proper_morphism (cmon_map k) _ _ Hh)).
Qed.
Next Obligation.
  intros G G' H H' f k g g' h.
  refine (te_trans (te_gen (cmon_map_plus f g g') (reflexivity _)) _).
  exact (te_bilin_l _ _ _).
Qed.
Next Obligation.
  intros G G' H H' f k g h h'.
  refine (te_trans (te_gen (reflexivity _) (cmon_map_plus k h h')) _).
  exact (te_bilin_r _ _ _).
Qed.

Next Obligation.
  intros G G' H H' f k h.
  exact (te_trans (te_gen (cmon_map_zero f) (reflexivity _)) (ts_gen_zero_l _)).
Qed.
Next Obligation.
  intros G G' H H' f k g.
  exact (te_trans (te_gen (reflexivity _) (cmon_map_zero k)) (ts_gen_zero_r _)).
Qed.

Lemma tensor_map_gen {G G' H H' : CMonObject}
  (f : CMonHom G G') (k : CMonHom H H') (g : carrier G) (h : carrier H) :
  cmon_map (tensor_map f k) (ts_gen g h)
    ≈ ts_gen (cmon_map f g) (cmon_map k h).
Proof.
  simpl; reflexivity.
Qed.

Program Definition CMonTensor_Functor : CMon ∏ CMon ⟶ CMon := {|
  fobj := fun p => CMonTensor (fst p) (snd p);
  fmap := fun p q f => tensor_map (fst f) (snd f)
|}.
Next Obligation.
  intros [G H] [G' H'] [f k] [f' k'] [Hf Hk]; simpl in *.
  apply (tensor_hom_ext (tensor_map f k) (tensor_map f' k')).
  intros a b.
  exact (te_gen (Hf a) (Hk b)).
Qed.
Next Obligation.
  intros [G H]; simpl.
  apply (tensor_hom_ext (tensor_map cmon_hom_id cmon_hom_id) cmon_hom_id).
  intros a b; simpl.
  exact (ts_refl _).
Qed.
Next Obligation.
  intros [G H] [G' H'] [G'' H''] [f k] [f' k']; simpl.
  apply (tensor_hom_ext
           (tensor_map (cmon_hom_compose f f') (cmon_hom_compose k k'))
           (cmon_hom_compose (tensor_map f k) (tensor_map f' k'))).
  intros a b; simpl.
  exact (ts_refl _).
Qed.
