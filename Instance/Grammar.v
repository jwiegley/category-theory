Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Multicategory.
Require Import Category.Theory.Multicategory.Functor.
Require Import Category.Theory.Multicategory.Free.

From Stdlib Require Import Lists.List.
Import ListNotations.

(** * Context-free grammars present free coloured operads

    Fong and Spivak, Seven Sketches in Compositionality, §6.5.1,
    Example 6.92 (printed p. 214), crediting Hermida–Makkai–Power.
    Graphs present free categories: in [Construction/Free/Quiver.v],
    [FreeOnQuiver] keeps the vertices, generates paths from edges and
    extends interpretations uniquely ([UniversalArrowQuiverCat],
    [FreeForgetfulAdjunction]). Here the vertices are syntactic categories,
    edges become many-input rules, paths become derivation trees and
    concatenation becomes substitution into one open input.

    Rough Definition 6.91 uses ORDERED inputs. [Planar] derivations use
    just those operations. The library's [Multicategory] additionally
    requires exchange, so its free object corresponds to derivations
    [WithExchange]: explicit changes of the order of open inputs, NOT
    additional productions or a license to reorder words in a sentence.
    The action has precisely the witness laws of [Theory/Multicategory.v],
    not a claim of symmetric-group descent. We characterize the planar
    fragment on raw syntax, before quotienting by the operad laws. *)

(** A lexical entry types a terminal as a nullary rule. Keeping the
    typing separate allows a word to have several readings. A production
    lists the required nonterminals in order; the list may be empty.
    This is the many-sorted presentation, with no chosen start symbol. *)
Record ContextFreeGrammar := {
  alphabet : Type;
  nonterminal : Type;
  lexical : alphabet → nonterminal → Type;
  production : list nonterminal → nonterminal → Type
}.

Inductive GrammarGenerator (G : ContextFreeGrammar) : MultiSignature (nonterminal G) :=
  | lexical_gen {w c} : lexical G w c → GrammarGenerator [] c
  | production_gen {Γ c} : production G Γ c → GrammarGenerator Γ c.

Arguments lexical_gen {G w c} _.
Arguments production_gen {G Γ c} _.

Definition GrammarOperad (G : ContextFreeGrammar) := FreeOperad (GrammarGenerator G).

Example grammar_types (G : ContextFreeGrammar) : @mobj (GrammarOperad G) = nonterminal G.
Proof. reflexivity. Qed.

(** Open derivations, independently of the tree presentation. A hole
    expects one constituent. A substitution discharges exactly the
    selected expectation, replacing it with the new open inputs. *)
Inductive DerivationMode := Planar | WithExchange.

Inductive Derivation (G : ContextFreeGrammar) :
  DerivationMode → list (nonterminal G) → nonterminal G → Type :=
  | expect {k} (a : nonterminal G) : Derivation k [a] a
  | word {k w c} : lexical G w c → Derivation k [] c
  | rule {k Γ c} : production G Γ c → Derivation k Γ c
  | substitute {k} (l r : list (nonterminal G)) {Δ b c} :
      Derivation k (l ++ b :: r) c → Derivation k Δ b → Derivation k (l ++ Δ ++ r) c
  | exchange_inputs {Γ Δ c} : tperm Γ Δ → Derivation WithExchange Γ c →
      Derivation WithExchange Δ c.

Arguments expect {G k} a.
Arguments word {G k w c} _.
Arguments rule {G k Γ c} _.
Arguments substitute {G k} l r {Δ b c} _ _.
Arguments exchange_inputs {G Γ Δ c} _ _.

Section Correspondence.
Context {G : ContextFreeGrammar}.

Fixpoint derivation_tree {k Γ c} (d : Derivation G k Γ c) :
  OperadTree (GrammarGenerator G) Γ c :=
  match d with
  | expect a => tree_hole a
  | word x => tree_gen (lexical_gen x)
  | rule x => tree_gen (production_gen x)
  | substitute l r f g => tree_graft l r (derivation_tree f) (derivation_tree g)
  | exchange_inputs p f => tree_exchange p (derivation_tree f)
  end.

Local Definition single_step {k Γ c} (x : GrammarGenerator G Γ c) : Derivation G k Γ c :=
  match x with
  | lexical_gen w => word w
  | production_gen p => rule p
  end.

Fixpoint tree_derivation {Γ c} (t : OperadTree (GrammarGenerator G) Γ c) :
  Derivation G WithExchange Γ c :=
  match t with
  | tree_hole a => expect a
  | tree_gen x => single_step x
  | tree_graft l r f g => substitute l r (tree_derivation f) (tree_derivation g)
  | tree_exchange p f => exchange_inputs p (tree_derivation f)
  end.

(** The setoid on derivations identifies substitution histories by the
    same laws as the free operad, not by their terminal strings. *)
#[export] Instance Derivation_Setoid {Γ c} : Setoid (Derivation G WithExchange Γ c).
Proof.
  refine {| equiv := fun d e : Derivation G WithExchange Γ c =>
              TreeEq (derivation_tree d) (derivation_tree e) |}.
  constructor.
  - intros d; apply te_refl.
  - intros d e H; now apply te_sym.
  - intros d e f H K; eapply te_trans; eassumption.
Defined.

#[export] Instance substitute_respects {l r Δ b c} :
  Proper (equiv ==> equiv ==> equiv) (@substitute G WithExchange l r Δ b c).
Proof. intros d d' H f f' K; now apply te_graft. Qed.

#[export] Instance exchange_inputs_respects {Γ Δ c} (p : tperm Γ Δ) :
  Proper (equiv ==> equiv) (@exchange_inputs G Γ Δ c p).
Proof. intros d e H; now apply te_exchange. Qed.

(** Translation sends substitution to the actual zipper operation,
    and the additional constructor to the action, by computation. *)
Lemma derivation_tree_substitute {k l r Δ b c}
  (f : Derivation G k (l ++ b :: r) c) (g : Derivation G k Δ b) :
  derivation_tree (substitute l r f g) ≈
    @mcomp (GrammarOperad G) l r Δ b c (derivation_tree f) (derivation_tree g).
Proof. reflexivity. Qed.

Lemma derivation_tree_exchange {Γ Δ c} (p : tperm Γ Δ) (f : Derivation G WithExchange Γ c) :
  derivation_tree (exchange_inputs p f) ≈ @msym (GrammarOperad G) Γ Δ c p (derivation_tree f).
Proof. reflexivity. Qed.

Theorem grammar_tree_round_trip {Γ c} (t : @mhom (GrammarOperad G) Γ c) :
  derivation_tree (tree_derivation t) ≈ t.
Proof.
  change (OperadTree (GrammarGenerator G) Γ c) in t.
  induction t as [a | Γ c x | l r Δ b c f IH g J | Γ Δ c p f IH];
    cbn [tree_derivation derivation_tree].
  - reflexivity.
  - destruct x; reflexivity.
  - now apply te_graft.
  - now apply te_exchange.
Qed.

Theorem grammar_derivation_round_trip {Γ c} (d : Derivation G WithExchange Γ c) :
  tree_derivation (derivation_tree d) ≈ d.
Proof. apply grammar_tree_round_trip. Qed.

#[export] Instance tree_derivation_respects {Γ c} :
  Proper (equiv ==> equiv) (@tree_derivation Γ c).
Proof.
  intros t u H. change (derivation_tree (tree_derivation t) ≈ derivation_tree (tree_derivation u)).
  now rewrite !grammar_tree_round_trip.
Qed.

#[export] Instance derivation_tree_respects {Γ c} :
  Proper (equiv ==> equiv) (@derivation_tree WithExchange Γ c).
Proof. intros d e H; exact H. Qed.

(** Planarity is a property of a representative, NOT a predicate on
    equivalence classes: even a reflexive exchange adds a constructor. *)
Fixpoint exchange_free {Γ c} (t : OperadTree (GrammarGenerator G) Γ c) : Prop :=
  match t with
  | tree_hole _ | tree_gen _ => True
  | tree_graft _ _ f g => exchange_free f /\ exchange_free g
  | tree_exchange _ _ => False
  end.

Lemma planar_exchange_free {Γ c} (d : Derivation G Planar Γ c) :
  exchange_free (derivation_tree d).
Proof.
  remember Planar as k. induction d; simpl; [exact I | exact I | exact I | | discriminate].
  split; auto.
Qed.

Theorem planar_derivation {Γ c} (t : @mhom (GrammarOperad G) Γ c) :
  exchange_free t → { d : Derivation G Planar Γ c & derivation_tree d ≈ t }.
Proof.
  change (OperadTree (GrammarGenerator G) Γ c) in t.
  induction t as [a | Γ c x | l r Δ b c f IH g J | Γ Δ c p f IH]; intro H.
  - exists (expect a); reflexivity.
  - exists (single_step x). destruct x; reflexivity.
  - destruct H as [P Q], (IH P) as [d D], (J Q) as [e E].
    exists (substitute l r d e). now apply te_graft.
  - destruct H.
Qed.

End Correspondence.

(** ** The universal property in grammar vocabulary

    Every choice of meanings for the syntactic categories, typed
    words and production rules extends to a unique multifunctor. No
    extra datum is supplied for substitution or exchange. *)
Section Semantics.
Context {G : ContextFreeGrammar} {M : Multicategory} {φ : nonterminal G → @mobj M}.
Context (words : ∀ w c, lexical G w c → mhom [] (φ c))
        (rules : ∀ Γ c, production G Γ c → mhom (map φ Γ) (φ c)).

Definition grammar_valuation : GeneratorMap (GrammarGenerator G) φ.
Proof using Type words rules.
  intros Γ c x; destruct x as [w c x | Γ c x].
  - exact (words w c x).
  - exact (rules Γ c x).
Defined.

Definition InterpretsGrammar (F : MultiFunctor (GrammarOperad G) M) :=
  { e : ∀ a, φ a = mf_obj F a
  & ((∀ w c (x : lexical G w c),
        mtarget_cast (e c) (words w c x) ≈ mf_map F (tree_gen (lexical_gen x))) *
     (∀ Γ c (x : production G Γ c),
        mcast (map_ext_t _ _ e Γ) (mtarget_cast (e c) (rules Γ c x)) ≈
        mf_map F (tree_gen (production_gen x))))%type }.

Theorem grammar_presents_free_operad :
  ∃! F : MultiFunctor (GrammarOperad G) M, InterpretsGrammar F.
Proof.
  refine {| unique_obj := extend_operad grammar_valuation |}.
  - exists (fun _ => eq_refl); split; intros; [reflexivity | apply mcast_id].
  - intros F [e [W R]]. apply (uniqueness (free_operad_universal grammar_valuation) F).
    exists e. intros Γ c x; destruct x as [w c x | Γ c x].
    + rewrite mcast_id. apply W.
    + apply R.
Defined.

End Semantics.

(** ** Example 6.92: a determiner, an adjective and a noun *)
Module NounPhrase.

Inductive Token := The | Happy | Boy.
Inductive Phrase := Det | Adj | Noun | NP.
Inductive Lexicon : Token → Phrase → Type :=
  | the_det : Lexicon The Det
  | happy_adj : Lexicon Happy Adj
  | boy_noun : Lexicon Boy Noun.
Inductive Production : list Phrase → Phrase → Type :=
  | form_np : Production [Det; Adj; Noun] NP.

Definition English : ContextFreeGrammar :=
  {| alphabet := Token; nonterminal := Phrase; lexical := Lexicon; production := Production |}.

Local Abbreviation plug := (substitute (G:=English) (k:=Planar)).
Local Abbreviation token := (word (G:=English) (k:=Planar)).
Local Abbreviation phrase_rule := (rule (G:=English) (k:=Planar) form_np).

Definition the_happy_boy : Derivation English Planar [] NP :=
  plug [] [] (plug [] [Noun]
    (plug [] [Adj; Noun] phrase_rule (token the_det)) (token happy_adj))
    (token boy_noun).

(** Filling the first two slots in either order gives the same open
    noun phrase. This is disjoint associativity, not exchange. *)
Example fill_order :
  derivation_tree (G:=English)
    (plug [] [Noun]
      (plug [] [Adj; Noun] phrase_rule (token the_det)) (token happy_adj)) ≈
  derivation_tree (G:=English)
    (plug [] [Noun]
      (plug [Det] [Noun] phrase_rule (token happy_adj)) (token the_det)).
Proof.
  exact (te_disjoint (l:=[]) (m:=[]) (r:=[Noun])
    (tree_gen (production_gen (G:=English) form_np))
    (tree_gen (lexical_gen (G:=English) the_det)) (tree_gen (lexical_gen (G:=English) happy_adj))
    eq_refl eq_refl eq_refl eq_refl).
Qed.

(** In contrast, the following open operation changes the order of
    its inputs. It uses a structural constructor unavailable in [Planar]. *)
Definition swapped_inputs : Derivation English WithExchange [Adj; Det; Noun] NP :=
  exchange_inputs (G:=English) (tperm_swap Adj Det [Noun]) (rule (G:=English) form_np).

Example swapped_inputs_use_exchange : ¬ exchange_free (derivation_tree swapped_inputs).
Proof. exact (fun H => H). Qed.

End NounPhrase.
