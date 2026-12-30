(** #805: computation and separation tests for the two employee schemas. *)
Require Import Category.Lib.
Require Import Category.Lib.TList.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Isomorphism.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Construction.Free.Quiver.
Require Import Category.Construction.Free.Quiver.Presented.
Require Import Category.Construction.Quotient.
Require Import Category.Instance.Sets.
Require Import Category.Instance.Sets.Products.
Require Import Category.Instance.Fun.Discrete.
Require Import Category.Functor.Diagonal.
Require Stdlib.Vectors.Fin.
Require Stdlib.Strings.String.
Require Stdlib.Strings.Ascii.
Require Import Category.Construction.Schema.

(** Exercise 3.3: loops count, and both white-target columns occur in
    their respective tables.  The isomorphism fixes each column. *)
Definition employees : SchemaTable easy_employee_schema := (Employee; eq_refl).
Definition departments : SchemaTable easy_employee_schema := (Department; eq_refl).
Definition manager_column : schema_columns easy_employee_schema employees :=
  (Employee; Mngr).
Definition first_name_column : schema_columns easy_employee_schema employees :=
  (StringNode; FName).
Definition department_name_column : schema_columns easy_employee_schema departments :=
  (StringNode; DName).

Example column_readback (t : SchemaTable easy_employee_schema)
  (c : schema_columns easy_employee_schema t) :
  to (schema_columns_are_edges easy_employee_schema t) c ≈ c.
Proof. reflexivity. Qed.

(** Both diagrams have the same generators.  Without the equations of
    (3.4), neither business rule holds: the empty presentation preserves
    path length, by leastness into the original path equivalence. *)
Example same_employee_graph :
  schema_graph easy_employee_schema = schema_graph employee_schema.
Proof. reflexivity. Qed.

Lemma easy_path_length {x y : EmployeeNode}
  (p q : x ~{FreeOnQuiver EmployeeGraph}~> y) :
  @equiv _ (@homset (SchemaCat easy_employee_schema) x y) p q →
  tlist_length p = tlist_length q.
Proof.
  intro H.
  assert (Hempty : ∀ x y (f g : x ~{FreeOnQuiver EmployeeGraph}~> y),
      fe_rel employee_no_rules x y f g → f ≈ g).
  { intros u v f g [i _]. exact (Fin.case0 _ i). }
  apply (tlist'_equiv_lengths EmployeeGraph x x y p q eq_refl).
  exact (@cc_least (FreeOnQuiver EmployeeGraph) (fe_rel employee_no_rules)
           (fun x y f g => f ≈ g) (AmbientCong _) Hempty x y p q H).
Qed.

Example easy_secretary_not_identity :
  @equiv _ (@homset (SchemaCat easy_employee_schema) Department Department)
    (employee_column WorksIn ∘ employee_column Secr)
    (@id (FreeOnQuiver EmployeeGraph) Department) → False.
Proof. intro H. apply easy_path_length in H. discriminate H. Qed.

Example easy_manager_not_works_in :
  @equiv _ (@homset (SchemaCat easy_employee_schema) Employee Department)
    (employee_column WorksIn ∘ employee_column Mngr) (employee_column WorksIn) → False.
Proof. intro H. apply easy_path_length in H. discriminate H. Qed.

(** (3.4) imposes both equations in the presented category itself. *)
Example employee_presented_rules :
  let P := SchemaProj employee_schema in
  (fmap[P] (employee_column WorksIn ∘ employee_column Secr)
    ≈ fmap[P] (@id (FreeOnQuiver EmployeeGraph) Department)) ∧
  (fmap[P] (employee_column WorksIn ∘ employee_column Mngr)
    ≈ fmap[P] (employee_column WorksIn)).
Proof.
  split.
  - exact (@presented_relations_hold EmployeeGraph (fe_rel employee_rules)
             _ _ _ _ (fst employee_rules_parallel)).
  - exact (@presented_relations_hold EmployeeGraph (fe_rel employee_rules)
             _ _ _ _ (snd employee_rules_parallel)).
Qed.

(** (3.4): read both equations as actual compositions of setoid maps.
    No assumption on the instance other than its type. *)
Section BusinessRules.
Context (X : SchemaInstances employee_schema employee_typing).
Local Abbreviation Paths :=
  (instance_functor employee_schema employee_typing X ◯ SchemaProj employee_schema).

Example secretary_works_here :
  fmap[Paths] (employee_column WorksIn) ∘ fmap[Paths] (employee_column Secr)
    ≈ @id Sets (fobj[Paths] Department).
Proof.
  rewrite <- fmap_comp.
  transitivity (fmap[Paths] (@id (FreeOnQuiver EmployeeGraph) Department)).
  - exact (instance_satisfies_equations employee_schema employee_typing X
             Department Department Fin.F1).
  - exact (@fmap_id _ _ Paths Department).
Qed.

Example manager_works_here :
  fmap[Paths] (employee_column WorksIn) ∘ fmap[Paths] (employee_column Mngr)
    ≈ fmap[Paths] (employee_column WorksIn).
Proof.
  rewrite <- fmap_comp.
  exact (instance_satisfies_equations employee_schema employee_typing X
           Employee Department Fin.F1).
Qed.
End BusinessRules.

(** Positive instance, with the required value setoid at the white node. *)
Definition string_attribute : SchemaAttribute employee_schema := (StringNode; eq_refl).
Definition string_rows : SchemaCat employee_schema ⟶ Sets :=
  @Diagonal Sets (SchemaCat employee_schema) (Sets_discrete String.string).
Definition string_instance : SchemaInstances employee_schema employee_typing :=
  make_instance employee_schema employee_typing string_rows (fun _ => eq_refl).

Example string_values_pinned (X : SchemaInstances employee_schema employee_typing) :
  fobj[instance_functor employee_schema employee_typing X] StringNode =
    Sets_discrete String.string :=
  instance_attribute employee_schema employee_typing X string_attribute.

Example string_values_preserved
  (f : string_instance ~{SchemaInstances employee_schema employee_typing}~> string_instance) :
  transform[fmap[instance_forget employee_schema employee_typing] f] StringNode
    ≈ @id Sets (Sets_discrete String.string).
Proof.
  pose proof (instance_map_attribute employee_schema employee_typing f string_attribute) as H.
  change (@id Sets (Sets_discrete String.string) ∘
          transform[fmap[instance_forget employee_schema employee_typing] f] StringNode
          ≈ @id Sets (Sets_discrete String.string)) in H.
  now rewrite id_left in H.
Qed.

(** Negative control: an actual object of the unrestricted comma, with
    empty attribute carrier and a comparison to strings.  No choice of
    comparison can make the empty functor into a typed instance. *)
Definition empty_rows : SchemaCat employee_schema ⟶ Sets :=
  @Diagonal Sets (SchemaCat employee_schema) (Sets_discrete Empty_set).
Program Definition blank_string (A : obj[Sets]) : A ~{Sets}~> Sets_discrete String.string :=
  {| morphism := fun _ => String.EmptyString |}.
Definition empty_comma : TypingComma employee_schema employee_typing :=
  ((empty_rows, ttt);
    @Discrete_Transform (SchemaAttribute employee_schema) Sets
      (empty_rows ◯ attribute_inclusion employee_schema) employee_typing
      (fun _ => blank_string (Sets_discrete Empty_set))).

Lemma empty_not_strings : Sets_discrete Empty_set = Sets_discrete String.string → False.
Proof.
  intro p.
  pose proof (@id_cast Sets _ _ (eq_sym p) String.EmptyString) as x.
  change Empty_set in x. destruct x.
Qed.

Example empty_comma_not_typed :
  identity_typing employee_schema employee_typing empty_comma → False.
Proof. intro H. exact (empty_not_strings (projT1 (H string_attribute))). Qed.

Example no_empty_attribute (X : SchemaInstances employee_schema employee_typing) :
  fobj[instance_functor employee_schema employee_typing X] StringNode =
    Sets_discrete Empty_set → False.
Proof.
  intro H. apply empty_not_strings.
  exact (eq_trans (eq_sym H) (string_values_pinned X)).
Qed.

(** Even on the correct carrier, identifying all values is forbidden. *)
Definition collapsed_strings : obj[Sets].
Proof.
  unshelve refine {| carrier := String.string;
                     is_setoid := {| equiv := fun _ _ => True |} |}.
  constructor; red; intros; exact I.
Defined.

Example no_collapsed_attribute (X : SchemaInstances employee_schema employee_typing) :
  fobj[instance_functor employee_schema employee_typing X] StringNode =
    collapsed_strings → False.
Proof.
  intro H.
  pose proof (eq_trans (eq_sym H) (string_values_pinned X)) as p.
  assert (all_equal : ∀ x y : collapsed_strings, x ≈ y) by exact (fun _ _ => I).
  rewrite p in all_equal.
  specialize (all_equal String.EmptyString (String.String Ascii.zero String.EmptyString)).
  discriminate all_equal.
Qed.

(** A natural endomorphism of the underlying functor may erase all names.
    It cannot be the underlying transformation of a typed endomorphism. *)
Definition erase_names : string_rows ⟹ string_rows :=
  fmap[@Diagonal Sets (SchemaCat employee_schema)]
    (blank_string (Sets_discrete String.string)).

Example no_name_erasure
  (f : string_instance ~{SchemaInstances employee_schema employee_typing}~> string_instance) :
  fmap[instance_forget employee_schema employee_typing] f ≈ erase_names → False.
Proof.
  intro H.
  pose proof (transitivity (symmetry (H StringNode)) (string_values_preserved f)) as e.
  specialize (e (String.String Ascii.zero String.EmptyString)). discriminate e.
Qed.
