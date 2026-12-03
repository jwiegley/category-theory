Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Theory.Natural.Transformation.
Require Import Category.Instance.Fun.
Require Import Category.Instance.Fun.Cartesian.
Require Import Category.Instance.Fun.Terminal.
Require Import Category.Structure.ZeroObject.
Require Import Category.Structure.Preadditive.
Require Import Category.Structure.Preadditive.ZeroObject.
Require Import Category.Structure.Biproduct.Cartesian.
Require Import Category.Structure.Semiadditive.
Require Import Category.Structure.Additive.

(** Mac Lane, VIII.3: the additive operations on natural transformations
    are computed in the target. Bilinearity makes their components natural;
    the abelian group laws are then the laws in each hom-setoid. *)

Section FunPreadditive.
Context {J C : Category} {P : Preadditive C}.

Definition fun_padd {F G : J ⟶ C} (a b : F ⟹ G) : F ⟹ G.
Proof using C J P.
  refine (Build_Transform' (fun j => padd (transform[a] j) (transform[b] j)) _).
  intros x y u. rewrite compose_padd_left, compose_padd_right.
  apply padd_respects; apply naturality.
Defined.

Definition fun_pzero {F G : J ⟶ C} : F ⟹ G.
Proof using C J P.
  refine (@Build_Transform' J C F G (fun _ => pzero) _).
  intros x y u. now rewrite compose_pzero_right, compose_pzero_left.
Defined.

Definition Fun_Preadditive : Preadditive ([J, C]).
Proof using C J P.
  refine (@Build_Preadditive ([J, C]) (@fun_padd) (@fun_pzero) _ _ _ _ _ _ _ _).
  - intros F G a a' Ha b b' Hb j. apply padd_respects; [exact (Ha j) | exact (Hb j)].
  - intros F G a b c j. apply padd_assoc.
  - intros F G a b j. apply padd_comm.
  - intros F G a j. apply padd_zero_left.
  - intros F G H h f g j. apply compose_padd_left.
  - intros F G H f g h j. apply compose_padd_right.
  - intros F G H f j. apply compose_pzero_left.
  - intros F G H f j. apply compose_pzero_right.
Defined.
End FunPreadditive.

Section FunAdditive.
Context {J C : Category} {A : Additive C}.

Definition fun_pneg {F G : J ⟶ C} (a : F ⟹ G) : F ⟹ G.
Proof using A C J.
  refine (Build_Transform' (fun j => pneg (transform[a] j)) _).
  intros x y u. rewrite compose_pneg_left, compose_pneg_right.
  apply pneg_respects, naturality.
Defined.

(** Keep the constant functor at the chosen zero as terminal object.
    The binary products used below have the chosen target biproducts as
    their values, so the resulting biproduct need not transfer objects. *)
Definition Fun_additive_zero : ZeroObject ([J, C]) :=
  @preadditive_zero_from_terminal ([J, C]) Fun_Preadditive
    (@Functor_Category_Terminal J C zero_terminal).

Definition Fun_Additive : Additive ([J, C]).
Proof using A C J.
  refine (@Build_Additive ([J, C]) Fun_additive_zero Fun_Preadditive
    (@cartesian_has_biproducts ([J, C]) Fun_additive_zero Fun_Preadditive
      (Functor_Category_Cartesian J C biproduct_Cartesian)) (@fun_pneg) _ _).
  - intros F G a b Hab j. apply pneg_respects. exact (Hab j).
  - intros F G a j. apply padd_pneg.
Defined.

Lemma fun_zero_component {F G : J ⟶ C} (j : J) :
  transform[@zero_mor ([J, C]) Fun_additive_zero F G] j ≈ zero_mor.
Proof using A C J.
  transitivity (@pzero C _ (F j) (G j)).
  - symmetry. exact (@pzero_zero_mor ([J, C]) Fun_Preadditive Fun_additive_zero F G j).
  - apply pzero_zero_mor.
Qed.
End FunAdditive.
