Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Theory.Functor.
Require Import Category.Structure.Cone.
Require Import Category.Structure.Limit.
Require Import Category.Instance.Two.
Require Import Category.Instance.Two.Discrete.
Require Import Category.Instance.Fun.NonPointwiseLimit.

(** The constructed limit is the identity on n, while the target
    values w and e have two incomparable lower bounds, n and s. *)
Example product_apex_source :
  fobj[vertex_obj[product_cone]] TwoX = DN := eq_refl.
Example product_apex_target :
  fobj[vertex_obj[product_cone]] TwoY = DN := eq_refl.
Example target_lower_bounds_incomparable :
  (diamond_le DN DS → False) * (diamond_le DS DN → False) :=
  (fun h => h, fun h => h).

(** The colimit is the identity on e, while the source values n and s
    have two incomparable upper bounds, w and e. *)
Example coproduct_apex_source :
  fobj[vertex_obj[coproduct_cocone]] TwoX = DE := eq_refl.
Example coproduct_apex_target :
  fobj[vertex_obj[coproduct_cocone]] TwoY = DE := eq_refl.
Example source_upper_bounds_incomparable :
  (diamond_le DW DE → False) * (diamond_le DE DW → False) :=
  (fun h => h, fun h => h).

Example witnesses_inhabited :
  (Limit product_diagram * Colimit coproduct_diagram)%type :=
  (fst dubuc_non_pointwise_limit, fst riehl_non_pointwise_colimit).
