Require Import Category.Lib.
Require Import Category.Theory.Category.
Require Import Category.Structure.Abelian.
Require Import Category.Construction.Ses.
Require Import Category.Instance.Ab.Character.Finite.
Require Import Category.Instance.Ab.Finite.Abelian.

(** Mac Lane, CWM, §VIII.4, Exercise 7. At the finite abelian group
    ℤ/2 the identity and zero endomorphisms differ on true. Thus its
    switch of elementary rows is an actual noninvertible bimorphism,
    not just an obstruction conditional on a nonzero object. *)
Theorem FinAb_Ses_not_Abelian : Abelian (Ses FinAb_Abelian) → False.
Proof.
  apply (ses_not_abelian ((ZMod2; ZMod2Finite) : FinAb)).
  intro E; discriminate (E true).
Qed.
