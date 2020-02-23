From stdpp Require Export sets coPset.
From iris.algebra Require Export cmra sets.
Set Default Proof Using "Type".

(** Union and disjoint union CMRAs for [coPset] (see [sets]). *)

(** Backwards compatibility for the union CMRA *)
Notation coPsetO := (setO coPset) (only parsing).
Notation coPsetR := (setR coPset) (only parsing).
Notation coPsetUR := (setUR coPset) (only parsing).

Notation coPset_op_union := set_op_union (only parsing).
Notation coPset_core_self := set_core_self (only parsing).
Notation coPset_included := set_included (only parsing).
Notation coPset_opM := set_opM (only parsing).
Notation coPset_update := set_update (only parsing).
Notation coPset_local_update := set_local_update (only parsing).

(** Backwards compatibility for the disjoint union CMRA *)
Notation coPset_disj := (set_disj coPset) (only parsing).
Notation CoPset X := (SetDisj X) (only parsing).
Notation CoPsetBot := SetDisjBot (only parsing).

Notation coPset_disjO := (set_disjO coPset) (only parsing).
Notation coPset_disjR := (set_disjR coPset) (only parsing).
Notation coPset_disjUR := (set_disjUR coPset) (only parsing).

Notation coPset_disj_included := set_disj_included (only parsing).
Notation coPset_disj_valid_inv_l := set_disj_valid_inv_l (only parsing).
Notation coPset_disj_union := set_disj_union (only parsing).
Notation coPset_disj_valid_op := set_disj_valid_op (only parsing).

Definition ucmra_mixin_of' A {Ac : ucmraT} (f : Ac → A) :
  UcmraMixin Ac := ucmra_mixin Ac.
Notation ucmra_mixin_of A :=
  ltac:(let H := eval hnf in (ucmra_mixin_of' A id) in exact H)
  (only parsing).
Notation cmra_of A := (CmraT A (cmra_mixin_of A)) (only parsing).
Notation ucmra_of A := (UcmraT A (ucmra_mixin_of A)) (only parsing).
Goal ucmra_of (set_disj coPset) = set_disjUR coPset.
Proof. done. Qed.

(* Here's one problem from `namespace_map`. *)
(* Replacing the notation for [coPsetUR] with a `Canonical Structure`
definition does not help. *)
Goal (ε : set_disj coPset) ≼ (ε : set_disj coPset).
Proof.
  (* The TC search for [CmraTotal ?A] considers [A := set_disjR
  coPset] but fails to consider [A := set_disjUR coPSet]. *)
  Fail by apply: cmra_core_mono.
  by apply: (cmra_core_mono(A:=set_disjUR coPset)).
  Unshelve. exact (SetDisj ∅).
Qed.
