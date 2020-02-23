From stdpp Require Export sets coPset.
From iris.algebra Require Export cmra sets.
Set Default Proof Using "Type".

(** Union and disjoint union CMRAs for [coPset] (see [sets]). *)

Lemma coPset_semi_set_mixin : SemiSet positive coPset.
Proof. apply _. Qed.
Canonical Structure coPsetU := SemiSetT _ _ coPset_semi_set_mixin.

Lemma coPset_disjoint_set_mixin : DisjointSetMixin positive coPset.
Proof. split; apply _. Qed.
Canonical Structure coPsetD := DisjointSet _ _ coPset_disjoint_set_mixin.

(** Backwards compatibility for the union CMRA *)
Notation coPsetO := (setO coPsetU) (only parsing).
Notation coPsetR := (setR coPsetU) (only parsing).
Notation coPsetUR := (setUR coPsetU) (only parsing).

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

Notation coPset_disjO := (set_disjO coPsetD) (only parsing).
Notation coPset_disjR := (set_disjR coPsetD) (only parsing).
Notation coPset_disjUR := (set_disjUR coPsetD) (only parsing).

Notation coPset_disj_included := set_disj_included (only parsing).
Notation coPset_disj_valid_inv_l := set_disj_valid_inv_l (only parsing).
Notation coPset_disj_union := set_disj_union (only parsing).
Notation coPset_disj_valid_op := set_disj_valid_op (only parsing).
