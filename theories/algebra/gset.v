From stdpp Require Export sets gmap mapset.
From iris.algebra Require Export cmra sets.
Set Default Proof Using "Type".

(** Union and disjoint union CMRAs for [gset] (see [sets]). *)

Section gset.
  Context `{Countable K}.

  Lemma gset_semi_set_mixin : SemiSet K (gset K).
  Proof. apply _. Qed.
  Canonical Structure gsetU := SemiSetT _ _ gset_semi_set_mixin.

  Lemma gset_disjoint_set_mixin : DisjointSetMixin K (gset K).
  Proof. split; apply _. Qed.
  Canonical Structure gsetD := DisjointSet _ _ gset_disjoint_set_mixin.

  Lemma gset_fresh_set_mixin `{Infinite K} : FreshSetMixin K (gset K).
  Proof. split. exact is_fresh. Qed.
  Canonical Structure gsetDF `{Infinite K} :=
    FreshSet _ _ gset_disjoint_set_mixin gset_fresh_set_mixin.
End gset.

Arguments gsetU _ {_ _} : assert.
Arguments gsetD _ {_ _} : assert.
Arguments gsetDF _ {_ _ _} : assert.

(** Backwards compatibility for the union CMRA *)
Notation gsetO K := (setO (gsetU K)) (only parsing).
Notation gsetR K := (setR (gsetU K)) (only parsing).
Notation gsetUR K := (setUR (gsetU K)) (only parsing).

Notation gset_op_union := set_op_union (only parsing).
Notation gset_core_self := set_core_self (only parsing).
Notation gset_included := set_included (only parsing).
Notation gset_opM := set_opM (only parsing).
Notation gset_update := set_update (only parsing).
Notation gset_local_update := set_local_update (only parsing).

(** Backwards compatibility for the disjoint union CMRA *)
Notation gset_disj K := (set_disj (gset K)) (only parsing).
Notation GSet X := (SetDisj X) (only parsing).
Notation GSetBot := SetDisjBot (only parsing).

Notation gset_disjO K := (set_disjO (gsetD K)) (only parsing).
Notation gset_disjR K := (set_disjR (gsetD K)) (only parsing).
Notation gset_disjUR K := (set_disjUR (gsetD K)) (only parsing).

Notation gset_disj_included := set_disj_included (only parsing).
Notation gset_disj_valid_inv_l := set_disj_valid_inv_l (only parsing).
Notation gset_disj_union := set_disj_union (only parsing).
Notation gset_disj_valid_op := set_disj_valid_op (only parsing).
Notation gset_disj_alloc_updateP_strong :=
  set_disj_alloc_updateP_strong (only parsing).
Notation gset_disj_alloc_updateP_strong' :=
  set_disj_alloc_updateP_strong' (only parsing).
Notation gset_disj_alloc_empty_updateP_strong :=
  set_disj_alloc_empty_updateP_strong (only parsing).
Notation gset_disj_alloc_empty_updateP_strong' :=
  set_disj_alloc_empty_updateP_strong' (only parsing).
Notation gset_disj_dealloc_local_update :=
  set_disj_dealloc_local_update (only parsing).
Notation gset_disj_dealloc_empty_local_update :=
  set_disj_dealloc_empty_local_update (only parsing).
Notation gset_disj_dealloc_op_local_update :=
  set_disj_dealloc_op_local_update (only parsing).
Notation gset_disj_alloc_op_local_update :=
  set_disj_alloc_op_local_update (only parsing).
Notation gset_disj_alloc_local_update :=
  set_disj_alloc_local_update (only parsing).
Notation gset_disj_alloc_empty_local_update :=
  set_disj_alloc_empty_local_update (only parsing).
Notation gset_disj_alloc_updateP := set_disj_alloc_updateP (only parsing).
Notation gset_disj_alloc_updateP' := set_disj_alloc_updateP' (only parsing).
Notation gset_disj_alloc_empty_updateP :=
  set_disj_alloc_empty_updateP (only parsing).
Notation gset_disj_alloc_empty_updateP' :=
  set_disj_alloc_empty_updateP' (only parsing).
