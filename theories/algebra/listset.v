From stdpp Require Export sets listset.
From iris.algebra Require Export cmra sets.
Set Default Proof Using "Type".

(** Union CMRA for [listset] (see [sets]). *)

Lemma listset_semi_set_mixin {A} : SemiSet A (listset A).
Proof. apply _. Qed.
Canonical Structure listsetU A := SemiSetT A _ listset_semi_set_mixin.
