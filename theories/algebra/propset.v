From stdpp Require Export sets propset.
From iris.algebra Require Export cmra sets.
Set Default Proof Using "Type".

(** Union CMRA for [propset] (see [sets]). *)

Lemma propset_semi_set_mixin {A} : SemiSet A (propset A).
Proof. apply _. Qed.
Canonical Structure propsetU A := SemiSetT A _ propset_semi_set_mixin.
