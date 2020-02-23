From stdpp Require Export sets hashset.
From iris.algebra Require Export cmra sets.
Set Default Proof Using "Type".

(** Union CMRA for [hashset] (see [sets]). *)

(** TODO: [hashset] could presumably satisfy [DisjointSetMixin] and
[FreshSetMixin]. *)
Section hashset.
  Context `{EqDecision A} (hash : A → Z).

  Lemma hashset_semi_set_mixin : SemiSet A (hashset hash).
  Proof. apply _. Qed.
  Canonical Structure hashsetU := SemiSetT _ _ hashset_semi_set_mixin.
End hashset.
Arguments hashsetU {_ _} _ : assert.
