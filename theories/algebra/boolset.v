From stdpp Require Export sets boolset.
From iris.algebra Require Export cmra sets.
Set Default Proof Using "Type".

(** Union CMRA for [boolset] (see [sets]). *)

Section boolset.
  Context `{EqDecision A}.

  Lemma boolset_semi_set_mixin : SemiSet A (boolset A).
  Proof. apply _. Qed.
  Canonical Structure boolsetU := SemiSetT _ _ boolset_semi_set_mixin.
End boolset.
Arguments boolsetU _ {_} : assert.
