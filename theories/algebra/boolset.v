From stdpp Require Export sets boolset.
From iris.algebra Require Export cmra sets.
Set Default Proof Using "Type".

(** Union CMRA for [boolset] (see [sets]). It doesn't seem possible,
without axioms, to show [##] decidable on [boolset], which is required
by the disjoint union CMRA's operation (see [set_disj_op]). *)

Section boolset.
  Context `{EqDecision A}.

  Lemma boolset_semi_set_mixin : SemiSet A (boolset A).
  Proof. apply _. Qed.
  Canonical Structure boolsetU := SemiSetT _ _ boolset_semi_set_mixin.
End boolset.
Arguments boolsetU _ {_} : assert.
