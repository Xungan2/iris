From stdpp Require Export sets coGset.
From iris.algebra Require Export cmra sets.
Set Default Proof Using "Type".

(** Union and disjoint union CMRAs for [coGset] (see [sets]). *)

Section coGset.
  Local Set Default Proof Using "Type*".
  Context `{Countable A, Infinite A}.

  Lemma coGset_semi_set_mixin : SemiSet A (coGset A).
  Proof. apply _. Qed.
  Canonical Structure coGsetU := SemiSetT _ _ coGset_semi_set_mixin.

  Lemma coGset_disjoint_set_mixin : DisjointSetMixin A (coGset A).
  Proof. split; apply _. Qed.
  Canonical Structure coGsetD := DisjointSet _ _ coGset_disjoint_set_mixin.
End coGset.
Arguments coGsetU _ {_ _ _} : assert.
Arguments coGsetD _ {_ _ _} : assert.
