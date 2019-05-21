From iris.heap_lang Require Export lifting notation.
From iris.base_logic.lib Require Export invariants.
Set Default Proof Using "Type".

Structure lock Σ `{!heapG Σ} := Lock {
  (* -- operations -- *)
  newlock : val;
  acquire : val;
  release : val;
  (* -- predicates -- *)
  is_lock (N: namespace) (lk: val) (R: iProp Σ) : iProp Σ;
  locked (lk: val) : iProp Σ;
  (* -- general properties -- *)
  is_lock_ne N lk : NonExpansive (is_lock N lk);
  is_lock_persistent N lk R : Persistent (is_lock N lk R);
  locked_timeless lk : Timeless (locked lk);
  locked_exclusive lk : locked lk -∗ locked lk -∗ False;
  (* -- operation specs -- *)
  newlock_spec N (R : iProp Σ) :
    {{{ R }}} newlock #() {{{ lk, RET lk; is_lock N lk R }}};
  acquire_spec N lk R :
    {{{ is_lock N lk R }}} acquire lk {{{ RET #(); locked lk ∗ R }}};
  release_spec N lk R :
    {{{ is_lock N lk R ∗ locked lk ∗ R }}} release lk {{{ RET #(); True }}}
}.

Arguments newlock {_ _} _.
Arguments acquire {_ _} _.
Arguments release {_ _} _.
Arguments is_lock {_ _} _ _ _ _.
Arguments locked {_ _} _ _.

Existing Instances is_lock_ne is_lock_persistent locked_timeless.

Instance is_lock_proper Σ `{!heapG Σ} (L: lock Σ) N lk:
  Proper ((≡) ==> (≡)) (is_lock L N lk) := ne_proper _.
