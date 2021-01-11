From iris.algebra Require Import ofe.
From iris.base_logic.lib Require Import iprop.
From iris.prelude Require Import options.

Section contractive.
  Context {Σ : gFunctors}.

  Definition one_later (R : iProp Σ) : iProp Σ :=
    ▷ R.

  Definition two_later (R : iProp Σ) : iProp Σ :=
    ▷ ▷ R.

  Global Instance one_later_contractive : Contractive one_later.
  Proof. solve_contractive. Qed.

  Global Instance two_later_contractive : Contractive two_later.
  Proof. solve_contractive. Qed.
End contractive.
