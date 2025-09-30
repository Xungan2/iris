From iris.prelude Require Export options prelude.
From iris.algebra Require Export ofe cmra.


Section ofe_lemmas.
  Context `{SI: sidx} {A: ofe}.

  Lemma dist_mono' (α β: SI) (x y : A) : x ≡{α}≡ y → (β ≤ α)%sidx → x ≡{β}≡ y.
  Proof.
    intros H [Hβ | ->]%SIdx.le_lteq; [|assumption].
    apply (dist_le α β x y H).
    apply SIdx.le_lteq. left. assumption.
  Qed.

End ofe_lemmas.
