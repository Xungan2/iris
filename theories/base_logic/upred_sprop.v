From iris.algebra Require Export cmra sprop.
From iris.base_logic Require Export upred.
Set Default Proof Using "Type".

Definition uPred_sPropC (M : ucmraT) : ofeT :=
  sigC (λ P : M -n> sPropC,
          (∀ x1 x2 n, x1 ≼{n} x2 → P x1 n → P x2 n) ∧
          (∀ x n, (∀ n', n' ≤ n → ✓{n'} x → P x n') → P x n)).

Instance uPred_sPropC_cofe M : Cofe (uPred_sPropC M).
Proof.
   eapply @sig_cofe, limit_preserving_and.
  - intros c Hc x1 x2 n Hx Hn. by eapply (conv_compl _ c), Hc.
  - intros c Hc x n Hn. specialize (Hc n x n).
    apply (conv_compl n c), Hc=>// ???. apply (conv_compl _ c); auto.
Qed.

Program Definition uPred_of_sProp {M : ucmraT} (P : uPred_sPropC M) : uPred M :=
  {| uPred_holds n x := `P x n |}.
Next Obligation. move=>/= M P /= n x1 x2 H Hx. by eapply (proj2_sig P) in Hx. Qed.
Next Obligation. move=>/= M P n1 n2 x ? Hn ?. by eapply sProp_closed. Qed.

Instance uPred_of_sProp_proper M : Proper (equiv ==> equiv) (@uPred_of_sProp M).
Proof. intros x y Hxy. constructor=>n' z Hv. by apply Hxy. Qed.
Instance uPred_of_sProp_ne M : NonExpansive (@uPred_of_sProp M).
Proof. intros n x y Hxy. constructor=>n' z Hn' Hv. by apply Hxy. Qed.

Program Definition uPred_to_sProp {M} (P : uPred M) : uPred_sPropC M :=
  λne x, {| sProp_holds n := ∀ n', n' ≤ n → ✓{n'}x → P n' x |}.
Next Obligation. move=>/= M P x n1 n2 HP Hn n' Hn' Hv. apply HP; last done. lia. Qed.
Next Obligation.
  move=> M P n x1 x2 Hx n' Hn' /=. split=>H n'' Hn'' Hv.
  - eapply uPred_mono.
    { apply H; first done. eapply cmra_validN_ne, Hv. eapply dist_le. done. lia. }
    exists ∅. rewrite right_id. eapply dist_le. done. lia.
  - eapply uPred_mono.
    { apply H; first done. eapply cmra_validN_ne, Hv. eapply dist_le. done. lia. }
    exists ∅. rewrite right_id. eapply dist_le. done. lia.
Qed.
Next Obligation.
  move=> M P /=. split; last by eauto.
  move=> x1 x2 n Hx /= H n' Hn' Hv.
  eapply uPred_mono, cmra_includedN_le, Hn'; last apply Hx.
  by eapply H, cmra_validN_includedN, cmra_includedN_le.
Qed.

Instance uPred_to_sProp_proper M : Proper (equiv ==> equiv) (@uPred_to_sProp M).
Proof. by move=>x y Hxy z n /=; split=>H n' Hn' Hv; apply Hxy, H. Qed.
Instance uPred_to_sProp_ne M : NonExpansive (@uPred_to_sProp M).
Proof. by move=>n x y Hxy z n' Hn' /=; split=>H n'' Hn'' Hv; apply Hxy, H=>//; lia. Qed.

Lemma uPred_of_to_sProp M (P : uPred M) :
  uPred_of_sProp (uPred_to_sProp P) ≡ P.
Proof.
  constructor=>n x Hv; split=>H.
  - by apply H.
  - intros n' Hn' ?. by eapply uPred_closed.
Qed.

Lemma uPred_to_of_sProp M (P : uPred_sPropC M) :
  uPred_to_sProp (uPred_of_sProp P) ≡ P.
Proof.
  move=>x n /=. unfold uPred_holds=>/=; split.
  - apply (proj2_sig P).
  - intros. by eapply sProp_closed.
Qed.
