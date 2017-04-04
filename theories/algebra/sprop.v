From iris.algebra Require Export ofe.
Set Default Proof Using "Type".

Record sProp : Type := SProp {
  sProp_holds :> nat → Prop;
  sProp_closed n1 n2 : sProp_holds n1 → n2 ≤ n1 → sProp_holds n2
}.
Add Printing Constructor sProp.

Section cofe.
Instance sProp_dist : Dist sProp := λ n P Q,
  ∀ n', n' ≤ n → P n' ↔ Q n'.

Instance sProp_equiv : Equiv sProp := λ P Q,
  ∀ n, P n ↔ Q n.

Definition sProp_ofe_mixin : OfeMixin sProp.
Proof.
  split.
  - intros x y; split=> Hxy n.
    + intros n' Hn'. apply Hxy.
    + by apply (Hxy n).
  - split.
    + by intros ???.
    + intros x y Hxy n' Hn'. symmetry. by apply Hxy.
    + intros x y z Hxy Hyz n' Hn'. by etrans; [apply Hxy|apply Hyz].
  - intros n x y Hxy n' Hn'. apply Hxy. lia.
Qed.
Canonical Structure sPropC := OfeT sProp sProp_ofe_mixin.

Program Definition sProp_compl : Compl sPropC := λ c,
  {| sProp_holds n := c n n |}.
Next Obligation.
  move =>/= c n1 n2 Hc Hn. by eapply (chain_cauchy c _ _  Hn), sProp_closed.
Qed.
Global Program Instance sProp_cofe : Cofe sPropC := {| compl := sProp_compl |}.
Next Obligation. intros n c n' Hn'. symmetry. by apply (chain_cauchy c). Qed.
End cofe.

Typeclasses Opaque sProp_dist sProp_equiv.

Definition sProp_entails (P Q : sProp) : Prop := ∀ n, P n → Q n.
Notation "P ⊢s Q" := (sProp_entails P Q)
  (at level 99, Q at level 200, right associativity) : C_scope.

Global Instance sProp_entails_po : PreOrder sProp_entails.
Proof.
  split.
  - by intros P n.
  - by intros P Q Q' HP HQ n ?; eapply HQ, HP.
Qed.
Global Instance sProp_entails_anti_sym : AntiSymm (equiv) sProp_entails.
Proof. intros P Q HPQ HQP. split; auto. Qed.

Lemma sProp_entails_lim (cP cQ : chain sPropC) :
  (∀ n, cP n ⊢s cQ n) → compl cP ⊢s compl cQ.
Proof. intros Hlim n HP. by apply (conv_compl n cQ), Hlim, (conv_compl n cP). Qed.

Lemma limit_preserving_sProp_entails `{Cofe A} (Φ Ψ : A → sProp) :
  NonExpansive Φ → NonExpansive Ψ → LimitPreserving (λ x, Φ x ⊢s Ψ x).
Proof. intros HΦ HΨ c Hc n Hn. by eapply HΨ, Hc, HΦ, Hn; rewrite ?conv_compl. Qed.
