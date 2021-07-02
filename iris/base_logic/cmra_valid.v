From iris.algebra Require Import cmra.
From iris.si_logic Require Export bi siprop.
From iris.prelude Require Import options.

Definition bi_cmra_valid_def
  {PROP : bi} `{BiEmbed siPropI PROP} {A : cmra} (a : A) : PROP :=
  embed (siProp_cmra_valid a).
Definition bi_cmra_valid_aux : seal (@bi_cmra_valid_def). Proof. by eexists. Qed.
Definition bi_cmra_valid := bi_cmra_valid_aux.(unseal).
Global Arguments bi_cmra_valid {PROP _ A}.
Definition bi_cmra_valid_eq :
  @bi_cmra_valid = @bi_cmra_valid_def := bi_cmra_valid_aux.(seal_eq).

(** Global Notation *)
Notation "✓ x" := (bi_cmra_valid x) (at level 20) : bi_scope.

Module bi_cmra_valid.
Ltac unseal :=
  rewrite !bi_cmra_valid_eq /=.
End bi_cmra_valid.

Section valid_props.
Context {PROP : bi} `{BiEmbed siPropI PROP} {A : cmra}.
Implicit Types (P : PROP) (a : A).

Import bi_cmra_valid.

Global Instance cmra_valid_ne :
  NonExpansive (@bi_cmra_valid _ _ A).
Proof. unseal => ????. by apply embed_ne, siProp_primitive.cmra_valid_ne. Qed.

Global Instance cmra_valid_proper :
  Proper ((≡) ==> (⊣⊢)) (@bi_cmra_valid _ _ A) := ne_proper _.

Lemma cmra_valid_intro P a : ✓ a → P ⊢ (✓ a).
Proof.
  unseal => Ha.
  rewrite /bi_cmra_valid_def -(siProp_primitive.cmra_valid_intro True%I) //.
  rewrite embed_pure. apply bi.True_intro.
Qed.
Lemma cmra_valid_elim (a : A) : ¬ ✓{0} a → ✓ a ⊢ False.
Proof.
  unseal=> ?. by rewrite /bi_cmra_valid_def siProp_primitive.cmra_valid_elim // embed_pure.
Qed.

Lemma cmra_valid_weaken (a b : A) : ✓ (a ⋅ b) ⊢ ✓ a.
Proof. unseal. apply embed_mono, siProp_primitive.cmra_valid_weaken. Qed.

Lemma discrete_valid `{!CmraDiscrete A} (a : A) : ✓ a ⊣⊢ ⌜✓ a⌝.
Proof.
  unseal. by rewrite /bi_cmra_valid_def siProp_primitive.discrete_valid embed_pure.
Qed.

Lemma valid_entails {B : cmra} (a : A) (b : B) :
  ((✓ a)%SI ⊢@{siPropI} (✓ b)%SI) → ✓ a ⊢ ✓ b.
Proof. intros Hval. unseal. by apply embed_mono. Qed.

End valid_props.
