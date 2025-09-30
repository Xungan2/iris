(** This file defines various extensions to the base BI interface, via
typeclasses that BIs can optionally implement. *)

From iris.bi Require Export derived_connectives interface.
From iris.prelude Require Import options.

Class BiAffine `{SI : sidx} (PROP : bi) := absorbing_bi (Q : PROP) : Affine Q.
Global Hint Mode BiAffine - ! : typeclass_instances.
Global Existing Instance absorbing_bi | 0.

Class BiPositive `{SI : sidx} (PROP : bi) :=
  bi_positive (P Q : PROP) : <affine> (P ∗ Q) ⊢ <affine> P ∗ Q.
Global Hint Mode BiPositive - ! : typeclass_instances.

(** The class [BiLöb] is required for the [iLöb] tactic. However, for most BI
logics [BiLaterContractive] should be used, which gives an instance of [BiLöb]
automatically (see [derived_laws_later]). A direct instance of [BiLöb] is useful
when considering a BI logic with a discrete OFE, instead of an OFE that takes
step-indexing of the logic in account.

The internal/"strong" version of Löb [(▷ P → P) ⊢ P] is derivable from [BiLöb].
It is provided by the lemma [löb] in [derived_laws_later]. *)
Class BiLöb `{SI : sidx} (PROP : bi) :=
  löb_weak (P : PROP) : (▷ P ⊢ P) → (True ⊢ P).
Global Hint Mode BiLöb - ! : typeclass_instances.
Global Arguments löb_weak {SI _ _} _ _.

Class BiLaterContractive `{SI : sidx} (PROP : bi) :=
  #[global] later_contractive :: Contractive (bi_later (PROP:=PROP)).

(** The class [BiPersistentlyForall] states that universal quantification
commutes with the persistently modality. The reverse direction of the entailment
described by this type class is derivable, so it is not included. *)
Class BiPersistentlyForall `{SI : sidx} (PROP : bi) :=
  persistently_forall_2 : ∀ {A} (Ψ : A → PROP), (∀ a, <pers> (Ψ a)) ⊢ <pers> (∀ a, Ψ a).
Global Hint Mode BiPersistentlyForall - ! : typeclass_instances.

(** The class [BiPureForall] states that universal quantification commutes with
the embedding of pure propositions. The reverse direction of the entailment
described by this type class is derivable, so it is not included.

An instance of [BiPureForall] itself is derivable if we assume excluded middle
in Coq, see the lemma [bi_pure_forall_em] in [derived_laws]. *)
Class BiPureForall `{SI : sidx} (PROP : bi) :=
  pure_forall_2 : ∀ {A} (φ : A → Prop), (∀ a, ⌜ φ a ⌝) ⊢@{PROP} ⌜ ∀ a, φ a ⌝.
Global Hint Mode BiPureForall - ! : typeclass_instances.

(** The class [BiTimeless] provides operations on timeless predicates that work
for both finite and transfinite step-indexing. *)
Class BiTimeless `{SI : sidx} (PROP : bi) := {
  bi_timeless_later_sep_timeless (P Q : PROP) : Timeless P → Timeless Q → ▷ (P ∗ Q) ⊢ ▷ P ∗ ▷ Q;
  bi_timeless_later_exist_timeless {A} (Ψ : A → PROP) :
    (∀ x, Timeless (Ψ x)) → ▷ (∃ x, Ψ x) ⊢ ▷ False ∨ (∃ x, ▷ Ψ x);
}.
Global Hint Mode BiTimeless - ! : typeclass_instances.

(** The class [BiFinite] provides operations that ONLY work for finite step-indexing.
Transfinite step-indexing BIs do not satisfy these properties. *)
Class BiFinite `{SI : sidx} (PROP : bi) := {
  bi_finite_later_exist_false {A} (Φ : A → PROP) :
    (▷ ∃ a, Φ a) ⊢ ▷ False ∨ (∃ a, ▷ Φ a);
  bi_finite_later_sep_1 (P Q : PROP) : ▷ (P ∗ Q) ⊢ ▷ P ∗ ▷ Q;
}.
Global Hint Mode BiFinite - ! : typeclass_instances.

(** Hierarchy: BiFinite → BiTimeless *)
Global Instance bi_finite_bi_timeless `{SI : sidx} `{!BiFinite PROP}: BiTimeless PROP.
Proof.
  split.
  - intros P Q TP TQ. apply bi_finite_later_sep_1.
  - intros A Ψ HΨ. apply bi_finite_later_exist_false.
Qed.
