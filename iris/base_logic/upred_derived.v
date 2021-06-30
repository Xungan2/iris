From iris.si_logic Require Import siprop.
From iris.base_logic Require Export upred.
From iris.bi Require Import notation.
From iris.prelude Require Import options.

Import uPred_primitive.

(* Derived connectives for uPred from siProp. *)
Definition uPred_pure_def {M} (φ : Prop) : uPred M :=
  uPred_si_embed (siProp_pure φ).
Definition uPred_pure_aux : seal (@uPred_pure_def). Proof. by eexists. Qed.
Definition uPred_pure := uPred_pure_aux.(unseal).
Global Arguments uPred_pure {M}.
Definition uPred_pure_eq :
  @uPred_pure = @uPred_pure_def := uPred_pure_aux.(seal_eq).

Definition uPred_internal_eq_def {M} {A : ofe} (a1 a2 : A) : uPred M :=
  uPred_si_embed (siProp_internal_eq a1 a2).
Definition uPred_internal_eq_aux : seal (@uPred_internal_eq_def). Proof. by eexists. Qed.
Definition uPred_internal_eq := uPred_internal_eq_aux.(unseal).
Global Arguments uPred_internal_eq {M A}.
Definition uPred_internal_eq_eq:
  @uPred_internal_eq = @uPred_internal_eq_def := uPred_internal_eq_aux.(seal_eq).

Definition uPred_plainly_def {M} (P : uPred M) : uPred M :=
  uPred_si_embed (uPred_si_emp_valid P).
Definition uPred_plainly_aux : seal (@uPred_plainly_def). Proof. by eexists. Qed.
Definition uPred_plainly := uPred_plainly_aux.(unseal).
Global Arguments uPred_plainly {M}.
Definition uPred_plainly_eq :
  @uPred_plainly = @uPred_plainly_def := uPred_plainly_aux.(seal_eq).

Definition uPred_cmra_valid_def {M} {A : cmra} (a : A) : uPred M :=
  uPred_si_embed (siProp_cmra_valid a).
Definition uPred_cmra_valid_aux : seal (@uPred_cmra_valid_def). Proof. by eexists. Qed.
Definition uPred_cmra_valid := uPred_cmra_valid_aux.(unseal).
Global Arguments uPred_cmra_valid {M A}.
Definition uPred_cmra_valid_eq :
  @uPred_cmra_valid = @uPred_cmra_valid_def := uPred_cmra_valid_aux.(seal_eq).

(** Global uPred-specific Notation *)
Notation "✓ x" := (uPred_cmra_valid x) (at level 20) : bi_scope.

Module uPred_derived.

Local Definition unseal_eqs :=
  (uPred_pure_eq, uPred_internal_eq_eq, uPred_plainly_eq, uPred_cmra_valid_eq).
Local Ltac unseal :=
  rewrite !unseal_eqs /=.

Section derived_primitive.
Context {M : ucmra}.
Implicit Types φ : Prop.
Implicit Types P Q : uPred M.
Implicit Types A : Type.

Local Existing Instances entails_po siProp_primitive.entails_po.
Local Existing Instances embed_mono embed_proper emp_valid_mono emp_valid_proper.

Local Instance uPred_equiv_entails_flip_proper_1 :
  Proper (uPred_equiv ==> (=) ==> flip impl) (@uPred_entails M).
Proof. intros ?? []%equiv_entails ?? -> ?. etrans; eauto. Qed.
Local Instance uPred_equiv_entails_flip_proper_2 x :
  Proper (uPred_equiv ==> flip impl) (@uPred_entails M x).
Proof. intros ?? []%equiv_entails ?. etrans; eauto. Qed.

Local Instance siProp_equiv_entails_flip_proper_1 :
  Proper (siProp_equiv ==> (=) ==> flip impl) (siProp_entails).
Proof. intros ?? []%siProp_primitive.equiv_entails ?? -> ?. etrans; eauto. Qed.
Local Instance siProp_equiv_entails_flip_proper_2 x :
  Proper (siProp_equiv ==> flip impl) (siProp_entails x).
Proof. intros ?? []%siProp_primitive.equiv_entails ?. etrans; eauto. Qed.

Notation "'True'" := (uPred_pure True) : bi_scope.
Notation "'False'" := (uPred_pure False) : bi_scope.
Notation "'⌜' φ '⌝'" := (uPred_pure φ%type%stdpp) : bi_scope.
Notation "■ P" := (uPred_plainly P) : bi_scope.
Notation "x ≡ y" := (uPred_internal_eq x y) : bi_scope.

Notation "P ⊢ Q" := (@uPred_entails M P%I Q%I) : stdpp_scope.
Notation "(⊢)" := (@uPred_entails M) (only parsing) : stdpp_scope.
Notation "P ⊣⊢ Q" := (@uPred_equiv M P%I Q%I) : stdpp_scope.
Notation "(⊣⊢)" := (@uPred_equiv M) (only parsing) : stdpp_scope.

Infix "∧" := uPred_and : bi_scope.
Infix "∨" := uPred_or : bi_scope.
Infix "→" := uPred_impl : bi_scope.
Notation "∀ x .. y , P" :=
  (uPred_forall (λ x, .. (uPred_forall (λ y, P)) ..)) : bi_scope.
Notation "∃ x .. y , P" :=
  (uPred_exist (λ x, .. (uPred_exist (λ y, P)) ..)) : bi_scope.
Infix "∗" := uPred_sep : bi_scope.
Infix "-∗" := uPred_wand : bi_scope. 
Notation "□ P" := (uPred_persistently P) : bi_scope.
Notation "▷ P" := (uPred_later P) : bi_scope.
Notation "|==> P" := (uPred_bupd P) : bi_scope.

(* Non-expansiveness *)
Lemma pure_ne n : Proper (iff ==> dist n) (@uPred_pure M).
Proof. intros φ1 φ2 Hφ. unseal. by apply embed_ne, siProp_primitive.pure_ne. Qed.

Lemma internal_eq_ne (A : ofe) :
  NonExpansive2 (@uPred_internal_eq M A).
Proof.
  intros n x x' Hx y y' Hy. unseal. by apply embed_ne, siProp_primitive.internal_eq_ne.
Qed.

Lemma plainly_ne : NonExpansive (@uPred_plainly M).
Proof. intros n P1 P2 HP. unseal. by apply embed_ne, emp_valid_ne. Qed.

Lemma cmra_valid_ne {A : cmra} :
  NonExpansive (@uPred_cmra_valid M A).
Proof. unseal => ????. by apply embed_ne, siProp_primitive.cmra_valid_ne. Qed.


(* Introductions and eliminations, derived from siProp and embedding *)
Lemma pure_intro φ P : φ → P ⊢ ⌜φ⌝.
Proof. intros ?. unseal. by apply entails_embed_l, siProp_primitive.pure_intro. Qed.
Lemma pure_elim' φ P : (φ → True ⊢ P) → ⌜φ⌝ ⊢ P.
Proof.
  unseal. intros HP. apply entails_embed_r, siProp_primitive.pure_elim' => HΦ.
  by apply entails_emp_valid_inj, HP.
Qed.

Lemma pure_forall_2 {A} (φ : A → Prop) : (∀ x : A, ⌜φ x⌝) ⊢ ⌜∀ x : A, φ x⌝.
Proof.
  unseal. rewrite embed_forall. by apply embed_mono, siProp_primitive.pure_forall_2.
Qed.

Lemma True_sep_1 P : P ⊢ True ∗ P.
Proof. unseal. apply embed_sep_1. Qed.
Lemma True_sep_2 P : True ∗ P ⊢ P.
Proof. unseal. apply embed_sep_2. Qed.

(** Plainly *)
Lemma plainly_mono P Q : (P ⊢ Q) → ■ P ⊢ ■ Q.
Proof. intros. unseal. by apply embed_mono, emp_valid_mono. Qed.
Lemma plainly_elim_persistently P : ■ P ⊢ □ P.
Proof.
  unseal. etrans; [|apply persistently_mono, embed_emp_valid].
  by rewrite embed_persistently.
Qed.
Lemma plainly_idemp_2 P : ■ P ⊢ ■ ■ P.
Proof. unseal. apply embed_mono, siProp_primitive.equiv_entails, (@emp_valid_embed M). Qed.

Lemma plainly_forall_2 {A} (Ψ : A → uPred M) : (∀ a, ■ Ψ a) ⊢ (■ ∀ a, Ψ a).
Proof. unseal. by rewrite embed_forall emp_valid_forall. Qed.
Lemma plainly_exist_1 {A} (Ψ : A → uPred M) : (■ ∃ a, Ψ a) ⊢ (∃ a, ■ Ψ a).
Proof. unseal. by rewrite embed_exist emp_valid_exist. Qed.

Lemma prop_ext_2 P Q : ■ ((P -∗ Q) ∧ (Q -∗ P)) ⊢ P ≡ Q.
Proof.
  unseal. apply embed_mono. rewrite emp_valid_and. apply emp_valid_siProp_internal_eq.
Qed.

(* The following two laws are very similar, and indeed they hold not just for □
   and ■, but for any modality defined as `M P n x := ∀ y, R x y → P n y`. *)
Lemma persistently_impl_plainly P Q : (■ P → □ Q) ⊢ □ (■ P → Q).
Proof. unseal. by apply persistently_impl_embed. Qed.

Lemma plainly_impl_plainly P Q : (■ P → ■ Q) ⊢ ■ (■ P → Q).
Proof. unseal. rewrite embed_impl. by apply embed_mono, emp_valid_impl_embed_l. Qed.

Lemma later_exist_false {A} (Φ : A → uPred M) :
  (▷ ∃ a, Φ a) ⊢ ▷ False ∨ (∃ a, ▷ Φ a).
Proof. unseal. apply later_exist_false. Qed.

Lemma later_false_em P : ▷ P ⊢ ▷ False ∨ (▷ False → P).
Proof. unseal. apply later_false_em. Qed.

Lemma later_plainly_1 P : ▷ ■ P ⊢ ■ ▷ P.
Proof. unseal. by rewrite embed_later -emp_valid_later. Qed.
Lemma later_plainly_2 P : ■ ▷ P ⊢ ▷ ■ P.
Proof. unseal. by rewrite embed_later -emp_valid_later. Qed.

(** Internal equality *)
Lemma internal_eq_refl {A : ofe} P (a : A) : P ⊢ (a ≡ a).
Proof. unseal. apply entails_embed_l, siProp_primitive.internal_eq_refl. Qed.
Lemma internal_eq_rewrite {A : ofe} a b (Ψ : A → uPred M) :
  NonExpansive Ψ → a ≡ b ⊢ Ψ a → Ψ b.
Proof. unseal. by apply internal_eq_rewrite. Qed.

Lemma fun_ext {A} {B : A → ofe} (g1 g2 : discrete_fun B) :
  (∀ i, g1 i ≡ g2 i) ⊢ g1 ≡ g2.
Proof. unseal. rewrite embed_forall. apply embed_mono, siProp_primitive.fun_ext. Qed.
Lemma sig_eq {A : ofe} (P : A → Prop) (x y : sigO P) :
  proj1_sig x ≡ proj1_sig y ⊢ x ≡ y.
Proof. unseal. apply embed_mono, siProp_primitive.sig_eq. Qed.

Lemma later_eq_1 {A : ofe} (x y : A) : Next x ≡ Next y ⊢ ▷ (x ≡ y).
Proof. unseal. rewrite embed_later. apply embed_mono, siProp_primitive.later_eq_1. Qed.
Lemma later_eq_2 {A : ofe} (x y : A) : ▷ (x ≡ y) ⊢ Next x ≡ Next y.
Proof. unseal. rewrite embed_later. apply embed_mono, siProp_primitive.later_eq_2. Qed.

Lemma discrete_eq_1 {A : ofe} (a b : A) : Discrete a → a ≡ b ⊢ ⌜a ≡ b⌝.
Proof. unseal=> ?. by apply embed_mono, siProp_primitive.discrete_eq_1. Qed.

(** This is really just a special case of an entailment
between two [siProp], but we do not have the infrastructure
to express the more general case. This temporary proof rule will
be replaced by the proper one eventually. *)
Lemma internal_eq_entails {A B : ofe} (a1 a2 : A) (b1 b2 : B) :
  (∀ n, a1 ≡{n}≡ a2 → b1 ≡{n}≡ b2) → a1 ≡ a2 ⊢ b1 ≡ b2.
Proof. unseal=>Hsi. by apply embed_mono, siProp_primitive.internal_eq_entails. Qed.

Lemma bupd_plainly P : (|==> ■ P) ⊢ P.
Proof. unseal. rewrite embed_bupd. apply embed_emp_valid. Qed.

Lemma later_ownM a : ▷ uPred_ownM a ⊢ ∃ b, uPred_ownM b ∧ ▷ (a ≡ b).
Proof. unseal. apply later_ownM. Qed.

Lemma bupd_ownM_updateP x (Φ : M → Prop) :
  x ~~>: Φ → uPred_ownM x ⊢ |==> ∃ y, ⌜Φ y⌝ ∧ uPred_ownM y.
Proof. unseal. apply bupd_ownM_updateP. Qed.

(* Validity *)
Lemma ownM_valid (a : M) : uPred_ownM a ⊢ ✓ a.
Proof. unseal. apply ownM_valid. Qed.
Lemma cmra_valid_intro {A : cmra} P (a : A) : ✓ a → P ⊢ (✓ a).
Proof. unseal=> ?. by apply entails_embed_l, siProp_primitive.cmra_valid_intro. Qed.
Lemma cmra_valid_elim {A : cmra} (a : A) : ¬ ✓{0} a → ✓ a ⊢ False.
Proof. unseal=> Ha. by apply embed_mono, siProp_primitive.cmra_valid_elim. Qed.
Lemma plainly_cmra_valid_1 {A : cmra} (a : A) : ✓ a ⊢ ■ ✓ a.
Proof. unseal. apply embed_mono. by rewrite emp_valid_embed. Qed.
Lemma cmra_valid_weaken {A : cmra} (a b : A) : ✓ (a ⋅ b) ⊢ ✓ a.
Proof. unseal. apply embed_mono, siProp_primitive.cmra_valid_weaken. Qed.

Lemma discrete_valid {A : cmra} `{!CmraDiscrete A} (a : A) : ✓ a ⊣⊢ ⌜✓ a⌝.
Proof. unseal. apply embed_proper, siProp_primitive.discrete_valid. Qed.

(** This is really just a special case of an entailment
between two [siProp], but we do not have the infrastructure
to express the more general case. This temporary proof rule will
be replaced by the proper one eventually. *)
Lemma valid_entails {A B : cmra} (a : A) (b : B) :
  (∀ n, ✓{n} a → ✓{n} b) → ✓ a ⊢ ✓ b.
Proof. unseal=> Hval. by apply embed_mono, siProp_primitive.valid_entails. Qed.

(** Consistency/soundness statement *)
(** The lemmas [pure_soundness] and [internal_eq_soundness] should become an
instance of [siProp] soundness in the future. *)
Lemma pure_soundness φ : (True ⊢ ⌜ φ ⌝) → φ.
Proof. unseal. by intros ?%entails_embed_inj%siProp_primitive.pure_soundness. Qed.

Lemma internal_eq_soundness {A : ofe} (x y : A) : (True ⊢ x ≡ y) → x ≡ y.
Proof. unseal. by intros ?%entails_embed_inj%siProp_primitive.internal_eq_soundness. Qed.

Lemma later_soundness P : (True ⊢ ▷ P) → (True ⊢ P).
Proof.
  unseal. intros HP%entails_emp_valid_inj.
  apply entails_embed_r, siProp_primitive.later_soundness. by rewrite -emp_valid_later.
Qed.

End derived_primitive.
End uPred_derived.
