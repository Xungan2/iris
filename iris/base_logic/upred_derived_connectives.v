From iris.bi Require Export internal_eq plainly.
From iris.si_logic Require Import siprop.
From iris.base_logic Require Export upred.
From iris.bi Require Import notation.
From iris.prelude Require Import options.

Import uPred_primitive.
Import siProp_primitive.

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

(* Equivalently, this could be `∀ y, P n y`.  That's closer to the intuition
   of "embedding the step-indexed logic in Iris", but the two are equivalent
   because Iris is afine.  The following is easier to work with. *)
Definition uPred_plainly_def {M} (P : uPred M) : uPred M :=
  uPred_si_embed (uPred_si_emp_valid P).
Definition uPred_plainly_aux : seal (@uPred_plainly_def). Proof. by eexists. Qed.
Definition uPred_plainly := uPred_plainly_aux.(unseal).
Global Arguments uPred_plainly {M}.
Definition uPred_plainly_eq :
  @uPred_plainly = @uPred_plainly_def := uPred_plainly_aux.(seal_eq).

Section derived_primitive.
Context {M : ucmra}.
Implicit Types φ : Prop.
Implicit Types P Q : uPred M.
Implicit Types A : Type.

Local Definition unseal_eqs :=
  (uPred_pure_eq, uPred_internal_eq_eq, uPred_plainly_eq).
Ltac unseal :=
  rewrite !unseal_eqs /=.

Local Existing Instances uPred_primitive.entails_po entails_po.

(* Local Instance uPred_equiv_entails_proper :
  Proper (uPred_equiv ==> uPred_equiv ==> impl) (@uPred_entails M).
Proof.
  intros ?? []%uPred_primitive.equiv_entails ?? []%uPred_primitive.equiv_entails.
  intros ?. etrans; eauto. etrans; eauto.
Qed. *)

(* Local Instance uPred_equiv_entails_flip_proper' :
  Proper (uPred_equiv ==> uPred_equiv ==> flip impl) (@uPred_entails M).
Proof.
  intros ?? []%uPred_primitive.equiv_entails ?? []%uPred_primitive.equiv_entails.
  intros ?. etrans; eauto. etrans; eauto.
Qed. *)
Local Instance uPred_equiv_entails_flip_proper_1 :
  Proper (uPred_equiv ==> (=) ==> flip impl) (@uPred_entails M).
Proof.
  intros ?? []%uPred_primitive.equiv_entails ?? ->.
  intros ?. etrans; eauto.
Qed.
Local Instance uPred_equiv_entails_flip_proper_2 :
  Proper ((=) ==> uPred_equiv ==> flip impl) (@uPred_entails M).
Proof.
  intros ?? -> ?? []%uPred_primitive.equiv_entails.
  intros ?. etrans; eauto.
Qed.

Local Instance siProp_equiv_entails_flip_proper_1 :
  Proper (siProp_equiv ==> (=) ==> flip impl) (siProp_entails).
Proof.
  intros ?? []%equiv_entails ?? ->.
  intros ?. etrans; eauto.
Qed.

Local Instance siProp_equiv_entails_flip_proper_2 :
  Proper ((=) ==> siProp_equiv ==> flip impl) (siProp_entails).
Proof.
  intros ?? -> ?? []%equiv_entails.
  intros ?. etrans; eauto.
Qed.

(* Local Instance uPred_entails_proper :
  Proper (uPred_entails ==> flip uPred_entails ==> flip impl) (@uPred_entails M).
Proof.
  intros ?? ? ?? ? ?. etrans; eauto. etrans; eauto.
Qed. *)

Local Instance uPred_equiv_symm : Symmetric (@uPred_equiv M).
Proof. intros ?? []%uPred_primitive.equiv_entails. by apply uPred_primitive.equiv_entails. Qed.
Local Instance uPred_equiv_po : PreOrder (@uPred_equiv M).
Proof.
  constructor.
  - intros ?. by apply uPred_primitive.equiv_entails.
  - intros ??? []%uPred_primitive.equiv_entails []%uPred_primitive.equiv_entails.
    apply uPred_primitive.equiv_entails. split; by etrans.
Qed.
Local Instance uPred_equiv_equivalence : Equivalence (@uPred_equiv M) := _.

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

Lemma pure_ne n : Proper (iff ==> dist n) (@uPred_pure M).
Proof. intros φ1 φ2 Hφ. unseal. by apply embed_ne, pure_ne. Qed.

Lemma internal_eq_ne (A : ofe) :
  NonExpansive2 (@uPred_internal_eq M A).
Proof.
  intros n x x' Hx y y' Hy. unseal. by apply embed_ne, internal_eq_ne.
Qed.

Lemma plainly_ne : NonExpansive (@uPred_plainly M).
Proof. intros n P1 P2 HP. unseal. by apply embed_ne, emp_valid_ne. Qed.

Lemma pure_intro φ P : φ → P ⊢ ⌜φ⌝.
Proof. intros ?. unseal. by apply entails_embed_l, pure_intro. Qed.
Lemma pure_elim' φ P : (φ → True ⊢ P) → ⌜φ⌝ ⊢ P.
Proof.
  unseal. intros HP. apply entails_embed_r, pure_elim' => HΦ.
  by apply entails_emp_valid_inj, HP.
Qed.

Lemma pure_forall_2 {A} (φ : A → Prop) : (∀ x : A, ⌜φ x⌝) ⊢ ⌜∀ x : A, φ x⌝.
Proof.
  unseal. etrans; last apply embed_mono, pure_forall_2. by rewrite embed_forall.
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
Proof. unseal. apply embed_mono, equiv_entails, (@emp_valid_embed M). Qed.

Lemma plainly_forall_2 {A} (Ψ : A → uPred M) : (∀ a, ■ Ψ a) ⊢ (■ ∀ a, Ψ a).
Proof.
  unseal. rewrite embed_forall. apply embed_mono. by rewrite emp_valid_forall.
Qed.
Lemma plainly_exist_1 {A} (Ψ : A → uPred M) : (■ ∃ a, Ψ a) ⊢ (∃ a, ■ Ψ a).
Proof.
  unseal. rewrite embed_exist. apply embed_mono. by rewrite emp_valid_exist.
Qed.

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
Proof. unseal. split=> -[|[|n]] x /=; eauto. Qed.

Lemma later_false_em P : ▷ P ⊢ ▷ False ∨ (▷ False → P).
Proof.
  unseal; split=> -[|n] x ? /= HP; [by left|right].
  intros [|n'] x' ????; eauto using uPred_mono, cmra_included_includedN.
Qed.

Lemma later_plainly_1 P : ▷ ■ P ⊢ ■ ▷ P.
Proof. by unseal. Qed.
Lemma later_plainly_2 P : ■ ▷ P ⊢ ▷ ■ P.
Proof. by unseal. Qed.

(** Internal equality *)
Lemma internal_eq_refl {A : ofe} P (a : A) : P ⊢ (a ≡ a).
Proof. unseal. apply entails_embed_l, internal_eq_refl. Qed.
Lemma internal_eq_rewrite {A : ofe} a b (Ψ : A → uPred M) :
  NonExpansive Ψ → a ≡ b ⊢ Ψ a → Ψ b.
Proof. intros HΨ. unseal. apply entails_embed_r. split=> n x ?? n' x' ??? Ha. by apply HΨ with n a. Qed.

Lemma fun_ext {A} {B : A → ofe} (g1 g2 : discrete_fun B) :
  (∀ i, g1 i ≡ g2 i) ⊢ g1 ≡ g2.
Proof. unseal. rewrite embed_forall. apply embed_mono, fun_ext. Qed.
Lemma sig_eq {A : ofe} (P : A → Prop) (x y : sigO P) :
  proj1_sig x ≡ proj1_sig y ⊢ x ≡ y.
Proof. unseal. apply embed_mono, sig_eq. Qed.

Lemma later_eq_1 {A : ofe} (x y : A) : Next x ≡ Next y ⊢ ▷ (x ≡ y).
Proof. unseal. rewrite embed_later. apply embed_mono, later_eq_1. Qed.
Lemma later_eq_2 {A : ofe} (x y : A) : ▷ (x ≡ y) ⊢ Next x ≡ Next y.
Proof. unseal. rewrite embed_later. apply embed_mono, later_eq_2. Qed.

Lemma discrete_eq_1 {A : ofe} (a b : A) : Discrete a → a ≡ b ⊢ ⌜a ≡ b⌝.
Proof.
  unseal=> ?. by apply embed_mono, discrete_eq_1.
Qed.

(** This is really just a special case of an entailment
between two [siProp], but we do not have the infrastructure
to express the more general case. This temporary proof rule will
be replaced by the proper one eventually. *)
Lemma internal_eq_entails {A B : ofe} (a1 a2 : A) (b1 b2 : B) :
  (∀ n, a1 ≡{n}≡ a2 → b1 ≡{n}≡ b2) → a1 ≡ a2 ⊢ b1 ≡ b2.
Proof. unseal=>Hsi. split=>n x ?. apply Hsi. Qed.

Lemma bupd_plainly P : (|==> ■ P) ⊢ P.
Proof.
  unseal; split => n x Hnx /= Hng.
  destruct (Hng n ε) as [? [_ Hng']]; try rewrite right_id; auto.
  eapply uPred_mono; eauto using ucmra_unit_leastN.
Qed.

Lemma later_ownM a : ▷ uPred_ownM a ⊢ ∃ b, uPred_ownM b ∧ ▷ (a ≡ b).
Proof.
  unseal; split=> -[|n] x /= ? Hax; first by eauto using ucmra_unit_leastN.
  destruct Hax as [y ?].
  destruct (cmra_extend n x a y) as (a'&y'&Hx&?&?); auto using cmra_validN_S.
  exists a'. rewrite Hx. eauto using cmra_includedN_l.
Qed.

Lemma bupd_ownM_updateP x (Φ : M → Prop) :
  x ~~>: Φ → uPred_ownM x ⊢ |==> ∃ y, ⌜Φ y⌝ ∧ uPred_ownM y.
Proof.
  unseal=> Hup; split=> n x2 ? [x3 Hx] k yf ??.
  destruct (Hup k (Some (x3 ⋅ yf))) as (y&?&?); simpl in *.
  { rewrite /= assoc -(dist_le _ _ _ _ Hx); auto. }
  exists (y ⋅ x3); split; first by rewrite -assoc.
  exists y; eauto using cmra_includedN_l.
Qed.

Lemma cmra_valid_elim {A : cmra} (a : A) : ¬ ✓{0} a → ✓ a ⊢ False.
Proof. unseal=> Ha; split=> n x ??; apply Ha, cmra_validN_le with n; auto. Qed.
Lemma plainly_cmra_valid_1 {A : cmra} (a : A) : ✓ a ⊢ ■ ✓ a.
Proof. by unseal. Qed.

Lemma discrete_valid {A : cmra} `{!CmraDiscrete A} (a : A) : ✓ a ⊣⊢ ⌜✓ a⌝.
Proof. unseal; split=> n x _. by rewrite /= -cmra_discrete_valid_iff. Qed.

(** Consistency/soundness statement *)
(** The lemmas [pure_soundness] and [internal_eq_soundness] should become an
instance of [siProp] soundness in the future. *)
Lemma pure_soundness φ : (True ⊢ ⌜ φ ⌝) → φ.
Proof. unseal=> -[H]. by apply (H 0 ε); eauto using ucmra_unit_validN. Qed.

Lemma internal_eq_soundness {A : ofe} (x y : A) : (True ⊢ x ≡ y) → x ≡ y.
Proof.
  unseal=> -[H]. apply equiv_dist=> n.
  by apply (H n ε); eauto using ucmra_unit_validN.
Qed.

Lemma later_soundness P : (True ⊢ ▷ P) → (True ⊢ P).
Proof.
  unseal=> -[HP]; split=> n x Hx _.
  apply uPred_mono with n ε; eauto using ucmra_unit_leastN.
  by apply (HP (S n)); eauto using ucmra_unit_validN.
Qed.

End derived_primitive.
