From iris.program_logic Require Export weakestpre.
From iris.heap_lang Require Export lang.
From iris.proofmode Require Import tactics.
From iris.heap_lang Require Import proofmode notation.
From iris.algebra Require Import excl.
From iris.heap_lang.lib Require Import lock.
Set Default Proof Using "Type".

Definition newlock : val := λ: <>, ref #false.
Definition try_acquire : val := λ: "l", CAS "l" #false #true.
Definition acquire : val :=
  rec: "acquire" "l" := if: try_acquire "l" then #() else "acquire" "l".
Definition release : val := λ: "l", "l" <- #false.

(** The CMRA we need. *)
(* Not bundling heapG, as it may be shared with other users. *)
Class lockG Σ := LockG { lock_tokG :> inG Σ (exclR unitC) }.
Definition lockΣ : gFunctors := #[GFunctor (exclR unitC)].

Instance subG_lockΣ {Σ} : subG lockΣ Σ → lockG Σ.
Proof. solve_inG. Qed.

Section proof.
  Context `{!heapG Σ, !lockG Σ} (N : namespace).

  Definition lock_inv (γ : gname) (l : loc) (R : iProp Σ) : iProp Σ :=
    (∃ b : bool, l ↦ #b ∗ if b then True else own γ (Excl ()) ∗ R)%I.

  Definition is_lock (lk : val) (R : iProp Σ) : iProp Σ :=
    (∃ γ (l: loc), ⌜lk = #l⌝ ∧ meta l nroot γ ∧ inv N (lock_inv γ l R))%I.

  Definition locked (lk : val) : iProp Σ :=
    (∃ γ (l: loc), ⌜lk = #l⌝ ∧ meta l nroot γ ∧ own γ (Excl ()))%I.

  Lemma locked_exclusive lk : locked lk -∗ locked lk -∗ False.
  Proof.
    iDestruct 1 as (γ1 l1 ?) "[#Hm1 H1]".
    iDestruct 1 as (γ2 l2 ?) "[#Hm2 H2]"; simplify_eq/=.
    iDestruct (meta_agree with "Hm1 Hm2") as %<-.
    by iDestruct (own_valid_2 with "H1 H2") as %?.
  Qed.

  Global Instance lock_inv_ne γ lk : NonExpansive (lock_inv γ lk).
  Proof. solve_proper. Qed.
  Global Instance is_lock_ne lk : NonExpansive (is_lock lk).
  Proof. solve_proper. Qed.

  (** The main proofs. *)
  Global Instance is_lock_persistent lk R : Persistent (is_lock lk R).
  Proof. apply _. Qed.
  Global Instance locked_timeless lk : Timeless (locked lk).
  Proof. apply _. Qed.

  Lemma newlock_spec (R : iProp Σ):
    {{{ R }}} newlock #() {{{ lk, RET lk; is_lock lk R }}}.
  Proof.
    iIntros (Φ) "HR HΦ". rewrite -wp_fupd /newlock /=.
    wp_lam. wp_apply (wp_alloc with "[//]"); iIntros (l) "[Hl Hm]".
    iMod (own_alloc (Excl ())) as (γ) "Hγ"; first done.
    iMod (meta_set _ _ γ nroot with "Hm") as "#Hm"; first done.
    iMod (inv_alloc N _ (lock_inv γ l R) with "[-HΦ]") as "#?".
    { iIntros "!>". iExists false. by iFrame. }
    iModIntro. iApply "HΦ". iExists γ, l. eauto.
  Qed.

  Lemma try_acquire_spec lk R :
    {{{ is_lock lk R }}} try_acquire lk
    {{{ b, RET #b; if b is true then locked lk ∗ R else True }}}.
  Proof.
    iIntros (Φ) "#Hl HΦ". iDestruct "Hl" as (γ l ->) "#[Hm Hinv]".
    wp_rec. iInv N as ([]) "[Hl HR]".
    - wp_cas_fail. iModIntro. iSplitL "Hl"; first (iNext; iExists true; eauto).
      iApply ("HΦ" $! false). done.
    - wp_cas_suc. iDestruct "HR" as "[Hγ HR]".
      iModIntro. iSplitL "Hl"; first (iNext; iExists true; eauto).
      rewrite /locked. iApply ("HΦ" $! true with "[$HR Hγ]"); eauto.
  Qed.

  Lemma acquire_spec lk R :
    {{{ is_lock lk R }}} acquire lk {{{ RET #(); locked lk ∗ R }}}.
  Proof.
    iIntros (Φ) "#Hl HΦ". iLöb as "IH". wp_rec.
    wp_apply (try_acquire_spec with "Hl"). iIntros ([]).
    - iIntros "[Hlked HR]". wp_if. iApply "HΦ"; iFrame.
    - iIntros "_". wp_if. iApply ("IH" with "[HΦ]"). auto.
  Qed.

  Lemma release_spec lk R :
    {{{ is_lock lk R ∗ locked lk ∗ R }}} release lk {{{ RET #(); True }}}.
  Proof.
    iIntros (Φ) "(Hlock & Hlocked & HR) HΦ".
    iDestruct "Hlock" as (γ l ->) "#[Hm Hinv]".
    iDestruct "Hlocked" as (γ' l' ?) "[#Hm' Hlocked]"; simplify_eq/=.
    iDestruct (meta_agree with "Hm Hm'") as %<-.
    rewrite /release /=. wp_lam. iInv N as (b) "[Hl _]".
    wp_store. iSplitR "HΦ"; last by iApply "HΦ".
    iModIntro. iNext. iExists false. by iFrame.
  Qed.
End proof.

Typeclasses Opaque is_lock locked.

Canonical Structure spin_lock `{!heapG Σ, !lockG Σ} : lock Σ :=
  {| lock.locked_exclusive := locked_exclusive; lock.newlock_spec := newlock_spec;
     lock.acquire_spec := acquire_spec; lock.release_spec := release_spec |}.
