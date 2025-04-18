From iris.bi.lib Require Import fractional.
From iris.proofmode Require Import proofmode.
From iris.base_logic.lib Require Export invariants cancelable_invariants.
From iris.program_logic Require Export atomic.
From iris.heap_lang Require Import proofmode notation atomic_heap par.
From iris.prelude Require Import options.
From iris.algebra Require Import excl_auth frac_auth numbers.

(** Show that implementing fetch-and-add on top of CAS preserves logical
atomicity. *)

(** First: logically atomic increment directly on top of the physical heap. *)

Section increment_physical.
  Context `{!heapGS Σ}.

  Definition incr_phy : val :=
    rec: "incr" "l" :=
       let: "oldv" := !"l" in
       if: CAS "l" "oldv" ("oldv" + #1)
         then "oldv" (* return old value if success *)
         else "incr" "l".

  Lemma incr_phy_spec (l: loc) :
    ⊢ <<{ ∀∀ (v : Z), l ↦ #v }>> incr_phy #l @ ∅ <<{ l ↦ #(v + 1) | RET #v }>>.
  Proof.
    iIntros (Φ) "AU". iLöb as "IH". wp_lam.
    (* [iMod] knows how to eliminate [AU] assertions. They are mask-changing
    though so we first need to bind to make sure we have an atomic expression.
    Out of the [AU], we then get the atomic precondition as well as the
    closing updates. There's two closing updates, one to "abort" the update
    and one to "commit"; in this case, we only need the "abort". *)
    wp_bind (!_)%E. iMod "AU" as (v) "[Hl [Hclose _]]".
    wp_load. iMod ("Hclose" with "Hl") as "AU".
    iModIntro. wp_pures.
    (* As above, but this time we need both the "abort" and "commit" updates. *)
    wp_bind (CmpXchg _ _ _)%E. iMod "AU" as (w) "[Hl Hclose]".
    destruct (decide (#v = #w)) as [[= ->]|Hx].
    - wp_cmpxchg_suc. iDestruct "Hclose" as "[_ Hclose]". iMod ("Hclose" with "Hl") as "HΦ".
      iModIntro. wp_pures. done.
    - wp_cmpxchg_fail. iDestruct "Hclose" as "[Hclose _]". iMod ("Hclose" with "Hl") as "AU".
      iModIntro. wp_pures. iApply "IH". done.
  Qed.
End increment_physical.

(** Next: logically atomic increment on top of an arbitrary logically atomic heap *)

Section increment.
  Context `{!atomic_heap}.

  Import atomic_heap.notation.

  Definition incr : val :=
    rec: "incr" "l" :=
       let: "oldv" := !"l" in
       if: CAS "l" "oldv" ("oldv" + #1)
         then "oldv" (* return old value if success *)
         else "incr" "l".

  Context `{!heapGS Σ, !atomic_heapGS Σ}.

  (** A proof of the incr specification that unfolds the definition of atomic
      accessors.  This is the style that most logically atomic proofs take. *)
  Lemma incr_spec_direct (l: loc) :
    ⊢ <<{ ∀∀ (v : Z), l ↦ #v }>> incr #l @ ∅ <<{ l ↦ #(v + 1) | RET #v }>>.
  Proof.
    iIntros (Φ) "AU". iLöb as "IH". wp_lam.
    awp_apply load_spec.
    (* Prove the atomic update for load *)
    (* To [iMod] a *mask-changing* update (like "AU"), we have to unfold
       [atomic_acc] in the goal.
       Note that non-mask-changing [iMod] and [iInv] would work here without
       unfolding, i.e., an [AACC] in the goal supports eliminating
       non-mask-changing updates and accessors but it does not support
       eliminating mask-changing updates. *)
    rewrite /atomic_acc /=. iMod "AU" as (v) "[Hl [Hclose _]]".
    (* Usually, we would use [iAaccIntro], but here we cannot because we
       unfolded [atomic_acc], so we do it by hand. *)
    iModIntro. iExists _, _. iFrame "Hl". iSplit.
    { (* abort case *) done. }
    iIntros "Hl". iMod ("Hclose" with "Hl") as "AU". iModIntro.
    (* Now go on *)
    wp_pures. awp_apply cas_spec; first done.
    (* Prove the atomic update for CAS. We want to prove the precondition of
       that update (the ↦) as quickly as possible because every step we take
       along the way has to be "reversible" to prove the "abort" update. *)
    rewrite /atomic_acc /=. iMod "AU" as (w) "[Hl Hclose]".
    iModIntro. iExists _. iFrame "Hl". iSplit.
    { (* abort case *) iDestruct "Hclose" as "[? _]". done. }
    (* Good, we proved the precondition, now we can proceed "as normal". *)
    iIntros "Hl". simpl. destruct (decide (#w = #v)) as [[= ->]|Hx].
    - iDestruct "Hclose" as "[_ Hclose]". iMod ("Hclose" with "Hl") as "HΦ".
      iIntros "!>". wp_if. by iApply "HΦ".
    - iDestruct "Hclose" as "[Hclose _]". iMod ("Hclose" with "Hl") as "AU".
      iIntros "!>". wp_if. iApply "IH". done.
  Qed.

  (** A proof of the incr specification that uses lemmas ([aacc_aupd_*]) to
      avoid reasoning with the definition of atomic accessors. These lemmas are
      only usable here because the atomic update we have and the one we try to
      prove are in 1:1 correspondence; most logically atomic proofs will not be
      able to use them. *)
  Lemma incr_spec (l: loc) :
    ⊢ <<{ ∀∀ (v : Z), l ↦ #v }>> incr #l @ ∅ <<{ l ↦ #(v + 1) | RET #v }>>.
  Proof.
    iIntros (Φ) "AU". iLöb as "IH". wp_lam.
    awp_apply load_spec.
    (* Prove the atomic update for load *)
    iApply (aacc_aupd_abort with "AU"); first done.
    iIntros (x) "H↦". iAaccIntro with "H↦"; first by eauto with iFrame.
    iIntros "$ !> AU !>".
    (* Now go on *)
    wp_pures. awp_apply cas_spec; first done.
    (* Prove the atomic update for CAS *)
    iApply (aacc_aupd with "AU"); first done.
    iIntros (x') "H↦". iAaccIntro with "H↦"; first by eauto with iFrame.
    iIntros "H↦ !>".
    simpl. destruct (decide (#x' = #x)) as [[= ->]|Hx].
    - iRight. iFrame. iIntros "HΦ !>".
      wp_if. by iApply "HΦ".
    - iLeft. iFrame. iIntros "AU !>".
      wp_if. iApply "IH". done.
  Qed.

  (** A "weak increment": assumes that there is no race *)
  Definition weak_incr: val :=
    rec: "weak_incr" "l" :=
       let: "oldv" := !"l" in
       "l" <- ("oldv" + #1);;
       "oldv" (* return old value *).

  (** Logically atomic spec for weak increment. Also an example for what TaDA
      calls "private precondition". *)
  (* TODO: Generalize to q and 1-q, based on some theory for a "maybe-pointsto"
     connective that works on [option Qp] (the type of 1-q). *)
  Lemma weak_incr_spec (l: loc) (v : Z) :
    l ↦{#1/2} #v -∗
    <<{ ∀∀ (v' : Z), l ↦{#1/2} #v' }>>
      weak_incr #l @ ∅
    <<{ ⌜v = v'⌝ ∗ l ↦ #(v + 1)
      | RET #v }>>.
  Proof.
    iIntros "Hl" (Φ) "AU". wp_lam.
    wp_apply (atomic_wp_seq $! (load_spec _) with "Hl") as "Hl".
    wp_pures. awp_apply store_spec.
    (* Prove the atomic update for store *)
    iApply (aacc_aupd_commit with "AU"); first done.
    iIntros (x) "H↦".
    iDestruct (pointsto_agree with "Hl H↦") as %[= <-].
    iCombine "Hl" "H↦" as "Hl". iAaccIntro with "Hl".
    { iIntros "[$ $]"; eauto. }
    iIntros "$ !>". iSplit; first done.
    iIntros "HΦ !>". wp_seq. done.
  Qed.

End increment.

Section increment_client.
  Context `{!heapGS Σ, !spawnG Σ}.

  Local Existing Instance primitive_atomic_heap.

  Definition incr_client : val :=
    λ: "x",
       let: "l" := ref "x" in
       incr "l" ||| incr "l".

  Lemma incr_client_safe (x: Z):
    ⊢ WP incr_client #x {{ _, True }}.
  Proof using Type*.
    wp_lam. wp_alloc l as "Hl".
    iMod (inv_alloc nroot _ (∃x':Z, l ↦ #x')%I with "[Hl]") as "#Hinv"; first eauto.
    (* FIXME: I am only using persistent stuff, so I should be allowed
       to move this to the persisten context even without the additional □. *)
    iAssert (□ WP incr #l {{ _, True }})%I as "#Aupd".
    { iIntros "!>". awp_apply incr_spec. clear x.
      iInv nroot as (x) ">H↦". iAaccIntro with "H↦"; first by eauto 10.
      iIntros "H↦ !>". iSplitL "H↦"; first by eauto 10.
      (* The continuation: From after the atomic triple to the postcondition of the WP *)
      done.
    }
    wp_smart_apply wp_par.
    - iAssumption.
    - iAssumption.
    - iIntros (??) "_ !>". done.
  Qed.

End increment_client.

(** ** Logically-atomic increment used in parellel. *)
Section increment_client_par_spec.
  Context `{!heapGS Σ, !spawnG Σ, !cinvG Σ, !inG Σ (frac_authR ZR)}.

  (** Authoratative fraction resource lemmas. *)
  Lemma alloc_frac_auth_Z (z : Z) :
    ⊢ |==> ∃ γ, own γ (●F z) ∗ own γ (◯F z).
  Proof.
    setoid_rewrite <- own_op.
    by apply own_alloc, frac_auth_valid.
  Qed.
  Lemma included_frac_auth_Z {γ : gname} {q : Qp} {x y : Z} :
    own γ (●F x) -∗ own γ (◯F{q} y) -∗ ⌜ ∃ z, x = (y + z)%Z ⌝.
  Proof.
    iIntros "Hγ● Hγ◯".
    iCombine "Hγ● Hγ◯" gives %[z ->%leibniz_equiv]%frac_auth_included_total.
    iPureIntro. eauto.
  Qed.
  Lemma update_frac_auth_Z {γ : gname} {q : Qp} {x y : Z} (z : Z) :
    own γ (●F x) -∗ own γ (◯F{q} y) ==∗ own γ (●F (x + z)%Z) ∗ own γ (◯F{q} (y + z)%Z).
  Proof.
    rewrite -own_op.
    apply own_update_2, frac_auth_update, Z_local_update. lia.
  Qed.

  Definition loc_inv_name := nroot .@ "loc_inv".
  Definition loc_inv (γ : gname) (l : loc) : iProp Σ :=
    ∃ z : Z, l ↦ #z ∗ own γ (●F z).

  Lemma incr_phy_par_thread_spec κ γ q1 q2 l z :
    cinv loc_inv_name κ (loc_inv γ l) -∗
    own γ (◯F{q1} z) -∗
    cinv_own κ q2 -∗
    WP incr_phy #l {{ _, own γ (◯F{q1} (z + 1)%Z) ∗ cinv_own κ q2 }}.
  Proof.
    iIntros "#HInv Hγ◯ Hκ".
    awp_apply incr_phy_spec.
    iInv "HInv" with "Hκ" as "[>(%x & Hl & Hγ●) Hκ]".
    iAaccIntro with "Hl".
    + (* Abort. *)
      iIntros "Hl !>". iFrame.
    + (* Commit. *)
      iIntros "Hl".
      iMod (update_frac_auth_Z 1 with "Hγ● Hγ◯") as "[Hγ● Hγ◯]".
      iModIntro. iFrame.
  Qed.

  Lemma incr_phy_par_spec (l : loc) (z : Z) :
    {{{ l ↦ #z }}} incr_phy #l ||| incr_phy #l {{{ v, RET v; l ↦ #(z + 2)%Z }}}.
  Proof using Type*.
    iIntros (Φ) "Hlz HΦ". wp_pures.
    iMod (alloc_frac_auth_Z (z + 0)%Z) as (γ) "[Hγ● [Hγ1◯ Hγ2◯]]".
    replace (z + 0)%Z with z by lia.
    iMod (cinv_alloc _ loc_inv_name (loc_inv γ l) with "[$Hγ● $Hlz]") as (κ) "[#HInv [Hκ1 Hκ2]]".
    set (Post1 (_ : val) := (own γ (◯F{1/2} (z + 1)%Z ) ∗ cinv_own κ (1 / 2))%I).
    set (Post2 (_ : val) := (own γ (◯F{1/2} 1%Z ) ∗ cinv_own κ (1 / 2))%I).
    wp_apply wp_fupd.
    wp_apply (wp_par Post1 Post2 with "[Hγ1◯ Hκ1] [Hγ2◯ Hκ2] [HΦ]") as (v1 v2) "[[Hγ1◯ Hκ1] [Hγ2◯ Hκ2]]".
    - wp_apply (incr_phy_par_thread_spec with "HInv Hγ1◯ Hκ1").
    - wp_apply (incr_phy_par_thread_spec with "HInv Hγ2◯ Hκ2").
    - iModIntro.
      iCombine "Hκ1 Hκ2" as "Hκ".
      iCombine "Hγ1◯ Hγ2◯" as "Hγ◯".
      iMod (cinv_cancel with "HInv Hκ") as ">(%x & Hl & Hγ●)"; first set_solver.
      replace (z + 1 + 1)%Z with (z + 2)%Z by lia.
      iCombine "Hγ● Hγ◯" gives %->%frac_auth_agree_L.
      iModIntro. by iApply "HΦ".
  Qed.
End increment_client_par_spec.

(** ** Physical Increment without Coinductive Logical Atomicity.
       Clients do not need to show "abort"/"backwards" step. *)
Section increment_spec_no_abort.
  Context `{!heapGS Σ}.

  Definition val_is_int (v : val) : iProp Σ :=
    ∃ (z : Z), ⌜v = #z⌝.

  Lemma int_val_is_int (z : Z) :
    ⊢ val_is_int #z.
  Proof.
    rewrite /val_is_int. eauto.
  Qed.
  Local Hint Resolve int_val_is_int : core.

  Lemma val_is_int_vals_compare_safe (v1 v2 : val) :
    ■ val_is_int v1 -∗
    ■ val_is_int v2 -∗
    ⌜vals_compare_safe v1 v2⌝.
  Proof.
    iIntros "[%z1 ->] [%z2 ->] !%"; solve_vals_compare_safe.
  Qed.
  Local Hint Resolve val_is_int_vals_compare_safe : core.

  Definition incr_val (v : val) : val :=
    match v with
    | LitV (LitInt z) => #(z + 1)%Z
    | _ => v
    end.

  Lemma incr_phy_spec_no_abort l Φ :
    (|=⟨HasNoLc⟩{⊤,∅}=> ∃ (v : Z), l ↦ #v ∗ (l ↦ #(v + 1)%Z ={∅,⊤}=∗ Φ #v)) -∗
    WP incr_phy #l {{ v, Φ v }}.
  Proof.
    iIntros "H".
    iAssert (|=⟨HasNoLc⟩{⊤,∅}=> ∃ (v : val), ■ val_is_int v ∗ l ↦ v ∗ (l ↦ incr_val v ={∅,⊤}=∗ Φ v))%I with "[H]" as "H".
    { iMod "H" as (z) "[Hlz HΦ]". iModIntro.
      iExists #z. iFrame. iPureIntro. eauto. }
    iLöb as "IH".
    wp_lam. wp_bind (! _)%E.
    wp_apply (wp_load_fupd val_is_int). iSplit.
    { iMod "H" as (v) "(%Hφ & Hlv & _)".
      iModIntro. by iFrame. }
    iIntros (v [z ->]). wp_pures.
    wp_bind (CmpXchg _ _ _)%E.
    wp_apply (wp_cmpxchg_fupd val_is_int incr_val _ ⊤ ∅ with "[] [H]"); eauto.
    iIntros ([] v') "[[%w ->] H]".
    - iDestruct "H" as "[%Hwz HΦ]".
      injection Hwz as ->.
      wp_pures. by iFrame.
    - iDestruct "H" as "[%Hwz HΦ]".
      wp_pures. by wp_apply "IH".
  Qed.
End increment_spec_no_abort.

(** ** Logically-atomic increment without abort used in parellel. *)
Section increment_client_par_spec_no_abort.
  Context `{!heapGS Σ, !spawnG Σ, !cinvG Σ, !inG Σ (frac_authR ZR)}.

  Lemma incr_phy_par_thread_spec_no_abort κ γ q1 q2 l z :
    cinv loc_inv_name κ (loc_inv γ l) -∗
    own γ (◯F{q1} z) -∗
    cinv_own κ q2 -∗
    WP incr_phy #l {{ _, own γ (◯F{q1} (z + 1)%Z) ∗ cinv_own κ q2 }}.
  Proof.
    iIntros "#HInv Hγ◯ Hκ".
    wp_apply incr_phy_spec_no_abort.
    iInv "HInv" with "Hκ" as "[>(%x & Hl & Hγ●) Hκ]" "HCloseInv".
    iApply fupd_mask_intro; first set_solver.
    iIntros "HClose". iFrame "Hl". iIntros "Hl".
    iMod (update_frac_auth_Z 1 with "Hγ● Hγ◯") as "[Hγ● Hγ◯]".
    iMod "HClose" as "_".
    iMod ("HCloseInv" with "[$Hl $Hγ●]") as "_".
    iModIntro. iFrame.
  Qed.

  Lemma incr_phy_par_spec_no_abort (l : loc) (z : Z) :
    {{{ l ↦ #z }}} incr_phy #l ||| incr_phy #l {{{ v, RET v; l ↦ #(z + 2)%Z }}}.
  Proof using Type*.
    iIntros (Φ) "Hlz HΦ". wp_pures.
    iMod (alloc_frac_auth_Z (z + 0)%Z) as (γ) "[Hγ● [Hγ1◯ Hγ2◯]]".
    replace (z + 0)%Z with z by lia.
    iMod (cinv_alloc _ loc_inv_name (loc_inv γ l) with "[$Hγ● $Hlz]") as (κ) "[#HInv [Hκ1 Hκ2]]".
    set (Post1 (_ : val) := (own γ (◯F{1/2} (z + 1)%Z ) ∗ cinv_own κ (1 / 2))%I).
    set (Post2 (_ : val) := (own γ (◯F{1/2} 1%Z ) ∗ cinv_own κ (1 / 2))%I).
    wp_apply wp_fupd.
    wp_apply (wp_par Post1 Post2 with "[Hγ1◯ Hκ1] [Hγ2◯ Hκ2] [HΦ]") as (v1 v2) "[[Hγ1◯ Hκ1] [Hγ2◯ Hκ2]]".
    - wp_apply (incr_phy_par_thread_spec_no_abort with "HInv Hγ1◯ Hκ1").
    - wp_apply (incr_phy_par_thread_spec_no_abort with "HInv Hγ2◯ Hκ2").
    - iModIntro.
      iCombine "Hκ1 Hκ2" as "Hκ".
      iCombine "Hγ1◯ Hγ2◯" as "Hγ◯".
      iMod (cinv_cancel with "HInv Hκ") as ">(%x & Hl & Hγ●)"; first set_solver.
      replace (z + 1 + 1)%Z with (z + 2)%Z by lia.
      iCombine "Hγ● Hγ◯" gives %->%frac_auth_agree_L.
      iModIntro. by iApply "HΦ".
  Qed.
End increment_client_par_spec_no_abort.
