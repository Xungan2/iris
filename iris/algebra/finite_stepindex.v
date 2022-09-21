From iris.algebra Require Import stepindex ofe cmra.
From iris.prelude Require Import options.


(* Canonical instances: natural numbers, pairs *)
Section nat_index.
  Lemma le_rc_lt x y: le x y ↔ rc lt x y.
  Proof.
    split.
    - intros [| ->] % Nat.lt_eq_cases; [ by right| by left].
    - intros []; lia.
  Qed.

  Lemma nat_index_mixin: IndexMixin nat lt 0 S.
  Proof.
    constructor.
    - typeclasses eauto.
    - exact lt_wf.
    - intros m n. destruct (lt_eq_lt_dec m n) as [[]|]; eauto.
    - unfold flip; intros [n]; lia.
    - intros; lia.
    - intros; eapply le_rc_lt; auto.
    - intros [|n].
      + right; intros; lia.
      + left; by (exists n).
  Qed.

End nat_index.

Canonical Structure natI : indexT := IndexT nat lt 0 S nat_index_mixin.
Global Existing Instance natI | 0.

Global Instance nat_finite_index: FiniteIndex natI.
Proof. intros [|n]; eauto. Qed.



Section finite_ofes.
  Local Set Default Proof Using "Type*".


  Definition dist_later_fin {A: ofe} (n: nat) (a b: A) :=
    match n with 0 => True | S n => dist n a b end.

  Lemma dist_later_0 {A: ofe} (a b: A): dist_later 0 a b.
  Proof. apply (@dist_later_zero natI). Qed.

  Lemma dist_later_S {A: ofe} (n: nat) (a b: A): a ≡{n}≡ b ↔ dist_later (S n) a b.
  Proof.
    split.
    - intros Hn; split; intros m Hm. eapply dist_le; first done. auto.
    - intros Hdist. apply Hdist. auto using index_succ_greater.
  Qed.

  Lemma dist_later_fin_iff {A: ofe} (n: nat) (a b: A):
    dist_later n a b ↔ dist_later_fin n a b.
  Proof.
    destruct n; unfold dist_later_fin; first by split; eauto using dist_later_0.
    by rewrite dist_later_S.
  Qed.

  Lemma dist_S {A: ofe} n (x y: A) : x ≡{S n}≡ y → x ≡{n}≡ y.
  Proof. intros H. eapply dist_mono_le; eauto using index_succ_greater. Qed.

  Lemma dist_later_dist {A : ofe} n (x y : A) : dist_later (S n) x y → dist n x y.
  Proof. apply dist_later_S. Qed.

  Lemma dist_le {A : ofe} (n m: nat) (x y : A) : x ≡{n}≡ y → m ≤ n → x ≡{m}≡ y.
  Proof. intros ??; eapply dist_le; first done. by apply le_rc_lt. Qed.

  Lemma contractive_0 {A B: ofe} (f : A → B) `{!Contractive f} x y : f x ≡{0}≡ f y.
  Proof. apply (_ : Contractive f), dist_later_0. Qed.
  Lemma contractive_S {A B: ofe} (f : A → B) `{!Contractive f} (n: nat) x y : x ≡{n}≡ y → f x ≡{S n}≡ f y.
  Proof. intros. by apply (_ : Contractive f), dist_later_S. Qed.


  (* derived lemma about the completion *)
  Lemma conv_compl' `{!Cofe A} n (c : chain A) : compl c ≡{n}≡ c (S n).
  Proof.
    eapply conv_compl_le; eauto using index_succ_greater.
  Qed.

  Lemma finite_index_no_limit (n : nat): ¬ index_is_proper_limit n.
  Proof.
    intros Hlim. destruct Hlim as [Hlim Hnz].
    destruct n as [|n]; simpl in Hnz; first lia.
    eapply index_succ_not_limit, Hlim.
  Qed.

  Global Instance bounded_limit_preserving {A: ofe} `{!Cofe A} (P: A → Prop): BoundedLimitPreserving P.
  Proof.
    intros n Hlim. exfalso. by eapply finite_index_no_limit.
  Qed.


  (* shorthand for defining only finite OFEs *)
  Record FiniteOfeMixin A `{Equiv A, !Dist A} := {
    finite_mixin_equiv_dist (x y : A) : x ≡ y ↔ ∀ n, x ≡{n}≡ y;
    finite_mixin_dist_equivalence n : Equivalence (@dist natI A _ n);
    finite_mixin_dist_S n (x y : A) : x ≡{S n}≡ y → x ≡{n}≡ y
  }.

  Lemma finite_ofe_to_ofe_mixin {A} `{Equiv A, !Dist A} (M: FiniteOfeMixin A): OfeMixin A.
  Proof.
    split; [apply M..|].
    intros n m x y Heq Hlt.
    induction Hlt; eauto using finite_mixin_dist_S.
  Qed.

  Definition FiniteOfe A `{Equiv A, !Dist A} (M: FiniteOfeMixin A) :=
    Ofe A (finite_ofe_to_ofe_mixin M).

  (* shorthand for defining only finite COFEs *)
  Class FiniteCofe (A: ofe) := {
    fcompl : Compl A;
    conv_fcompl n c: fcompl c ≡{n}≡ c n;
  }.

  Global Arguments fcompl : simpl never.

  (* for natural numbers, the completion is for free *)
  Definition flbcompl (A : ofe) (n: nat): BCompl A n :=
    λ Hn, match finite_index_no_limit _ Hn with end.

  Global Program Instance cofe_from_finite_cofe {A: ofe} `{!FiniteCofe A} : Cofe A :=
    {| compl := fcompl; lbcompl := flbcompl A |}.
  Next Obligation.
    intros ????. apply conv_fcompl.
  Qed.
  Next Obligation.
    intros ???????. rewrite /flbcompl.
    by destruct finite_index_no_limit.
  Qed.
  Next Obligation.
    intros ????????. rewrite /flbcompl.
    by destruct finite_index_no_limit.
  Qed.



  Section iso_fin_cofe_subtype.
    Context {A B : ofe} `{!Cofe A} (P : A → Prop) (f : ∀ x, P x → B) (g : B → A).
    Context (g_dist : ∀ n y1 y2, y1 ≡{n}≡ y2 ↔ g y1 ≡{n}≡ g y2).
    Let Hgne : NonExpansive g.
    Proof. intros n y1 y2. apply g_dist. Qed.
    Local Existing Instance Hgne.
    Context (gf : ∀ x Hx, g (f x Hx) ≡ x).
    Context (Hlimit : ∀ c : chain B, P (compl (chain_map g c))).
    Program Definition iso_finite_cofe_subtype : FiniteCofe B :=
      {| fcompl c := f (compl (chain_map g c)) _ |}.
    Next Obligation. apply Hlimit. Qed.
    Next Obligation. intros n c; simpl. apply g_dist. by rewrite gf conv_compl. Qed.
  End iso_fin_cofe_subtype.

  Lemma iso_finite_cofe_subtype' {A B : ofe} `{!Cofe A}
    (P : A → Prop) (f : ∀ x, P x → B) (g : B → A)
    (Pg : ∀ y, P (g y))
    (g_dist : ∀ n y1 y2, y1 ≡{n}≡ y2 ↔ g y1 ≡{n}≡ g y2)
    (gf : ∀ x Hx, g (f x Hx) ≡ x)
    (Hlimit : LimitPreserving P) : Cofe B.
  Proof. refine (cofe_from_finite_cofe). apply: (iso_finite_cofe_subtype P f g)=> //; eauto. Qed.

  Definition iso_finite_cofe {A B : ofe} `{!Cofe A} (f : A → B) (g : B → A)
    (g_dist : ∀ n y1 y2, y1 ≡{n}≡ y2 ↔ g y1 ≡{n}≡ g y2)
    (gf : ∀ x, g (f x) ≡ x) : Cofe B.
  Proof. refine (cofe_from_finite_cofe). by apply (iso_finite_cofe_subtype (λ _, True) (λ x _, f x) g). Qed.
End finite_ofes.




(* cmras *)
Section finite_cmras.
  Context {A: cmra}.

  Lemma cmra_validN_S n (x: A) : ✓{S n} x → ✓{n} x.
  Proof.
    intros ?. eapply cmra_validN_downward; eauto using index_succ_greater.
  Qed.

  Lemma cmra_includedN_S n (x y : A): x ≼{S n} y → x ≼{n} y.
  Proof.
    intros ?. eapply cmra_includedN_le; eauto using index_succ_greater.
  Qed.

  Lemma cmra_includedN_le (n m: nat) (x y : A) : x ≼{n} y → m ≤ n → x ≼{m} y.
  Proof. by intros [z Hz] H; exists z; eapply dist_le. Qed.

  Lemma cmra_validN_le (n n': nat) (x: A) : ✓{n} x → n' ≤ n → ✓{n'} x.
  Proof.
    intros ??; eapply cmra.cmra_validN_le; first done.
    by eapply le_rc_lt.
  Qed.

End finite_cmras.
