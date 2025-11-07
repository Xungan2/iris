From iris.algebra Require Export updates local_updates frac dfrac agree.
From iris.algebra Require Import proofmode_classes big_op.
From iris.prelude Require Import options.

(** The view camera with fractional authoritative elements *)
(** The view camera, which is reminiscent of the views framework, is used to
  provide a logical/"small-footprint" "view" of some "large-footprint" piece of
  data, which can be shared in the separation logic sense, i.e., different parts
  of the data can be separately owned by different functions or threads. This is
  achieved using the two elements of the view camera:

- The authoritative element [●V a], which describes the data under consideration.
- The fragment [◯V b], which provides a logical view of the data [a].

To enable sharing of the fragments, the type of fragments is equipped with a
camera structure so ownership of fragments can be split. Concretely, fragments
enjoy the rule [◯V (b1 ⋅ b2) = ◯V b1 ⋅ ◯V b2].

To enable sharing of the authoritative element [●V{dq} a], it is equipped with a
discardable fraction [dq]. Updates are only possible with the full authoritative
element [●V a] (syntax for [●V{#1} a]]), while fractional authoritative elements
have agreement, i.e., [✓ (●V{dq1} a1 ⋅ ●V{dq2} a2) → a1 ≡ a2].

Note that the view camera does *not* have a unit, even if the underlying
small-footprint camera does. It is tricky to both allow the use of
small-footprints without unit and propagate footprint units. You can always use
[option view] if you need a camera with a unit. *)

(** * The view relation *)
(** To relate the authoritative element [a] to its possible fragments [b], the
view camera is parametrized by a (step-indexed) relation [view_rel n a b]. This
relation should be a.) closed under smaller step-indexes [n], b.) non-expansive
w.r.t. the argument [a], c.) closed under smaller [b] (which implies
non-expansiveness w.r.t. [b]), and d.) ensure validity of the argument [b].

Note 1: Instead of requiring both a step-indexed and a non-step-indexed version
of the relation (like cameras do for validity), we use [∀ n, view_rel n] as the
non-step-indexed version. This is anyway necessary when using [≼{n}] as the
relation (like the authoritative camera does) as its non-step-indexed version
is not equivalent to [∀ n, x ≼{n} y].

Note 2: The view relation is defined as a canonical structure so that given a
relation [nat → A → B → Prop], the instance with the laws can be inferred. We do
not use type classes for this purpose because cameras themselves are represented
using canonical structures. It has proven fragile for a canonical structure
instance to take a type class as a parameter (in this case, [viewR] would need
to take a class with the view relation laws). *)
Structure view_rel {SI : sidx} (A : ofe) (B : cmra) := ViewRel {
  view_rel_holds :> SI → A → B → Prop;
  view_rel_mono n1 n2 a1 a2 b1 b2 :
    view_rel_holds n1 a1 b1 →
    a1 ≡{n2}≡ a2 →
    Some b2 ≼{n2} Some b1 →
    (n2 ≤ n1)%sidx →
    view_rel_holds n2 a2 b2;
  view_rel_validN n a b :
    view_rel_holds n a b → ✓{n} b;
}.
Global Arguments ViewRel {_ _ _} _ _.
Global Arguments view_rel_holds {_ _ _} _ _ _ _.
Global Instance: Params (@view_rel_holds) 5 := {}.

Global Instance view_rel_ne {SI : sidx} {A B} (rel : view_rel A B) n :
  Proper (dist n ==> dist n ==> iff) (rel n).
Proof.
  intros a1 a2 Ha b1 b2 Hb.
  split=> ?; (eapply view_rel_mono; [done|done|by rewrite Hb|done]).
Qed.
Global Instance view_rel_proper {SI : sidx} {A B} (rel : view_rel A B) n :
  Proper ((≡) ==> (≡) ==> iff) (rel n).
Proof. intros a1 a2 Ha b1 b2 Hb. apply view_rel_ne; by apply equiv_dist. Qed.

Class ViewRelDiscrete {SI : sidx} {A B} (rel : view_rel A B) :=
  view_rel_discrete n a b : rel 0ᵢ a b → rel n a b.

(** * Definition of the view camera *)
(** To make use of the lemmas provided in this file, elements of [view] should
always be constructed using [●V] and [◯V], and never using the constructors. *)
Inductive view {SI : sidx} {A B} (rel : SI → A → B → Prop) :=
(** It is this [option B] here that makes us non-unital: [ViewAuth a None ⋅
ViewFrag ε] results in [ViewAuth a (Some ε)], making [ViewFrag ε] not a unit. We
need a way to construct a [ViewAuth] without any [b], so it's not clear what the
alternative here would be. *)
| ViewAuth : (dfrac * agree A) → option B → view rel
| ViewFrag : B → view rel.
Global Arguments ViewFrag {_ _ _ rel}.
Global Arguments ViewAuth {_ _ _ rel}.

Local Definition view_auth_proj {SI : sidx} {A B} {rel : SI → A → B → Prop} (v : view rel) :=
  match v with
  | ViewAuth a _ => Some a
  | ViewFrag _ => None
  end.
Global Instance: Params (@view_auth_proj) 4 := {}.
Local Definition view_frag_proj {SI : sidx} {A B} {rel : SI → A → B → Prop} (v : view rel) :=
  match v with
  | ViewAuth a mb => mb
  | ViewFrag b => Some b
  end.
Global Instance: Params (@view_frag_proj) 4 := {}.

Definition view_auth {SI : sidx} {A B} {rel : view_rel A B}
    (dq : dfrac) (a : A) : view rel :=
  ViewAuth (dq, to_agree a) None.
Definition view_frag {SI : sidx} {A B} {rel : view_rel A B} (b : B) : view rel :=
  ViewFrag b.
Global Typeclasses Opaque view_auth view_frag.

Global Instance: Params (@view_auth) 5 := {}.
Global Instance: Params (@view_frag) 5 := {}.

Notation "●V dq a" := (view_auth dq a)
  (at level 20, dq custom dfrac at level 1, format "●V dq  a").
Notation "◯V a" := (view_frag a) (at level 20).

(** * The OFE structure *)
(** We omit the usual [equivI] lemma because it is hard to state a suitably
general version in terms of [●V] and [◯V], and because such a lemma has never
been needed in practice. *)
Section ofe.
  Context {SI : sidx} {A B : ofe} (rel : SI → A → B → Prop).
  Implicit Types a : A.
  Implicit Types b : B.
  Implicit Types x y : view rel.

  Local Instance view_equiv : Equiv (view rel) := λ x y,
    view_auth_proj x ≡ view_auth_proj y ∧ view_frag_proj x ≡ view_frag_proj y.
  Local Instance view_dist : Dist (view rel) := λ n x y,
    view_auth_proj x ≡{n}≡ view_auth_proj y ∧
    view_frag_proj x ≡{n}≡ view_frag_proj y.

  Global Instance ViewAuth_ne : NonExpansive2 (@ViewAuth SI A B rel).
  Proof. split; simpl; try f_equiv; done. Qed.
  Global Instance ViewAuth_proper : Proper ((≡) ==> (≡) ==> (≡)) (@ViewAuth SI A B rel).
  Proof. split; simpl; try f_equiv; done. Qed.
  Global Instance ViewFrag_ne : NonExpansive (@ViewFrag SI A B rel).
  Proof. split; simpl; f_equiv; done. Qed.
  Global Instance ViewFrag_proper : Proper ((≡) ==> (≡)) (@ViewFrag SI A B rel).
  Proof. split; simpl; f_equiv; done. Qed.
  Global Instance view_auth_proj_ne: NonExpansive (@view_auth_proj SI A B rel).
  Proof. by destruct 1. Qed.
  Global Instance view_auth_proj_proper :
    Proper ((≡) ==> (≡)) (@view_auth_proj SI A B rel).
  Proof. by destruct 1. Qed.
  Global Instance view_frag_proj_ne : NonExpansive (@view_frag_proj SI A B rel).
  Proof. by destruct 1. Qed.
  Global Instance view_frag_proj_proper :
    Proper ((≡) ==> (≡)) (@view_frag_proj SI A B rel).
  Proof. by destruct 1. Qed.

  Definition view_ofe_mixin : OfeMixin (view rel).
  Proof. by apply (iso_ofe_mixin (λ x, (view_auth_proj x, view_frag_proj x))). Qed.
  Canonical Structure viewO := Ofe (view rel) view_ofe_mixin.

  Global Instance ViewAuth_discrete ag mb :
    Discrete ag → Discrete mb → Discrete (ViewAuth ag mb).
  Proof. move=> ?? ? [/= ??]. split; apply: discrete; done. Qed.
  Global Instance ViewFrag_discrete b :
    Discrete b → Discrete (ViewFrag b).
  Proof. move=> ? ? [/= ??]. split; apply: discrete; done. Qed.
  Global Instance view_ofe_discrete :
    OfeDiscrete A → OfeDiscrete B → OfeDiscrete viewO.
  Proof. intros ?? [|]; apply _. Qed.
End ofe.

(** * The camera structure *)
Section cmra.
  Context {SI : sidx} {A B} (rel : view_rel A B).
  Implicit Types a : A.
  Implicit Types ag : option (dfrac * agree A).
  Implicit Types b : B.
  Implicit Types x y : view rel.
  Implicit Types q : frac.
  Implicit Types dq : dfrac.

  Global Instance view_auth_ne dq : NonExpansive (@view_auth SI A B rel dq).
  Proof. solve_proper. Qed.
  Global Instance view_auth_proper dq :
    Proper ((≡) ==> (≡)) (@view_auth SI A B rel dq).
  Proof. solve_proper. Qed.
  Global Instance view_frag_ne : NonExpansive (@view_frag SI A B rel).
  Proof. solve_proper. Qed.
  Global Instance view_frag_proper : Proper ((≡) ==> (≡)) (@view_frag SI A B rel).
  Proof. solve_proper. Qed.

  Global Instance view_auth_dist_inj n :
    Inj2 (=) (dist n) (dist n) (@view_auth SI A B rel).
  Proof.
    intros dq1 a1 dq2 a2 [Hag ?]; inversion Hag as [?? [??]|]; simplify_eq/=.
    split; [done|]. by apply (inj to_agree).
  Qed.
  Global Instance view_auth_inj : Inj2 (=) (≡) (≡) (@view_auth SI A B rel).
  Proof.
    intros dq1 a1 dq2 a2 [Hag ?]; inversion Hag as [?? [??]|]; simplify_eq/=.
    split; [done|]. by apply (inj to_agree).
  Qed.
  Global Instance view_frag_dist_inj n : Inj (dist n) (dist n) (@view_frag SI A B rel).
  Proof. by intros ?? [_ ?%(inj Some)]. Qed.
  Global Instance view_frag_inj : Inj (≡) (≡) (@view_frag SI A B rel).
  Proof. by intros ?? [_ ?%(inj Some)]. Qed.

  Local Instance view_valid_instance : Valid (view rel) := λ x,
    match view_auth_proj x with
    | Some (dq, ag) =>
       ✓ dq ∧
       (∀ n, ∃ a, ag ≡{n}≡ to_agree a ∧ from_option (rel n a) True (view_frag_proj x))
    | None => ∀ n, ∃ a, from_option (rel n a) True (view_frag_proj x)
    end.
  Local Instance view_validN_instance : ValidN (view rel) := λ n x,
    match view_auth_proj x with
    | Some (dq, ag) =>
       ✓{n} dq ∧ ∃ a, ag ≡{n}≡ to_agree a ∧ from_option (rel n a) True (view_frag_proj x)
    | None => ∃ a, from_option (rel n a) True (view_frag_proj x)
    end.
  Local Instance view_pcore_instance : PCore (view rel) := λ x,
    match x with
    | ViewAuth a mb => match pcore a with
                       | None => ViewFrag <$> (mb ≫= pcore)
                       | Some ca => Some $ ViewAuth ca (mb ≫= pcore)
                       end
    | ViewFrag b => ViewFrag <$> pcore b
    end.
  Local Instance view_op_instance : Op (view rel) := λ x y,
    match (x, y) with
    | (ViewAuth a1 mb1, ViewAuth a2 mb2) => ViewAuth (a1 ⋅ a2) (mb1 ⋅ mb2)
    | (ViewAuth a1 mb1, ViewFrag     b2) => ViewAuth a1(mb1 ⋅ Some b2)
    | (ViewFrag     b1, ViewAuth a2 mb2) => ViewAuth a2 (Some b1 ⋅ mb2)
    | (ViewFrag     b1, ViewFrag     b2) => ViewFrag (b1 ⋅ b2)
    end.

  Local Definition view_valid_eq :
    valid = λ x,
      match view_auth_proj x with
      | Some (dq, ag) =>
         ✓ dq ∧ (∀ n, ∃ a, ag ≡{n}≡ to_agree a ∧ from_option (rel n a) True (view_frag_proj x))
      | None => ∀ n, ∃ a, from_option (rel n a) True (view_frag_proj x)
      end := eq_refl _.
  Local Definition view_validN_eq :
    validN = λ n x,
      match view_auth_proj x with
      | Some (dq, ag) => ✓{n} dq ∧ ∃ a, ag ≡{n}≡ to_agree a ∧ from_option (rel n a) True (view_frag_proj x)
      | None => ∃ a, from_option (rel n a) True (view_frag_proj x)
      end := eq_refl _.
  Local Definition view_pcore_eq :
      pcore = λ x, match x with
                   | ViewAuth a mb => match pcore a with
                       | None => ViewFrag <$> (mb ≫= pcore)
                       | Some ca => Some $ ViewAuth ca (mb ≫= pcore)
                       end
                   | ViewFrag b => ViewFrag <$> pcore b
                   end :=
    eq_refl _.
  Local Definition view_op_eq :
      op = λ x y, match (x, y) with
                  | (ViewAuth a1 mb1, ViewAuth a2 mb2) => ViewAuth (a1 ⋅ a2) (mb1 ⋅ mb2)
                  | (ViewAuth a1 mb1, ViewFrag     b2) => ViewAuth a1(mb1 ⋅ Some b2)
                  | (ViewFrag     b1, ViewAuth a2 mb2) => ViewAuth a2 (Some b1 ⋅ mb2)
                  | (ViewFrag     b1, ViewFrag     b2) => ViewFrag (b1 ⋅ b2)
                  end :=
    eq_refl _.

  Lemma view_cmra_mixin : CmraMixin (view rel).
  Proof.
    apply (inj_cmra_mixin_restrict_validity
      (λ p, match p with
            | (Some a, mb) => Some $ ViewAuth a mb
            | (None, Some b) => Some $ ViewFrag b
            | (None, None) => None
            end)
      (λ x, (view_auth_proj x, view_frag_proj x))).
    - done.
    - intros [ma mb] y n. destruct ma as [a|]; last destruct mb as [b|]; split.
      + intros <-%(inj Some). simpl. done.
      + intros [Ha Hb]. destruct y as [a' mb'|]; last by inversion Ha. simpl in *.
        apply (inj Some) in Ha. rewrite Ha Hb. done.
      + intros <-%(inj Some). simpl. done.
      + intros [Ha Hb]. destruct y as [a' mb'|]; first by inversion Ha. simpl in *.
        apply (inj Some) in Hb as ->. done.
      + inversion 1.
      + intros [Ha Hb]. destruct y; [inversion Ha|inversion Hb].
    - intros y cy n. rewrite view_pcore_eq. rewrite pair_pcore /=.
      destruct y as [a mb|b]; simpl; first case:(pcore a)=>[ca|]; simpl; split.
      + intros <-%(inj Some). simpl. done.
      + intros [Ha Hmb]%(inj Some). simpl in *. f_equiv.
        destruct cy as [cya cymb|]; last by inversion Ha. simpl in *.
        apply (inj Some) in Ha as <-. rewrite Hmb. done.
      + destruct mb as [b|]; simpl; last inversion 1. case:(pcore b)=>[cb|]; last by inversion 1.
        simpl. intros <-%(inj Some). f_equiv. simpl. done.
      + intros [Ha Hmb]%(inj Some). simpl in *.
        destruct cy as [|cyb]; first by inversion Ha. rewrite Hmb. simpl. done.
      + case:(pcore b)=>[cb|]; last by inversion 1. simpl.
        intros <-%(inj Some). simpl. done.
      + intros [Ha Hmb]%(inj Some). simpl in *.
        destruct cy as [|cyb]; first by inversion Ha. rewrite Hmb. simpl. done.
    - intros [a1 mb1|b1] [a2 mb2|b2]; rewrite view_op_eq /= //.
    - intros [ma1 mb1] y. rewrite -pair_op.
      destruct ma1 as [a1|]; last destruct mb1 as [b1|]; simpl.
      all: destruct y as [a mb|b]; simpl; rewrite ?right_id ?left_id ?Some_op //.
    - intros n [[dq ag] mb|b]; rewrite /= view_validN_eq /=.
      + intros (?&a&->&?). repeat split; simpl; [done|].
        destruct mb; last done. simpl in *. by eapply Some_validN, view_rel_validN.
      + intros [a ?]. repeat split; simpl. by eapply Some_validN, view_rel_validN.
    - rewrite view_validN_eq.
      intros n [[q1 ag1] mb1|b1] [[q2 ag2] mb2|b2] [Ha Hb]; simpl in *.
      + apply (inj Some) in Ha as [Hq Hag]. simpl in *. by ofe_subst.
      + inversion Ha.
      + inversion Ha.
      + apply (inj Some) in Hb. by ofe_subst.
    - rewrite view_valid_eq view_validN_eq.
      intros [[dq aa] mb|b]; rewrite /= ?cmra_valid_validN; naive_solver.
    - rewrite view_validN_eq=> n m [[dq ag] mb|b] /=.
      + intros [? (a&?&?)]; split; [done|].
        exists a; split; [by eauto using dist_le|].
        destruct mb as [b|]; last done. simpl in *.
        apply view_rel_mono with n a b; auto.
      + intros [a ?]. exists a. apply view_rel_mono with n a b; auto with lia.
    - rewrite view_validN_eq=> n [[q1 ag1] mb1|b1] [[q2 ag2] mb2|b2] /=.
      + intros [?%cmra_validN_op_l (a & Haga & Hrel)]. split; [done|].
        assert (ag1 ≡{n}≡ ag2) as Ha12 by (apply agree_op_invN; by rewrite Haga).
        exists a. split; [by rewrite -Haga -Ha12 agree_idemp|].
        destruct mb1 as [b1|]; last done. simpl in *.
        apply view_rel_mono with n a (b1 ⋅? mb2); try done.
        * rewrite Some_op_opM /= in Hrel. done.
        * rewrite -Some_op_opM. exists mb2. done.
      + intros [? (a & Haga & ?)]. split; [done|]. exists a; split; [done|].
        destruct mb1 as [b1|]; last done. simpl in *.
        apply view_rel_mono with n a (b1 ⋅ b2); eauto using cmra_includedN_l, Some_includedN_2.
      + intros [? (a & Haga & Hrel)]. exists a.
        apply view_rel_mono with n a (b1 ⋅? mb2); try done.
        * rewrite Some_op_opM /= in Hrel. done.
        * rewrite -Some_op_opM. exists mb2. done.
      + intros [a ?]. exists a.
        apply view_rel_mono with n a (b1 ⋅ b2); eauto using cmra_includedN_l, Some_includedN_2.
  Qed.
  Canonical Structure viewR := Cmra (view rel) view_cmra_mixin.

  Global Instance view_auth_discrete dq a :
    Discrete a → Discrete (●V{dq} a : view rel).
  Proof. intros. apply ViewAuth_discrete; apply _. Qed.
  Global Instance view_frag_discrete b :
    Discrete b → Discrete (◯V b : view rel).
  Proof. intros. apply ViewFrag_discrete; apply _. Qed.
  Global Instance view_cmra_discrete :
    OfeDiscrete A → CmraDiscrete B → ViewRelDiscrete rel →
    CmraDiscrete viewR.
  Proof.
    split; [apply _|]=> -[[dq ag] mb|b]; rewrite view_valid_eq view_validN_eq /=.
    - rewrite -cmra_discrete_valid_iff.
      setoid_rewrite <-(discrete_iff _ ag _). destruct mb; naive_solver.
    - naive_solver.
  Qed.
  Global Instance view_both_exclusive a b :
    Exclusive b → Exclusive (●V a ⋅ ◯V b).
  Proof.
    move=> Hexcl [[dq ag] mbf|bf] [/=].
    { by intros []%(exclusiveN_l _ _). }
    intros _ (? & _ & Hrel%view_rel_validN).
    by eapply Hexcl.
  Qed.

  (** Operation *)
  Lemma view_auth_dfrac_op dq1 dq2 a : ●V{dq1 ⋅ dq2} a ≡ ●V{dq1} a ⋅ ●V{dq2} a.
  Proof.
    intros; split; simpl; last by rewrite left_id.
    by rewrite -pair_op agree_idemp.
  Qed.
  Global Instance view_auth_dfrac_is_op dq dq1 dq2 a :
    IsOp dq dq1 dq2 → IsOp' (●V{dq} a) (●V{dq1} a) (●V{dq2} a).
  Proof. rewrite /IsOp' /IsOp => ->. by rewrite -view_auth_dfrac_op. Qed.

  Lemma view_frag_op b1 b2 : ◯V (b1 ⋅ b2) = ◯V b1 ⋅ ◯V b2.
  Proof. done. Qed.
  Lemma view_frag_mono b1 b2 : b1 ≼ b2 → ◯V b1 ≼ ◯V b2.
  Proof. intros [c ->]. by rewrite view_frag_op. Qed.
  Lemma view_frag_pcore b : pcore (◯V b) = (λ c, ◯V c) <$> (pcore b).
  Proof. done. Qed.
  Lemma view_both_pcore_discarded a b :
    pcore (●V□ a ⋅ ◯V b) = Some (●V□ a ⋅? ((λ c, ◯V c) <$> pcore b)).
  Proof. rewrite view_pcore_eq /=. by destruct (pcore b). Qed.
  Lemma view_both_pcore_frac q a b :
    pcore (●V{#q} a ⋅ ◯V b) = (λ c, ◯V c) <$> pcore b.
  Proof. done. Qed.
  Lemma view_frag_core `{!CmraTotal B} b : core (◯V b) = ◯V (core b).
  Proof. rewrite /core view_frag_pcore cmra_pcore_core //. Qed.
  Lemma view_both_core_discarded `{!CmraTotal B} a b :
    core (●V□ a ⋅ ◯V b) ≡ ●V□ a ⋅ ◯V (core b).
  Proof. rewrite /core view_pcore_eq view_op_eq /= cmra_pcore_core !left_id //. Qed.
  Lemma view_both_core_frac `{!CmraTotal B} q a b :
    core (●V{#q} a ⋅ ◯V b) ≡ ◯V (core b).
  Proof. rewrite /core view_pcore_eq view_op_eq /= cmra_pcore_core !left_id //. Qed.

  Global Instance view_auth_core_id a : CoreId (●V□ a).
  Proof. do 2 constructor; simpl; auto. Qed.
  Global Instance view_frag_core_id b : CoreId b → CoreId (◯V b).
  Proof. rewrite /CoreId view_frag_pcore => -> //. Qed.
  Global Instance view_both_core_id a b : CoreId b → CoreId (●V□ a ⋅ ◯V b).
  Proof. rewrite /CoreId view_both_pcore_discarded => -> //. Qed.
  Global Instance view_frag_is_op b b1 b2 :
    IsOp b b1 b2 → IsOp' (◯V b) (◯V b1) (◯V b2).
  Proof. rewrite /IsOp' /IsOp => ->. done. Qed.

  (** Validity *)
  Lemma view_auth_dfrac_op_invN n dq1 a1 dq2 a2 :
    ✓{n} (●V{dq1} a1 ⋅ ●V{dq2} a2) → a1 ≡{n}≡ a2.
  Proof.
    rewrite /op /view_op_instance /= left_id -pair_op view_validN_eq /=.
    intros (?&?& Eq &?). apply (inj to_agree), agree_op_invN. by rewrite Eq.
  Qed.
  Lemma view_auth_dfrac_op_inv dq1 a1 dq2 a2 : ✓ (●V{dq1} a1 ⋅ ●V{dq2} a2) → a1 ≡ a2.
  Proof.
    intros ?. apply equiv_dist. intros n.
    by eapply view_auth_dfrac_op_invN, cmra_valid_validN.
  Qed.
  Lemma view_auth_dfrac_op_inv_L `{!LeibnizEquiv A} dq1 a1 dq2 a2 :
    ✓ (●V{dq1} a1 ⋅ ●V{dq2} a2) → a1 = a2.
  Proof. by intros ?%view_auth_dfrac_op_inv%leibniz_equiv. Qed.

  Lemma view_auth_dfrac_validN n dq a : ✓{n} (●V{dq} a) ↔ ✓ dq.
  Proof. rewrite view_validN_eq /=. naive_solver. Qed.
  Lemma view_auth_validN n a : ✓{n} (●V a).
  Proof. rewrite view_auth_dfrac_validN. done. Qed.

  Lemma view_auth_dfrac_op_validN n dq1 dq2 a1 a2 :
    ✓{n} (●V{dq1} a1 ⋅ ●V{dq2} a2) ↔ ✓(dq1 ⋅ dq2) ∧ a1 ≡{n}≡ a2.
  Proof.
    split.
    - intros Hval. assert (a1 ≡{n}≡ a2) as Ha by eauto using view_auth_dfrac_op_invN.
      revert Hval. rewrite Ha -view_auth_dfrac_op view_auth_dfrac_validN. naive_solver.
    - intros (?&->). by rewrite -view_auth_dfrac_op view_auth_dfrac_validN.
  Qed.
  Lemma view_auth_op_validN n a1 a2 : ✓{n} (●V a1 ⋅ ●V a2) ↔ False.
  Proof. rewrite view_auth_dfrac_op_validN. naive_solver. Qed.

  Lemma view_frag_validN n b : ✓{n} (◯V b) ↔ ∃ a, rel n a b.
  Proof. done. Qed.

  Lemma view_both_dfrac_validN n dq a b :
    ✓{n} (●V{dq} a ⋅ ◯V b) ↔ ✓ dq ∧ rel n a b.
  Proof.
    rewrite view_validN_eq /=. apply and_iff_compat_l.
    split; last naive_solver.
    by intros [?[->%(inj to_agree)]].
  Qed.
  Lemma view_both_validN n a b : ✓{n} (●V a ⋅ ◯V b) ↔ rel n a b.
  Proof. rewrite view_both_dfrac_validN. split; [naive_solver|done]. Qed.

  Lemma view_auth_dfrac_valid dq a : ✓ (●V{dq} a) ↔ ✓ dq.
  Proof. rewrite view_valid_eq /=. naive_solver. Qed.
  Lemma view_auth_valid a : ✓ (●V a).
  Proof. rewrite view_auth_dfrac_valid. done. Qed.

  Lemma view_auth_dfrac_op_valid dq1 dq2 a1 a2 :
    ✓ (●V{dq1} a1 ⋅ ●V{dq2} a2) ↔ ✓(dq1 ⋅ dq2) ∧ a1 ≡ a2.
  Proof.
    rewrite 1!cmra_valid_validN equiv_dist. setoid_rewrite view_auth_dfrac_op_validN.
    split; last naive_solver. intros Hv.
    split; last naive_solver. apply (Hv 0ᵢ).
  Qed.
  Lemma view_auth_op_valid a1 a2 : ✓ (●V a1 ⋅ ●V a2) ↔ False.
  Proof. rewrite view_auth_dfrac_op_valid. naive_solver. Qed.

  Lemma view_frag_valid b : ✓ (◯V b) ↔ ∀ n, ∃ a, rel n a b.
  Proof. done. Qed.

  Lemma view_both_dfrac_valid dq a b : ✓ (●V{dq} a ⋅ ◯V b) ↔ ✓ dq ∧ ∀ n, rel n a b.
  Proof.
    rewrite view_valid_eq /=. apply and_iff_compat_l.
    split; last naive_solver.
    intros H n. by destruct (H n) as [?[->%(inj to_agree)]].
  Qed.
  Lemma view_both_valid a b : ✓ (●V a ⋅ ◯V b) ↔ ∀ n, rel n a b.
  Proof. rewrite view_both_dfrac_valid. split; [naive_solver|done]. Qed.

  (** Inclusion *)
  Lemma view_auth_dfrac_includedN n dq1 dq2 a1 a2 b :
    ●V{dq1} a1 ≼{n} ●V{dq2} a2 ⋅ ◯V b ↔ Some dq1 ≼ Some dq2 ∧ a1 ≡{n}≡ a2.
  Proof.
    split.
    - intros [[[dqf agf] mb| bf]
        [[?%(discrete_iff _ _ _) ?]%(inj Some) _]]; simplify_eq/=.
      + split; [eauto using Some_included_mono|]. apply to_agree_includedN. by exists agf.
      + split; [eauto using Some_included_refl|]. by apply (inj to_agree).
    - move => [/Some_included [->|[? ->]] ->].
      + apply cmra_includedN_l.
      + rewrite view_auth_dfrac_op -assoc. apply cmra_includedN_l.
  Qed.
  Lemma view_auth_dfrac_included dq1 dq2 a1 a2 b :
    ●V{dq1} a1 ≼ ●V{dq2} a2 ⋅ ◯V b ↔ (Some dq1 ≼ Some dq2) ∧ a1 ≡ a2.
  Proof.
    intros. split.
    - split.
      + by eapply (view_auth_dfrac_includedN 0ᵢ), cmra_included_includedN.
      + apply equiv_dist=> n.
        by eapply view_auth_dfrac_includedN, cmra_included_includedN.
    - move => [/Some_included [->|[? ->]] ->].
      + done.
      + by rewrite view_auth_dfrac_op -assoc.
  Qed.
  Lemma view_auth_includedN n a1 a2 b :
    ●V a1 ≼{n} ●V a2 ⋅ ◯V b ↔ a1 ≡{n}≡ a2.
  Proof. rewrite view_auth_dfrac_includedN. naive_solver. Qed.
  Lemma view_auth_included a1 a2 b :
    ●V a1 ≼ ●V a2 ⋅ ◯V b ↔ a1 ≡ a2.
  Proof. rewrite view_auth_dfrac_included. naive_solver. Qed.

  Lemma view_frag_includedN n p a b1 b2 :
    ◯V b1 ≼{n} ●V{p} a ⋅ ◯V b2 ↔ Some b1 ≼{n} Some b2.
  Proof.
    split.
    - intros [xf [_ Hb]]; simpl in *. rewrite left_id in Hb. rewrite Hb.
      exists (view_frag_proj xf). by destruct xf.
    - intros [bf Hbf]. exists (ViewAuth (p, to_agree a) bf). constructor; simpl; first done.
      by rewrite left_id.
  Qed.
  Lemma view_frag_included p a b1 b2 :
    ◯V b1 ≼ ●V{p} a ⋅ ◯V b2 ↔ Some b1 ≼ Some b2.
  Proof.
    split.
    - intros [xf [_ Hb]]; simpl in *. rewrite left_id in Hb. rewrite Hb.
      exists (view_frag_proj xf). by destruct xf.
    - intros [bf Hbf]. exists (ViewAuth (p, to_agree a) bf). constructor; simpl; first done.
      by rewrite left_id.
  Qed.

  (** Updates *)

  (** Note that we quantify over a frame [bf], and since conceptually [rel n a b]
      means "[b] is a valid fragment to be part of [a]", there is another implicit
      frame quantification inside [rel] (usually because [rel] is defined via [≼]
      which contains an existential quantifier). The difference between the two
      frames is that the frame quantified inside [rel] may change but [bf] has
      to be preserved. It is not clear if it is possible to avoid this. *)
  Lemma view_updateP a b Pab :
    (∀ n bf, rel n a (b ⋅? bf) → ∃ a' b', Pab a' b' ∧ rel n a' (b' ⋅? bf)) →
    ●V a ⋅ ◯V b ~~>: λ k, ∃ a' b', k = ●V a' ⋅ ◯V b' ∧ Pab a' b'.
  Proof.
    intros Hup n. move => [[[dq ag] mbf| bf]|] [/=].
    - by intros []%(exclusiveN_l _ _).
    - intros _ (a0 & <-%(inj to_agree) & Hrel). clear a0.
      apply (Hup _ (Some bf)) in Hrel as (a' & b' & Hab' & Hrel).
      eexists; split; first naive_solver.
      split; done || naive_solver.
    - intros _ (a0 & <-%(inj to_agree) & Hrel). clear a0.
      apply (Hup _ None) in Hrel as (a' & b' & Hab' & Hrel).
      eexists; split; first naive_solver.
      split; done || naive_solver.
  Qed.

  Local Lemma view_update_both a mb a' mb' :
    (∀ n bf, from_option (rel n a) True (mb ⋅ bf) → from_option (rel n a') True (mb' ⋅ bf)) →
    ●V a ⋅? (ViewFrag <$> mb) ~~> ●V a' ⋅? (ViewFrag <$> mb').
  Proof.
    destruct mb as [b|]; move=> Hup n [[[dq ag] mbf| bf]|] [/=].
    1,4: by intros []%(exclusiveN_l _ _).
    all: intros _ (a0 & Ha0%(inj to_agree) & Hrel).
    all: rewrite -?Ha0 in Hrel; clear Ha0 a0.
    all: destruct mb' as [b'|]; (split; simpl; [done|]).
    all: exists a'; split; [done|]; revert Hrel.
    all: apply (Hup _ (Some _)) || apply (Hup _ None) || done.
  Qed.
  Local Lemma view_update_bothP a mb Pab :
    (∀ n bf, from_option (rel n a) True (mb ⋅ bf) → ∃ a' mb', Pab a' mb' ∧ from_option (rel n a') True (mb' ⋅ bf)) →
    ●V a ⋅? (ViewFrag <$> mb) ~~>: λ k, ∃ a' mb', k = ●V a' ⋅? (ViewFrag <$> mb') ∧ Pab a' mb'.
  Proof.
    destruct mb as [b|]; move=> Hup n [[[dq ag] mbf| bf]|] [/=].
    1,4: by intros []%(exclusiveN_l _ _).
    all: intros _ (a0 & Ha0%(inj to_agree) & Hrel).
    all: rewrite -?Ha0 in Hrel; clear Ha0 a0.
    all: apply (Hup n (Some bf)) in Hrel as (a' & mb' & HPab & Hrel)
      || apply (Hup n None) in Hrel as (a' & mb' & HPab & Hrel).
    all: eexists; split; first naive_solver.
    all: destruct mb' as [b'|]; simpl.
    all: split; done || naive_solver.
  Qed.

  Lemma view_update a b a' b' :
    (∀ n bf, rel n a (b ⋅? bf) → rel n a' (b' ⋅? bf)) →
    ●V a ⋅ ◯V b ~~> ●V a' ⋅ ◯V b'.
  Proof.
    intros Hup.
    eapply cmra_update_updateP, cmra_updateP_weaken.
    { eapply view_updateP with (Pab := λ a b, a = a' ∧ b = b').
      naive_solver. }
    { naive_solver. }
  Qed.
  Lemma view_update_total `{!CmraTotal B} a b a' b' :
    (∀ n bf, rel n a (b ⋅ bf) → rel n a' (b' ⋅ bf)) →
    ●V a ⋅ ◯V b ~~> ●V a' ⋅ ◯V b'.
  Proof.
    intros Hup. eapply view_update. intros n [bf|].
    - simpl. eapply Hup.
    - assert (b ⋅? None ≡ b ⋅ core b) as ->.
      { simpl. rewrite cmra_core_r //. }
      intros Hrel. eapply Hup in Hrel. eapply view_rel_mono; try done.
      simpl. eapply Some_includedN_mono. eapply cmra_includedN_l.
  Qed.

  Lemma view_update_alloc a a' b' :
    (∀ n bf, from_option (rel n a) True bf → rel n a' (b' ⋅? bf)) →
    ●V a ~~> ●V a' ⋅ ◯V b'.
  Proof.
    intros Hup. apply (view_update_both _ None _ (Some _)) => n bf.
    rewrite left_id Some_op_opM /=. apply Hup.
  Qed.
  Lemma view_update_dealloc a b a' :
    (∀ n bf, rel n a (b ⋅ bf) → rel n a' bf) →
    ●V a ⋅ ◯V b ~~> ●V a'.
  Proof.
    intros Hup. apply (view_update_both _ (Some _) _ None) => n bf.
    rewrite left_id Some_op_opM /=. destruct bf; last done. apply Hup.
  Qed.

  Lemma view_update_auth a a' :
    (∀ n bf, rel n a bf → rel n a' bf) →
    ●V a ~~> ●V a'.
  Proof.
    intros Hup. apply (view_update_both _ None _ None) => n bf.
    rewrite left_id. destruct bf; last done. apply Hup.
  Qed.

  Local Lemma view_updateP_auth_dfrac dq P a :
    dq ~~>: P →
    ●V{dq} a ~~>: λ k, ∃ dq', k = ●V{dq'} a ∧ P dq'.
  Proof.
    intros Hupd. move=> n [[[dq' ag] mbf| bf]|] [/=].
    1: intros Hv (a0 & Ha0' & Hrel).
    1: pose proof (to_agree_op_injN _ _ _ _ Ha0') as Ha0.
    2-3: intros Hv (a0 & Ha0%(inj to_agree) & Hrel).
    all: rewrite -?Ha0 in Hrel.
    1: destruct (Hupd n (Some dq') Hv) as (dr&Hdr&Heq).
    2-3: destruct (Hupd n None Hv) as (dr&Hdr&Heq).
    all: eexists; split; first naive_solver.
    all: split; first done.
    all: try naive_solver.
    simpl. rewrite -Ha0 in Ha0'. clear a0 Ha0. naive_solver.
  Qed.

  Lemma view_update_auth_persist dq a : ●V{dq} a ~~> ●V□ a.
  Proof.
    eapply (cmra_update_lift_updateP (λ dq, view_auth dq a)).
    { intros; by apply view_updateP_auth_dfrac. }
    { apply dfrac_discard_update. }
  Qed.
  Lemma view_updateP_auth_unpersist a : ●V□ a ~~>: λ k, ∃ q, k = ●V{#q} a.
  Proof.
    eapply cmra_updateP_weaken.
    { eapply view_updateP_auth_dfrac, dfrac_undiscard_update. }
    naive_solver.
  Qed.

  Lemma view_updateP_both_unpersist a b : ●V□ a ⋅ ◯V b ~~>: λ k, ∃ q, k = ●V{#q} a ⋅ ◯V b.
  Proof.
    eapply cmra_updateP_weaken.
    { eapply cmra_updateP_op'.
      { eapply view_updateP_auth_unpersist. }
      by eapply cmra_update_updateP. }
    naive_solver.
  Qed.

  Lemma view_updateP_frag b P :
    (∀ a n bf, rel n a (b ⋅? bf) → ∃ b', P b' ∧ rel n a (b' ⋅? bf)) →
    ◯V b ~~>: λ k, ∃ b', k = ◯V b' ∧ P b'.
  Proof.
    intros Hup n. move => [[[dq ag] mbf| bf]|] [/=].
    - intros Hv (a0 & Ha0 & Hrel). rewrite Some_op_opM /= in Hrel.
      eapply (Hup _ _) in Hrel as (b' & Hb' & Hrel).
      eexists; split; first naive_solver.
      split; first done.
      eexists. split; first done. simpl. rewrite Some_op_opM /=. done.
    - intros a Hrel.
      apply (Hup _ _ (Some bf)) in Hrel as (b' & Hab' & Hrel).
      eexists; split; first naive_solver.
      esplit. simpl. done.
    - intros a Hrel.
      apply (Hup _ _ None) in Hrel as (b' & Hab' & Hrel).
      eexists; split; first naive_solver.
      esplit. simpl. done.
  Qed.

  Lemma view_update_frag b b' :
    (∀ a n bf, rel n a (b ⋅? bf) → rel n a (b' ⋅? bf)) →
    ◯V b ~~> ◯V b'.
  Proof.
    move=> Hup n [[[dq' ag] mbf| bf]|]; rewrite view_validN_eq /=.
    - rewrite !Some_op_opM /=. intros [Hdq [a' [? Hrel]]]. split; first done.
      exists a'. split; first done. by eapply Hup.
    - intros [a' ?]. eexists. apply (Hup _ n (Some bf)). done.
    - intros [a' ?]. eexists. apply (Hup _ n None). done.
  Qed.

  Lemma view_update_dfrac_alloc dq a b :
    (∀ n bf, from_option (rel n a) True bf → rel n a (b ⋅? bf)) →
    ●V{dq} a ~~> ●V{dq} a ⋅ ◯V b.
  Proof.
    move =>Hup n [[[p ag] mbf| bf]|] [/=].
    - intros ? (a0 & Hag & Hrel). split; simpl; [done|].
      exists a0; split; [done|]. revert Hrel.
      assert (to_agree a ≼{n} to_agree a0) as <-%to_agree_includedN.
      { by exists ag. }
      rewrite !left_id Some_op_opM /=. apply Hup.
    - intros ? (a0 & <-%(inj to_agree) & Hrel). split; simpl; [done|].
      exists a; split; [done|]. revert Hrel. apply (Hup _ (Some _)).
    - intros ? _. split; first done. exists a. split; first done.
      simpl. apply (Hup _ None). done.
  Qed.

  Lemma view_local_update a b0 b1 a' b0' b1' :
    (b0, b1) ~l~> (b0', b1') →
    (∀ n, view_rel_holds rel n a b0 → view_rel_holds rel n a' b0') →
    (●V a ⋅ ◯V b0, ●V a ⋅ ◯V b1) ~l~> (●V a' ⋅ ◯V b0', ●V a' ⋅ ◯V b1').
  Proof.
    move=> Hup Hrel n [[[qd ag] mbf| bf]|] /view_both_validN Hrel' [/=].
    - rewrite left_id -pair_op => /Some_dist_inj [/= H1q _].
      by destruct (id_free_r (DfracOwn 1) qd).
    - rewrite !left_id=> _. rewrite -Some_op. intros Hb0%(inj Some).
      destruct (Hup n (Some bf)) as [? Hb0']; [by eauto using view_rel_validN..|].
      split; [apply view_both_validN; by auto|]. simpl in *. by rewrite -assoc Hb0'.
    - rewrite !left_id. intros _ ?%(inj Some).
      destruct (Hup n None) as [? Hb0']; [by eauto using view_rel_validN..|].
      split; [apply view_both_validN; by auto|]. simpl in *. by rewrite Hb0'.
  Qed.

End cmra.

(** * Utilities to construct functors *)
(** Due to the dependent type [rel] in [view] we cannot actually define
instances of the functor structures [rFunctor] and [urFunctor]. Functors can
only be defined for instances of [view], like [auth]. To make it more convenient
to define functors for instances of [view], we define the map operation
[view_map] and a bunch of lemmas about it. *)
Definition view_map {SI : sidx} {A A' B B'}
    {rel : SI → A → B → Prop} {rel' : SI → A' → B' → Prop}
    (f : A → A') (g : B → B') (x : view rel) : view rel' :=
  match x with
  | ViewAuth a mb => ViewAuth (prod_map id (agree_map f) a) (g <$> mb)
  | ViewFrag b => ViewFrag (g b)
  end.
Lemma view_map_id {SI : sidx} {A B} {rel : SI → A → B → Prop} (x : view rel) :
  view_map id id x = x.
Proof. destruct x as [[]| ]; rewrite // /view_map /= agree_map_id option_fmap_id //. Qed.
Lemma view_map_compose {SI : sidx} {A A' A'' B B' B''}
    {rel : SI → A → B → Prop} {rel' : SI → A' → B' → Prop}
    {rel'' : SI → A'' → B'' → Prop}
    (f1 : A → A') (f2 : A' → A'') (g1 : B → B') (g2 : B' → B'') (x : view rel) :
  view_map (f2 ∘ f1) (g2 ∘ g1) x
  =@{view rel''} view_map f2 g2 (view_map (rel':=rel') f1 g1 x).
Proof. destruct x as [[]| ];  rewrite // /view_map /= agree_map_compose option_fmap_compose //. Qed.
Lemma view_map_ext {SI : sidx} {A A' B B' : ofe}
    {rel : SI → A → B → Prop} {rel' : SI → A' → B' → Prop}
    (f1 f2 : A → A') (g1 g2 : B → B')
    `{!NonExpansive f1, !NonExpansive g1} (x : view rel) :
  (∀ a, f1 a ≡ f2 a) → (∀ b, g1 b ≡ g2 b) →
  view_map f1 g1 x ≡@{view rel'} view_map f2 g2 x.
Proof.
  intros. destruct x as [[]| ]; simpl.
  - f_equiv; first by rewrite agree_map_ext. apply option_fmap_equiv_ext; eauto.
  - f_equiv. eauto.
Qed.
Global Instance view_map_ne {SI : sidx} {A A' B B' : ofe}
    {rel : SI → A → B → Prop} {rel' : SI → A' → B' → Prop}
    (f : A → A') (g : B → B') `{Hf : !NonExpansive f, Hg : !NonExpansive g} :
  NonExpansive (view_map (rel':=rel') (rel:=rel) f g).
Proof.
  intros n [o1 bf1|bf1] [o2 bf2|bf2] [Ho Hbf]; simpl in *.
  - apply (inj Some) in Ho. rewrite Ho Hbf. done.
  - exfalso. inversion Ho.
  - exfalso. inversion Ho.
  - apply (inj Some) in Hbf. rewrite Hbf. done.
Qed.

Definition viewO_map {SI : sidx} {A A' B B' : ofe}
    {rel : SI → A → B → Prop} {rel' : SI → A' → B' → Prop}
    (f : A -n> A') (g : B -n> B') : viewO rel -n> viewO rel' :=
  OfeMor (view_map f g).
Lemma viewO_map_ne {SI : sidx} {A A' B B' : ofe}
    {rel : SI → A → B → Prop} {rel' : SI → A' → B' → Prop} :
  NonExpansive2 (viewO_map (rel:=rel) (rel':=rel')).
Proof.
  intros n f f' Hf g g' Hg [[dq a] bf| bf]; split=> //=.
  - do 2 f_equiv. by apply agreeO_map_ne.
  - destruct bf; last done. simpl. f_equiv. auto.
  - f_equiv. auto.
Qed.

Lemma view_map_cmra_morphism {SI : sidx} {A A' B B'}
    {rel : view_rel A B} {rel' : view_rel A' B'}
    (f : A → A') (g : B → B') `{!NonExpansive f, !CmraMorphism g} :
  (∀ n a b, rel n a b → rel' n (f a) (g b)) →
  CmraMorphism (view_map (rel:=rel) (rel':=rel') f g).
Proof.
  intros Hrel. split.
  - apply _.
  - rewrite !view_validN_eq=> n [[dq a] bf| bf] /=;
      [|naive_solver eauto using cmra_morphism_validN].
    intros [? [a' [Hag ?]]]. split; [done|]. exists (f a'). split.
    + by rewrite -agree_map_to_agree -Hag.
    + destruct bf; simpl in *; by eauto.
  - intros [[dq a] bf|bf]; rewrite !view_pcore_eq /=.
    + rewrite !pair_pcore !agree_pcore /=. case: (pcore dq)=>[cdq|]; simpl.
      * do 2 f_equiv; first done. destruct bf; simpl; last done. rewrite cmra_morphism_pcore //.
      * destruct bf; simpl; last done. rewrite -cmra_morphism_pcore //.
        destruct (pcore c); done.
    + rewrite -cmra_morphism_pcore //. destruct (pcore bf); done.
  - intros [[dq1 ag1] bf1| bf1] [[dq2 ag2] bf2| bf2];
      rewrite !view_op_eq /=; f_equiv; by rewrite cmra_morphism_op.
Qed.
