From iris.si_logic Require Import bi.
From iris.bi Require Import monpred.
From iris.bi Require Import embedding.
From iris.base_logic Require Import bi.

(** * Embedding of si in uPred. *)
Section si_uPred.
  Context {M : ucmra}.

  (* Locally break the abstraction of siProp and uPred. *)
  Local Coercion siProp_holds : siProp >-> Funclass.
  Local Coercion uPred_holds : uPred >-> Funclass.

  Global Program Instance si_embed_upred : Embed siPropI (uPredI M) :=
    λ P, {| uPred_holds n x := P n |}.
  Solve Obligations with naive_solver eauto using siProp_closed.

  Global Instance si_embed_mono : Proper ((⊢) ==> (⊢)) (@embed siPropI _ _).
  Proof. intros ?? PQ. constructor => ??? /=. by apply PQ. Qed.

  Global Instance si_embed_ne : NonExpansive (@embed siPropI _ _).
  Proof. intros ??? EQ. constructor => ???? /=. by apply EQ. Qed.

  Program Definition si_unembed (P : uPred M) : siProp :=
    {| siProp_holds n := P n ε |}.
  Next Obligation. simpl. intros P n1 n2 ??. by eapply uPred_mono; eauto. Qed.
  Local Instance si_unembed_ne : NonExpansive si_unembed.
  Proof. intros ??? EQ. constructor => ??. apply EQ; [done|apply ucmra_unit_validN]. Qed.

  Lemma si_embed_unembed (P : siProp) : si_unembed (embed P) ≡ P.
  Proof. by constructor. Qed.

  Local Ltac unseal :=
    rewrite /bi_emp /= /uPred_emp /= ?uPred_pure_eq /=
            /bi_emp /= /siProp_emp /= ?siProp_pure_eq /=
            /bi_impl /= ?uPred_impl_eq
            /bi_impl /= ?siProp_impl_eq /=
            /bi_forall /= ?uPred_forall_eq /=
            /bi_forall /= ?siProp_forall_eq /=
            /bi_exist /= ?siProp_exist_eq
            /bi_exist /= ?uPred_exist_eq /=
            /bi_sep /= /siProp_sep ?siProp_and_eq
            /bi_sep /= ?uPred_sep_eq /=
            /bi_wand /= ?uPred_wand_eq
            /bi_wand /= /siProp_wand ?siProp_impl_eq /=
            /bi_persistently /= /siProp_persistently
            /bi_persistently /= ?uPred_persistently_eq.
  #[local] Ltac unseal' := constructor => ???; unseal.

  Definition siProp_embedding_mixin :
    BiEmbedMixin siPropI (uPredI M) si_embed_upred.
  Proof.
    split; try apply _.
    - intros P [EP]. constructor => ??. apply (EP _ ε).
      + apply ucmra_unit_validN.
      + by unseal.
    - intros PROP' IN P Q.
      rewrite -{2}(si_embed_unembed P) -{2}(si_embed_unembed Q).
      apply (f_equivI si_unembed).
    - by unseal'.
    - intros ??. unseal' => PQ ??. eapply PQ; [done..|by eapply cmra_validN_le].
    - intros A Φ. by unseal'.
    - intros A Φ. by unseal'.
    - intros P Q. unseal'. split.
      + intros []. exists ε. eexists. by rewrite left_id.
      + intros (?&?&?&?&?). split; auto.
    - intros P Q. unseal' => PQ ??.
      apply (PQ _ ε); [done|rewrite right_id; by eapply cmra_validN_le].
    - intros P. by unseal'.
  Qed.

  Global Instance siProp_bi_embed_upred : BiEmbed siPropI (uPredI M) :=
    {| bi_embed_mixin := siProp_embedding_mixin |}.
  Global Instance siProp_bi_embed_emp_upred : BiEmbedEmp siPropI (uPredI M).
  Proof. constructor. intros. by rewrite /bi_emp /= /uPred_emp uPred_pure_eq. Qed.
End si_uPred.

(** * Embeding of siProp in monPred *)
Section si_monPred.
  Context {I : biIndex} {M : ucmra}.

  Notation monPredI := (monPredI I (uPredI M)).

  Global Instance si_embed_monpred : Embed siPropI monPredI
    := embed_embed.

  Global Instance si_embed_monpred_mono :
    Proper ((⊢) ==> (⊢)) (@embed siPropI monPredI _) := embed_embed_mono.

  Global Instance si_embed_monpred_ne :
    NonExpansive (@embed siPropI monPredI _) := embed_embed_ne.

  Global Instance siProp_bi_embed_monpred :
    BiEmbed siPropI monPredI := embed_bi_embed.

  Global Instance siProp_bi_embed_emp_monpred :
    BiEmbedEmp siPropI monPredI := embed_embed_emp.
End si_monPred.
