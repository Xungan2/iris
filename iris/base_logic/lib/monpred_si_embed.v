From iris.si_logic Require Import bi.
From iris.bi Require Import monpred embedding.
From iris.base_logic Require Import bi.
From iris.prelude Require Import options.

(** Embeding of [siProp] in [monPred] over [uPred]. *)
(** This is simply instantiating the embedding chain of [siProp] into [uPred]
  and then [monPred]. *)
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
