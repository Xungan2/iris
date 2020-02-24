From stdpp Require Export sets coPset.
From iris.algebra Require Export cmra sets.
Set Default Proof Using "Type".

(** Union and disjoint union CMRAs for [coPset] (see [sets]). *)

(** Backwards compatibility for the union CMRA *)
Notation coPsetO := (setO coPset) (only parsing).
Notation coPsetR := (setR coPset) (only parsing).
Notation coPsetUR := (setUR coPset) (only parsing).

Notation coPset_op_union := set_op_union (only parsing).
Notation coPset_core_self := set_core_self (only parsing).
Notation coPset_included := set_included (only parsing).
Notation coPset_opM := set_opM (only parsing).
Notation coPset_update := set_update (only parsing).
Notation coPset_local_update := set_local_update (only parsing).

(** Backwards compatibility for the disjoint union CMRA *)
Notation coPset_disj := (set_disj coPset) (only parsing).
Notation CoPset X := (SetDisj X) (only parsing).
Notation CoPsetBot := SetDisjBot (only parsing).

Notation coPset_disjO := (set_disjO coPset) (only parsing).
Notation coPset_disjR := (set_disjR coPset) (only parsing).
Notation coPset_disjUR := (set_disjUR coPset) (only parsing).

Notation coPset_disj_included := set_disj_included (only parsing).
Notation coPset_disj_valid_inv_l := set_disj_valid_inv_l (only parsing).
Notation coPset_disj_union := set_disj_union (only parsing).
Notation coPset_disj_valid_op := set_disj_valid_op (only parsing).

Definition ucmra_mixin_of' A {Ac : ucmraT} (f : Ac → A) :
  UcmraMixin Ac := ucmra_mixin Ac.
Notation ucmra_mixin_of A :=
  ltac:(let H := eval hnf in (ucmra_mixin_of' A id) in exact H)
  (only parsing).
Notation cmra_of A := (CmraT A (cmra_mixin_of A)) (only parsing).
Notation ucmra_of A := (UcmraT A (ucmra_mixin_of A)) (only parsing).
Goal ucmra_of (set_disj coPset) = set_disjUR coPset.
Proof. done. Qed.

(* Here's one problem from `namespace_map`. *)
(* Replacing the notation for [coPsetUR] with a `Canonical Structure`
definition does not help. *)
Goal (ε : set_disj coPset) ≼ (ε : set_disj coPset).
Proof.
  (* The TC search for [CmraTotal ?A] considers [A := set_disjR
  coPset] but fails to consider [A := set_disjUR coPSet]. *)
  Fail by apply: cmra_core_mono.
  by apply: (cmra_core_mono(A:=set_disjUR coPset)).
  Unshelve. exact (SetDisj ∅).
Qed.

(* Problem based on a failure in `namespace_map`. The goal also fails
to typecheck if we replace [set_disj coPset] by [nat]. (The goal
typechecks in branch `swasey/sets`.) *)
Module Discrete_problem.
Record my_prod {A : Type} := MyProd { my_l : A; my_r : set_disj coPset }.
Arguments my_prod : clear implicits.
Arguments MyProd {_} _ _.
Definition my_inl {A : cmraT} (a : A) : my_prod A := MyProd a ε.
Section ofe.
  Context {A : ofeT}.
  Instance my_dist : Dist (my_prod A) := λ n x y,
    my_l x ≡{n}≡ my_l y ∧ my_r x = my_r y.
  Instance my_equiv : Equiv (my_prod A) := λ x y,
    my_l x ≡ my_l y ∧ my_r x = my_r y.
  Lemma my_prod_ofe_mixin : OfeMixin (my_prod A).
  Proof. by apply (iso_ofe_mixin (λ x, (my_l x, my_r x))). Qed.
  Canonical Structure my_prodO := OfeT (my_prod A) my_prod_ofe_mixin.
End ofe.
Arguments my_prodO : clear implicits.
Fail Goal ∀ {A : cmraT} (a : A), Discrete a → Discrete (my_inl a).
Goal ∀ {A : cmraT} (a : A), @Discrete A a → @Discrete (my_prodO A) (my_inl a).
Abort.
End Discrete_problem.

(* Here's another problem based on a failure in `namespace_map`. In
that file, we can't apply the smart constructor [CmraT] because, it
seems, Coq cannot infer an [OfeMixin] for [namespace_map A] which is a
record type isomorphic to [(A * set_disj coPset)]. The following may
be a red herring. *)
Section prod_cmra_coPset.
  Context {A : cmraT}.

  (* We can infer mixins for [A] and [set_disj positive]. *)
  Goal ofe_mixin (cmra_ofeO A) = ofe_mixin_of A.
  Proof. done. Qed.
  Goal ofe_mixin (set_disjO positive) = ofe_mixin_of (set_disj positive).
  Proof. done. Qed.

  (* We cannot infer the mixin for their product. *)
  Set Printing All.
  Fail Eval hnf in ofe_mixin_of (A * set_disj positive)%type.
  (*
    The command has indeed failed with message:
    In environment
    A : cmraT
    The term "@id (ofe_car ?Ac)" has type
    "forall _ : ofe_car ?Ac, ofe_car ?Ac" while it is expected to have type
    "forall _ : ofe_car ?Ac, prod (cmra_car A) (set_disj positive)".
  *)
  Unset Printing All.

  (* Aside...*)
  Eval hnf in ofe_mixin_of (cmra_ofeO A * set_disj positive)%type.

  (* We can infer a product mixin when the types are concrete. *)
  Eval hnf in ofe_mixin_of (nat * set_disj positive)%type.
End prod_cmra_coPset.
(* A guess: unification and canonical structures don't trigger
typeclass resolution (which seems to be triggered in an ad hoc
fashion) and that leads to problems. *)
(* A different guess: our smart constructors aren't smart enough. (They
look fine to me.) This seems to have nothing to do with defining a type
that assumes a canonical structure on one of its parameters (as
discussed in
[`ssreflect.v:313`](https://gitlab.com/coq/coq/-/blob/master/theories/ssr/ssreflect.v#L313)
and
[`ssrfun.v:85`](https://gitlab.com/coq/coq/-/blob/master/theories/ssr/ssrfun.v#L85)).
How does our canonical structure subclassing [cmraT <: ofeT] compare
to such things in ssr?
*)
