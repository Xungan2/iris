From stdpp Require Export sets.
From stdpp Require Import countable.
From stdpp Require Import propset boolset listset hashset.
From stdpp Require Import gmap coPset coGset.
From iris.algebra Require Export cmra.
From iris.algebra Require Import updates local_updates.
Set Default Proof Using "Type".

(** CMRAs for sets with union and disjoint union. *)

(** To define these CMRAs generically without breaking canonical
structures, we bundle the (mainly) typeclass instances used by the
CMRAs into canonical structures. These TC instances are defined
elsewhere, so we keep our `typeclass_instances` hints `Local`.

To use these CMRAs with a set implementation, define canonical
structures for

- [semi_setT] the union CMRA (suffix "U")

- [disjoint_setT] the disjoint union CMRA (suffix "D")

- [fresh_setT] disjoint union with fresh elements (suffix "DF")

The `std++` type [gset], for example, supports all three via [gsetU],
[gsetD], and [gsetDF]. *)

(** Union works with any [SemiSet]. *)
Structure semi_setT := SemiSetT {
  semi_set_elem : Type;
  semi_set_car :> Type;
  semi_set_elem_of : ElemOf semi_set_elem semi_set_car;
  semi_set_empty : Empty semi_set_car;
  semi_set_singleton : Singleton semi_set_elem semi_set_car;
  semi_set_union : Union semi_set_car;
  semi_set_mixin : SemiSet semi_set_elem semi_set_car;
}.
Arguments SemiSetT _ _ {_ _ _ _} _ : assert.
Add Printing Constructor semi_setT.
Local Hint Extern 0 (ElemOf _ _) =>
  eapply (@semi_set_elem_of _) : typeclass_instances.
Local Hint Extern 0 (Empty _) =>
  eapply (@semi_set_empty _) : typeclass_instances.
Local Hint Extern 0 (Singleton _ _) =>
  eapply (@semi_set_singleton _) : typeclass_instances.
Local Hint Extern 0 (Union _) =>
  eapply (@semi_set_union _) : typeclass_instances.
Local Hint Extern 0 (SemiSet _ _) =>
  eapply (@semi_set_mixin _) : typeclass_instances.
Arguments semi_set_elem : simpl never.
Arguments semi_set_car : simpl never.
Arguments semi_set_elem_of : simpl never.
Arguments semi_set_empty : simpl never.
Arguments semi_set_singleton : simpl never.
Arguments semi_set_union : simpl never.
Arguments semi_set_mixin : simpl never.

(** Disjoint union works with any [Set_] that has decidable membership
and disjointness.

For backwards compatibility, we also assume [LeibnizEquiv], i.e., that
set equivalence reflects Leibniz equality. With this assumption,
existing proofs about [C := coPset] and [C := gset K] that rely on [∀
X Y : C, (X ≡ Y) = (X = Y)] go through unchanged. Such proofs could,
in principle, be adjusted to use [leibniz_equiv], and the disjoint
union CMRA could certainly be adjusted to drop its [LeibnizEquiv]
assumption while preserving, mutatis mutandis, the present interface.
We do not bother because there are no sets in `std++` that have
decidable disjointness but lack [LeibnizEquiv]. *)
Record DisjointSetMixin A C `{ElemOf A C, Empty C, Singleton A C, Union C,
    Intersection C, Difference C} := {
  disjoint_set_mixin_set : Set_ A C;
  disjoint_set_mixin_elem_of_dec : RelDecision (∈@{C});
  disjoint_set_mixin_disjoint_dec : RelDecision (##@{C});
  disjoint_set_mixin_leibniz_equiv : LeibnizEquiv C;
}.
Structure disjoint_setT := DisjointSet {
  disjoint_set_elem : Type;
  disjoint_set_car :> Type;
  disjoint_set_elem_of : ElemOf disjoint_set_elem disjoint_set_car;
  disjoint_set_empty : Empty disjoint_set_car;
  disjoint_set_singleton : Singleton disjoint_set_elem disjoint_set_car;
  disjoint_set_union : Union disjoint_set_car;
  disjoint_set_intersection : Intersection disjoint_set_car;
  disjoint_set_difference : Difference disjoint_set_car;
  disjoint_set_mixin : DisjointSetMixin disjoint_set_elem disjoint_set_car;
}.
Arguments DisjointSet _ _ {_ _ _ _ _ _} _ : assert.
Add Printing Constructor disjoint_setT.
Local Hint Extern 0 (ElemOf _ _) =>
  eapply (@disjoint_set_elem_of _) : typeclass_instances.
Local Hint Extern 0 (Empty _) =>
  eapply (@disjoint_set_empty _) : typeclass_instances.
Local Hint Extern 0 (Singleton _ _) =>
  eapply (@disjoint_set_singleton _) : typeclass_instances.
Local Hint Extern 0 (Union _) =>
  eapply (@disjoint_set_union _) : typeclass_instances.
Local Hint Extern 0 (Intersection _) =>
  eapply (@disjoint_set_intersection _) : typeclass_instances.
Local Hint Extern 0 (Difference _) =>
  eapply (@disjoint_set_difference _) : typeclass_instances.
Arguments disjoint_set_elem : simpl never.
Arguments disjoint_set_car : simpl never.
Arguments disjoint_set_elem_of : simpl never.
Arguments disjoint_set_empty : simpl never.
Arguments disjoint_set_singleton : simpl never.
Arguments disjoint_set_union : simpl never.
Arguments disjoint_set_intersection : simpl never.
Arguments disjoint_set_difference : simpl never.
Arguments disjoint_set_mixin : simpl never.

Section disjoint_set_mixin.
  Context {C : disjoint_setT}.
  Notation M := (disjoint_set_mixin C).
  Lemma disjoint_set_set : Set_ (disjoint_set_elem C) C.
  Proof. apply (disjoint_set_mixin_set _ _ M). Qed.
  Lemma disjoint_set_elem_of_dec : RelDecision (∈@{C}).
  Proof. apply (disjoint_set_mixin_elem_of_dec _ _ M). Qed.
  Lemma disjoint_set_disjoint_dec : RelDecision (##@{C}).
  Proof. apply (disjoint_set_mixin_disjoint_dec _ _ M). Qed.
  Lemma disjoint_set_leibniz_equiv : LeibnizEquiv C.
  Proof. apply (disjoint_set_mixin_leibniz_equiv _ _ M). Qed.
End disjoint_set_mixin.
Local Existing Instances disjoint_set_set.
Local Existing Instances disjoint_set_elem_of_dec disjoint_set_disjoint_dec.
Local Existing Instances disjoint_set_leibniz_equiv.

(** The disjoint union CMRA has local updates for allocating fresh
elements. Axioms [Fresh] and [is_fresh] tie these updates to finite
sets of elements of an infinite type. *)
Record FreshSetMixin A C `{ElemOf A C, Fresh A C} := {
  fresh_set_mixin_is_fresh (X : C) : fresh X ∉ X;
}.

Structure fresh_setT := FreshSet {
  fresh_set_elem : Type;
  fresh_set_car :> Type;
  fresh_set_elem_of : ElemOf fresh_set_elem fresh_set_car;
  fresh_set_empty : Empty fresh_set_car;
  fresh_set_singleton : Singleton fresh_set_elem fresh_set_car;
  fresh_set_union : Union fresh_set_car;
  fresh_set_intersection : Intersection fresh_set_car;
  fresh_set_difference : Difference fresh_set_car;
  fresh_set_fresh : Fresh fresh_set_elem fresh_set_car;
  fresh_set_disjoint : DisjointSetMixin fresh_set_elem fresh_set_car;
  fresh_set_mixin : FreshSetMixin fresh_set_elem fresh_set_car;
}.
Arguments FreshSet _ _ {_ _ _ _ _ _ _} _ _ : assert.
Add Printing Constructor fresh_setT.
Local Hint Extern 0 (ElemOf _ _) =>
  eapply (@fresh_set_elem_of _) : typeclass_instances.
Local Hint Extern 0 (Empty _) =>
  eapply (@fresh_set_empty _) : typeclass_instances.
Local Hint Extern 0 (Singleton _ _) =>
  eapply (@fresh_set_singleton _) : typeclass_instances.
Local Hint Extern 0 (Union _) =>
  eapply (@fresh_set_union _) : typeclass_instances.
Local Hint Extern 0 (Intersection _) =>
  eapply (@fresh_set_intersection _) : typeclass_instances.
Local Hint Extern 0 (Difference _) =>
  eapply (@fresh_set_difference _) : typeclass_instances.
Local Hint Extern 0 (Fresh _ _) =>
  eapply (@fresh_set_fresh _) : typeclass_instances.
Arguments fresh_set_elem : simpl never.
Arguments fresh_set_car : simpl never.
Arguments fresh_set_elem_of : simpl never.
Arguments fresh_set_empty : simpl never.
Arguments fresh_set_singleton : simpl never.
Arguments fresh_set_union : simpl never.
Arguments fresh_set_intersection : simpl never.
Arguments fresh_set_difference : simpl never.
Arguments fresh_set_fresh : simpl never.
Arguments fresh_set_disjoint : simpl never.
Arguments fresh_set_mixin : simpl never.

Section fresh_mixin.
  Context {C : fresh_setT}.
  Lemma fresh_set_is_fresh X : fresh X ∉@{C} X.
  Proof. apply (fresh_set_mixin_is_fresh _ _ (fresh_set_mixin C)). Qed.
End fresh_mixin.

Canonical Structure fresh_to_disjoint_set (C : fresh_setT) : disjoint_setT :=
  DisjointSet _ _ (fresh_set_disjoint C).
Coercion fresh_to_disjoint_set : fresh_setT >-> disjoint_setT.

(** * The union CMRA *)
Section set.
  Context {C : semi_setT}.
  Implicit Types X Y : C.

  Canonical Structure setO := discreteO C.

  Instance set_valid : Valid C := λ _, True.
  Instance set_unit : Unit C := (∅ : C).
  Instance set_op : Op C := union.
  Instance set_pcore : PCore C := Some.

  Lemma set_op_union X Y : X ⋅ Y = X ∪ Y.
  Proof. done. Qed.
  Lemma set_core_self X : core X = X.
  Proof. done. Qed.
  Lemma set_included X Y : X ≼ Y ↔ X ⊆ Y.
  Proof.
    split.
    - intros [Z ->]. rewrite set_op_union. set_solver.
    - intros HY%subseteq_union. exists Y. by rewrite -{1}HY.
  Qed.

  Lemma set_ra_mixin : RAMixin C.
  Proof.
    apply ra_total_mixin; eauto.
    - solve_proper.
    - solve_proper.
    - done.
    - intros X1 X2 X3. by rewrite !set_op_union assoc.
    - intros X1 X2. by rewrite !set_op_union comm.
    - intros X. by rewrite set_core_self idemp.
  Qed.
  Canonical Structure setR := discreteR C set_ra_mixin.

  Global Instance set_cmra_discrete : CmraDiscrete setR.
  Proof. apply discrete_cmra_discrete. Qed.

  Lemma set_ucmra_mixin : UcmraMixin C.
  Proof. split. done. intros X. by rewrite set_op_union left_id. done. Qed.
  Canonical Structure setUR := UcmraT C set_ucmra_mixin.

  Global Instance set_core_id X : CoreId X.
  Proof. apply core_id_total. by rewrite set_core_self. Qed.

  Lemma set_opM X mY : X ⋅? mY ≡ X ∪ default ∅ mY.
  Proof. destruct mY; by rewrite /= ?right_id. Qed.
  Lemma set_opM_L `{!LeibnizEquiv C} X mY : X ⋅? mY = X ∪ default ∅ mY.
  Proof. unfold_leibniz. apply set_opM. Qed.

  Lemma set_update X Y : X ~~> Y.
  Proof. done. Qed.

  Lemma set_local_update X Y X' : X ⊆ X' → (X,Y) ~l~> (X',X').
  Proof.
    intros <-%subseteq_union.
    rewrite local_update_unital_discrete=> Z' _ ->.
    split. done. rewrite !set_op_union. set_solver-.
  Qed.
End set.

Arguments setO _ : clear implicits, assert.
Arguments setR _ : clear implicits, assert.
Arguments setUR _ : clear implicits, assert.

(** * The disjoint union CMRA *)
Inductive set_disj {C} := SetDisj (X : C) | SetDisjBot.
Arguments set_disj _ : clear implicits, assert.

Definition SetDisj_uninj `{Empty C} (X : set_disj C) : C :=
  match X with SetDisj X => X | SetDisjBot => ∅ end.
Arguments SetDisj_uninj {_ _} !_ / : simpl nomatch, assert.

Instance set_disj_eq_dec `{EqDecision C} : EqDecision (set_disj C).
Proof. solve_decision. Defined.
Instance set_disj_countable `{Countable C} : Countable (set_disj C).
Proof.
  apply (inj_countable' (λ X, if X is SetDisj X then Some X else None)
    (from_option SetDisj SetDisjBot)). by intros [].
Qed.

Section set_disj.
  Context {C : disjoint_setT}.

  Arguments op _ _ !_ !_ /.
  Arguments cmra_op _ !_ !_ /.
  Arguments ucmra_op _ !_ !_ /.

  Canonical Structure set_disjO := leibnizO (set_disj C).

  Instance set_disj_valid : Valid (set_disj C) := λ X,
    match X with SetDisj _ => True | SetDisjBot => False end.
  Instance set_disj_unit : Unit (set_disj C) := SetDisj ∅.
  Instance set_disj_op : Op (set_disj C) := λ X Y,
    match X, Y with
    | SetDisj X, SetDisj Y =>
      if decide (X ## Y) then SetDisj (X ∪ Y) else SetDisjBot
    | _, _ => SetDisjBot
    end.
  Instance set_disj_pcore : PCore (set_disj C) := λ _, Some ε.

  Ltac set_disj_solve :=
    repeat (simpl || case_decide);
    first [apply (f_equal SetDisj)|done|exfalso]; set_solver by eauto.

  Lemma set_disj_included X Y : SetDisj X ≼ SetDisj Y ↔ X ⊆ Y.
  Proof.
    split.
    - move=>[] [Z|] /=; try case_decide; inversion_clear 1; set_solver.
    - intros (Z&->&?)%subseteq_disjoint_union_L.
      exists (SetDisj Z). set_disj_solve.
  Qed.
  Lemma set_disj_valid_inv_l X Y :
    ✓ (SetDisj X ⋅ Y) → ∃ Y', Y = SetDisj Y' ∧ X ## Y'.
  Proof. destruct Y; repeat (simpl || case_decide); by eauto. Qed.
  Lemma set_disj_union X Y :
    X ##@{C} Y → SetDisj X ⋅ SetDisj Y = SetDisj (X ∪ Y).
  Proof. intros. by rewrite /= decide_True. Qed.
  Lemma set_disj_valid_op X Y : ✓ (SetDisj X ⋅ SetDisj Y) ↔ X ## Y.
  Proof. simpl. case_decide; by split. Qed.
  Lemma set_disj_valid_inv X Y :
    ✓ (X ⋅ Y) → ∃ X' Y', X = SetDisj X' ∧ Y = SetDisj Y' ∧ X' ## Y'.
  Proof. destruct X, Y=>//= /set_disj_valid_op. eauto. Qed.

  Lemma set_disj_ra_mixin : RAMixin (set_disj C).
  Proof.
    apply ra_total_mixin; eauto.
    - intros [?|]; destruct 1; set_disj_solve.
    - by constructor.
    - by destruct 1.
    - intros [X1|] [X2|] [X3|]; set_disj_solve.
    - intros [X1|] [X2|]; set_disj_solve.
    - intros [X|]; set_disj_solve.
    - exists (SetDisj ∅); set_disj_solve.
    - intros [X1|] [X2|]; set_disj_solve.
  Qed.
  Canonical Structure set_disjR := discreteR (set_disj C) set_disj_ra_mixin.

  Global Instance set_disj_cmra_discrete : CmraDiscrete set_disjR.
  Proof. apply discrete_cmra_discrete. Qed.

  Lemma set_disj_ucmra_mixin : UcmraMixin (set_disj C).
  Proof. split; try apply _ || done. intros [X|]; set_disj_solve. Qed.
  Canonical Structure set_disjUR := UcmraT (set_disj C) set_disj_ucmra_mixin.

  Arguments op _ _ _ _ : simpl never.

  Lemma set_disj_alloc_updateP_strong P (Q : set_disj C → Prop) X :
    (∀ Y, X ⊆ Y → ∃ j, j ∉ Y ∧ P j) →
    (∀ i, i ∉ X → P i → Q (SetDisj ({[i]} ∪ X))) →
    SetDisj X ~~>: Q.
  Proof.
    intros Hfresh HQ.
    apply cmra_discrete_updateP=> ? /set_disj_valid_inv_l [Y [->?]].
    destruct (Hfresh (X ∪ Y)) as (i&?&?); first set_solver.
    exists (SetDisj ({[ i ]} ∪ X)); split.
    - apply HQ; set_solver by eauto.
    - apply set_disj_valid_op. set_solver by eauto.
  Qed.
  Lemma set_disj_alloc_updateP_strong' P X :
    (∀ Y, X ⊆ Y → ∃ j, j ∉ Y ∧ P j) →
    SetDisj X ~~>: λ Y, ∃ i, Y = SetDisj ({[ i ]} ∪ X) ∧ i ∉ X ∧ P i.
  Proof. eauto using set_disj_alloc_updateP_strong. Qed.

  Lemma set_disj_alloc_empty_updateP_strong P (Q : set_disj C → Prop) :
    (∀ Y : C, ∃ j, j ∉ Y ∧ P j) →
    (∀ i, P i → Q (SetDisj {[i]})) → SetDisj ∅ ~~>: Q.
  Proof.
    intros. apply (set_disj_alloc_updateP_strong P); eauto.
    intros i. rewrite right_id_L. auto.
  Qed.
  Lemma set_disj_alloc_empty_updateP_strong' P :
    (∀ Y : C, ∃ j, j ∉ Y ∧ P j) →
    SetDisj ∅ ~~>: λ Y, ∃ i, Y = SetDisj {[ i ]} ∧ P i.
  Proof. eauto using set_disj_alloc_empty_updateP_strong. Qed.

  Lemma set_disj_dealloc_local_update X Y :
    (SetDisj X, SetDisj Y) ~l~> (SetDisj (X ∖ Y), SetDisj ∅).
  Proof.
    apply local_update_total_valid=> _ _ /set_disj_included HYX.
    rewrite local_update_unital_discrete=> -[Xf|] _ /leibniz_equiv_iff //=.
    rewrite {1}/op /=. destruct (decide _) as [HXf|]; [intros[= ->]|done].
    by rewrite difference_union_distr_l_L
      difference_diag_L !left_id_L difference_disjoint_L.
  Qed.
  Lemma set_disj_dealloc_empty_local_update X Z :
    (SetDisj Z ⋅ SetDisj X, SetDisj Z) ~l~> (SetDisj X, SetDisj ∅).
  Proof.
    apply local_update_total_valid=> /set_disj_valid_op HZX _ _.
    assert (X = (Z ∪ X) ∖ Z) as HX by set_solver.
    rewrite set_disj_union // {2}HX. apply set_disj_dealloc_local_update.
  Qed.
  Lemma set_disj_dealloc_op_local_update X Y Z :
    (SetDisj Z ⋅ SetDisj X, SetDisj Z ⋅ SetDisj Y) ~l~> (SetDisj X, SetDisj Y).
  Proof.
    rewrite -{2}(left_id_L ε _ (SetDisj Y)).
    apply op_local_update_frame, set_disj_dealloc_empty_local_update.
  Qed.

  Lemma set_disj_alloc_op_local_update X Y Z :
    Z ## X →
    (SetDisj X, SetDisj Y) ~l~>
    (SetDisj Z ⋅ SetDisj X, SetDisj Z ⋅ SetDisj Y).
  Proof.
    intros. apply op_local_update_discrete. by rewrite set_disj_valid_op.
  Qed.
  Lemma set_disj_alloc_local_update X Y Z :
    Z ## X → (SetDisj X, SetDisj Y) ~l~> (SetDisj (Z ∪ X), SetDisj (Z ∪ Y)).
  Proof.
    intros. apply local_update_total_valid=> _ _ /set_disj_included ?.
    rewrite -!set_disj_union //; last set_solver.
    auto using set_disj_alloc_op_local_update.
  Qed.
  Lemma set_disj_alloc_empty_local_update X Z :
    Z ## X → (SetDisj X, SetDisj ∅) ~l~> (SetDisj (Z ∪ X), SetDisj Z).
  Proof.
    intros. rewrite -{2}(right_id_L _ union Z).
    by apply set_disj_alloc_local_update.
  Qed.

  (** * The [SetDisj_uninj] operation *)
  Lemma SetDisj_uninj_op X Y :
    ✓ (X ⋅ Y) → SetDisj_uninj (X ⋅ Y) = SetDisj_uninj X ∪ SetDisj_uninj Y.
  Proof.
    intros (?&?&->&->&?)%set_disj_valid_inv. by rewrite set_disj_union.
  Qed.
End set_disj.

Arguments set_disjO _ : clear implicits, assert.
Arguments set_disjR _ : clear implicits, assert.
Arguments set_disjUR _ : clear implicits, assert.

(** Local updates for fresh elements. *)
Section fresh_updates.
  Context {C : fresh_setT}.

  Lemma set_disj_alloc_updateP (Q : set_disj C → Prop) X :
    (∀ i, i ∉ X → Q (SetDisj ({[i]} ∪ X))) → SetDisj X ~~>: Q.
  Proof.
    intro. eapply set_disj_alloc_updateP_strong with (λ _, True); eauto.
    intros Y ?. exists (fresh Y). split. apply fresh_set_is_fresh. done.
  Qed.
  Lemma set_disj_alloc_updateP' (X : C) :
    SetDisj X ~~>: λ Y, ∃ i, Y = SetDisj ({[ i ]} ∪ X) ∧ i ∉ X.
  Proof. eauto using set_disj_alloc_updateP. Qed.

  Lemma set_disj_alloc_empty_updateP (Q : set_disj C → Prop) :
    (∀ i, Q (SetDisj {[i]})) → SetDisj ∅ ~~>: Q.
  Proof.
    intro. apply set_disj_alloc_updateP. intros i. rewrite right_id_L. auto.
  Qed.
  Lemma set_disj_alloc_empty_updateP' :
    SetDisj (∅ : C) ~~>: λ Y, ∃ i, Y ≡ SetDisj {[ i ]}.
  Proof. eauto using set_disj_alloc_empty_updateP. Qed.
End fresh_updates.

(** * Bundle some sets *)
Lemma propset_semi_set_mixin {A} : SemiSet A (propset A).
Proof. apply _. Qed.
Canonical Structure propsetU A := SemiSetT A _ propset_semi_set_mixin.

Section boolset.
  Context `{EqDecision A}.

  Lemma boolset_semi_set_mixin : SemiSet A (boolset A).
  Proof. apply _. Qed.
  Canonical Structure boolsetU := SemiSetT _ _ boolset_semi_set_mixin.
End boolset.
Arguments boolsetU _ {_} : assert.

Lemma listset_semi_set_mixin {A} : SemiSet A (listset A).
Proof. apply _. Qed.
Canonical Structure listsetU A := SemiSetT A _ listset_semi_set_mixin.

(** TODO: [hashset] could presumably satisfy [DisjointSetMixin]. *)
Section hashset.
  Context `{EqDecision A} (hash : A → Z).

  Lemma hashset_semi_set_mixin : SemiSet A (hashset hash).
  Proof. apply _. Qed.
  Canonical Structure hashsetU := SemiSetT _ _ hashset_semi_set_mixin.
End hashset.
Arguments hashsetU {_ _} _ : assert.

Section gset.
  Context `{Countable K}.

  Lemma gset_semi_set_mixin : SemiSet K (gset K).
  Proof. apply _. Qed.
  Canonical Structure gsetU := SemiSetT _ _ gset_semi_set_mixin.

  Lemma gset_disjoint_set_mixin : DisjointSetMixin K (gset K).
  Proof. split; apply _. Qed.
  Canonical Structure gsetD := DisjointSet _ _ gset_disjoint_set_mixin.

  Lemma gset_fresh_set_mixin `{Infinite K} : FreshSetMixin K (gset K).
  Proof. split. exact is_fresh. Qed.
  Canonical Structure gsetDF `{Infinite K} :=
    FreshSet _ _ gset_disjoint_set_mixin gset_fresh_set_mixin.
End gset.
Arguments gsetU _ {_ _} : assert.
Arguments gsetD _ {_ _} : assert.
Arguments gsetDF _ {_ _ _} : assert.

Lemma coPset_semi_set_mixin : SemiSet positive coPset.
Proof. apply _. Qed.
Canonical Structure coPsetU := SemiSetT _ _ coPset_semi_set_mixin.

Lemma coPset_disjoint_set_mixin : DisjointSetMixin positive coPset.
Proof. split; apply _. Qed.
Canonical Structure coPsetD := DisjointSet _ _ coPset_disjoint_set_mixin.

Section coGset.
  Local Set Default Proof Using "Type*".
  Context `{Countable A, Infinite A}.

  Lemma coGset_semi_set_mixin : SemiSet A (coGset A).
  Proof. apply _. Qed.
  Canonical Structure coGsetU := SemiSetT _ _ coGset_semi_set_mixin.

  Lemma coGset_disjoint_set_mixin : DisjointSetMixin A (coGset A).
  Proof. split; apply _. Qed.
  Canonical Structure coGsetD := DisjointSet _ _ coGset_disjoint_set_mixin.
End coGset.
Arguments coGsetU _ {_ _ _} : assert.
Arguments coGsetD _ {_ _ _} : assert.
