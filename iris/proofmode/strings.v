From iris.prelude Require Import options.
From stdpp Require Export strings.

(** * Support for Arbitrary String types

    This file implements a thin canonical structure wrapper to allow IPM tactics
    to receive any string type that can be converted to Coq's [string] type. *)

Class to_str (X : Type) := ToStr {
    to_str_str : X -> string
  }.
Global Arguments ToStr [_]%_type_scope _.
Global Arguments to_str_str {_} {_}.
Add Printing Constructor to_str.

(** Default instance for Coq's [string] type.  *)
Global Instance string_to_str : to_str string := ToStr (fun (s : string) => s).

Local Definition to_str_inst (X : Type) (inst : to_str X) := inst.

Ltac to_str_ty_inst ty :=
  let inst := open_constr:(@to_str_inst ty ltac:(typeclasses eauto)) in
  let inst := eval lazy head beta delta [to_str_inst] in inst in
  let inst := constr:(inst) in
  inst.
Ltac to_str_inst t :=
  let ty := type of t in
  to_str_ty_inst ty.

(** [is_str t] succeeds if the type of [t] has a [to_str] instance.
    It cannot be used in tactics returning constrs.
    Use [is_str_constr] instead. *)
Ltac is_str t :=
  assert_succeeds (let _ := to_str_inst t in idtac).

(** [is_str_constr t] returns [to_str_str t] if there exists [TS] such that [t :
    to_str_ty TS]. Otherwise it returns [t] unchanged.

    We make use of the fact that [match]es returning constrs do not introduce
    introduce backtracking points but do allow internal backtracking. *)
Ltac is_str_constr t :=
  match True with
  | _ =>
      let inst := to_str_inst t in
      open_constr:(@to_str_str _ inst t)
  | _ => t
  end.

(** A version of stdpp's [String.words] compatible with [to_str]. *)
Local Definition to_str_words_list `{!to_str X} (ls : list X) :=
  to_str_str <$> ls.
Ltac to_str_words s :=
  match type of s with
  | list _ => eval vm_compute in (to_str_words_list s)
  | _ => eval vm_compute in (String.words (to_str_str s))
  end.
