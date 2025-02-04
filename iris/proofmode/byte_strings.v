(** Importing this module switches the proofmode from regular strings
to byte strings. This file exists primarily for testing purposes;
it can change or even disappear entirely in the future. *)
From Coq.Strings Require Import Byte.
From Coq.Strings Require String.
From iris.proofmode Require Import strings.
From iris.prelude Require Import options.

Notation byte_string := (@list Byte.byte) (only parsing).
Definition parse_string (s: list Byte.byte) : byte_string := id s.
Definition print_string (s: byte_string) : list Byte.byte := id s.
Declare Scope byte_string_scope.
String Notation byte_string parse_string print_string : byte_string_scope.
Global Open Scope byte_string_scope.
Delimit Scope byte_string_scope with bs.

Definition bs_to_string (s : byte_string) : String.string :=
  List.fold_right (fun b s => String (Ascii.ascii_of_byte b) s) String.EmptyString s.
Global Instance byte_string_to_str : IpmToStr byte_string := ToStr bs_to_string.
