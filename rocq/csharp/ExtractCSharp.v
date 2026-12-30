(** Extraction of the interpreter to JSON, for [rocq2cs.py] to turn into C#.

    Rocq has no C# back end.  Its JSON extraction prints the same intermediate
    program that the OCaml back end prints, with types, so the translator only
    has to deal with that small language.

    The directives below are trusted, like those of [Extract.v], and say the
    same things: [nat] is a machine integer ([long]), [N], [Z] and [positive]
    are [BigInteger], strings are strings of bytes, [phys_eq] is reference
    equality.  Each names a method of [Runtime.cs]. *)

From Stdlib Require Import List String Ascii Bool Arith NArith ZArith Extraction.
From Obj3 Require Import Util Core.Basic Front.Builtins Front.Top Front.Commands.

(* The constructor names are known to the translator. *)
Extract Inductive nat => "long" ["nat:O" "nat:S"].
Extract Inductive positive => "BigInteger" ["pos:I" "pos:O" "pos:H"].
Extract Inductive N => "BigInteger" ["N:0" "N:pos"].
Extract Inductive Z => "BigInteger" ["Z:0" "Z:pos" "Z:neg"].
Extract Inductive ascii => "char" ["ascii:Ascii"].
Extract Inductive string => "string" ["str:Empty" "str:Cons"].

Extract Constant phys_eq => "Rt.PhysEq".

(* The browser records fewer steps, to bound memory. *)
Extract Constant Core.Rewrite.record_max => "Rt.RecordMax".

(* nat *)
Extract Constant Nat.add => "Rt.NatAdd".
Extract Constant Nat.pred => "Rt.NatPred".
Extract Constant Nat.sub => "Rt.NatSub".
Extract Constant Nat.mul => "Rt.NatMul".
Extract Constant Nat.max => "Rt.NatMax".
Extract Constant Nat.min => "Rt.NatMin".
Extract Constant Nat.eqb => "Rt.NatEqb".
Extract Constant Nat.leb => "Rt.NatLeb".
Extract Constant Nat.ltb => "Rt.NatLtb".
Extract Constant Nat.compare => "Rt.NatCompare".
Extract Constant Nat.div2 => "Rt.NatDiv2".

(* positive *)
Extract Constant Pos.add => "Rt.PosAdd".
Extract Constant Pos.succ => "Rt.PosSucc".
Extract Constant Pos.pred => "Rt.PosPred".
Extract Constant Pos.sub => "Rt.PosSub".
Extract Constant Pos.mul => "Rt.PosMul".
Extract Constant Pos.min => "Rt.PosMin".
Extract Constant Pos.max => "Rt.PosMax".
Extract Constant Pos.compare => "Rt.PosCompare".
Extract Constant Pos.compare_cont => "Rt.PosCompareCont".
Extract Constant Pos.eqb => "Rt.PosEqb".

(* N *)
Extract Constant N.add => "Rt.NAdd".
Extract Constant N.succ => "Rt.NSucc".
Extract Constant N.pred => "Rt.NPred".
Extract Constant N.sub => "Rt.NSub".
Extract Constant N.mul => "Rt.NMul".
Extract Constant N.min => "Rt.NMin".
Extract Constant N.max => "Rt.NMax".
Extract Constant N.div => "Rt.NDiv".
Extract Constant N.modulo => "Rt.NModulo".
Extract Constant N.div_eucl => "Rt.NDivEucl".
Extract Constant N.eqb => "Rt.NEqb".
Extract Constant N.leb => "Rt.NLeb".
Extract Constant N.ltb => "Rt.NLtb".
Extract Constant N.compare => "Rt.NCompare".
Extract Constant N.shiftl => "Rt.NShiftl".
Extract Constant N.shiftr => "Rt.NShiftr".
Extract Constant N.gcd => "Rt.NGcd".
Extract Constant N.of_nat => "Rt.NOfNat".
Extract Constant N.to_nat => "Rt.NToNat".

(* Z *)
Extract Constant Z.add => "Rt.ZAdd".
Extract Constant Z.succ => "Rt.ZSucc".
Extract Constant Z.pred => "Rt.ZPred".
Extract Constant Z.sub => "Rt.ZSub".
Extract Constant Z.mul => "Rt.ZMul".
Extract Constant Z.opp => "Rt.ZOpp".
Extract Constant Z.abs => "Rt.ZAbs".
Extract Constant Z.min => "Rt.ZMin".
Extract Constant Z.max => "Rt.ZMax".
Extract Constant Z.div => "Rt.ZDiv".
Extract Constant Z.modulo => "Rt.ZModulo".
Extract Constant Z.eqb => "Rt.ZEqb".
Extract Constant Z.leb => "Rt.ZLeb".
Extract Constant Z.ltb => "Rt.ZLtb".
Extract Constant Z.compare => "Rt.ZCompare".
Extract Constant Z.of_N => "Rt.ZOfN".
Extract Constant Z.abs_N => "Rt.ZAbsN".
Extract Constant Z.shiftl => "Rt.ZShiftl".
Extract Constant Z.shiftr => "Rt.ZShiftr".
Extract Constant Z.gcd => "Rt.ZGcd".
Extract Constant Z.of_nat => "Rt.ZOfNat".
Extract Constant Z.to_nat => "Rt.ZToNat".

(* lists, characters and strings *)
Extract Constant List.length => "Rt.Length".
Extract Constant Ascii.eqb => "Rt.CharEqb".
Extract Constant N_of_ascii => "Rt.NOfChar".
Extract Constant String.eqb => "Rt.StrEqb".
Extract Constant String.compare => "Rt.StrCompare".
Extract Constant String.length => "Rt.StrLength".
Extract Constant String.append => "Rt.StrAppend".
Extract Constant String.concat => "Rt.StrConcat".
Extract Constant String.prefix => "Rt.StrPrefix".
Extract Constant String.get => "Rt.StrGet".
Extract Constant String.substring => "Rt.StrSubstring".
Extract Constant String.list_ascii_of_string => "Rt.CharsOfStr".
Extract Constant String.string_of_list_ascii => "Rt.StrOfChars".

Extraction Language JSON.
Set Extraction Output Directory ".".
Extraction "obj3_core.json" init_top init_io after_prelude table_map start_file run_command
  finished take_output.
