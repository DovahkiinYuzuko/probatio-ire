import Lean.Data.Json
import Probatio.IntervalSoundness
import Probatio.DBMSoundness

open Lean
open Probatio.Interval
open Probatio.DBM

namespace Probatio.Kernel

private def parseIntStr (s : String) : Except String Int :=
  match s.toInt? with
  | some v => .ok v
  | none => .error s!"invalid integer string: {s}"

private def parseIntJson (j : Json) : Except String Int :=
  match j with
  | .str s => parseIntStr s
  | .num n =>
    if n.exponent = 0 then .ok n.mantissa
    else .error s!"expected integer number, got exponent {n.exponent}"
  | _ => .error "expected integer string or number"

private def statusToString : OpStatus → String
  | .proved => "PROVED"
  | .runtimeChecked => "RUNTIME_CHECKED"
  | .alwaysOverflow => "ALWAYS_OVERFLOW"
  | .alwaysDivZero => "ALWAYS_DIV_ZERO"

private def parseStatus (s : String) : Except String OpStatus :=
  match s with
  | "PROVED" => .ok .proved
  | "RUNTIME_CHECKED" => .ok .runtimeChecked
  | "ALWAYS_OVERFLOW" => .ok .alwaysOverflow
  | "ALWAYS_DIV_ZERO" => .ok .alwaysDivZero
  | _ => .error s!"unknown status: {s}"

private def parseCmpOp (s : String) : Except String CmpOp :=
  match s with
  | "==" => .ok .eq
  | "!=" => .ok .ne
  | "<" => .ok .lt
  | "<=" => .ok .le
  | ">" => .ok .gt
  | ">=" => .ok .ge
  | _ => .error s!"unknown comparison op: {s}"

private def parseBinArithOp (s : String) : Except String BinArithOp :=
  match s with
  | "+" | "add" => .ok .add
  | "-" | "sub" => .ok .sub
  | "*" | "mul" => .ok .mul
  | "/" | "div" => .ok .div
  | "%" | "mod" => .ok .mod
  | _ => .error s!"unknown binary arithmetic op: {s}"

private def intervalToJson : Interval → Json
  | .bot => Json.mkObj [("bottom", Json.bool true)]
  | .range lo hi =>
    Json.mkObj [
      ("bottom", Json.bool false),
      ("lo", Json.str (toString lo)),
      ("hi", Json.str (toString hi))
    ]

private def parseIntervalJson (j : Json) : Except String Interval := do
  let isBot ←
    match j.getObjVal? "bottom" with
    | .ok (.bool b) => pure b
    | .ok _ => throw "field 'bottom' must be bool"
    | .error _ => throw "missing required field 'bottom'"
  if isBot then
    pure .bot
  else
    let loJ ← j.getObjVal? "lo"
    let hiJ ← j.getObjVal? "hi"
    let lo ← parseIntJson loJ
    let hi ← parseIntJson hiJ
    if lo > hi then
      throw s!"invalid interval: lo ({lo}) > hi ({hi})"
    pure (.range lo hi)

private def parseIntListJson (j : Json) : Except String (List Int) := do
  let arr ← j.getArr?
  let mut out : List Int := []
  for elem in arr do
    let v ← parseIntJson elem
    out := v :: out
  pure out.reverse

private def parseNatJson (j : Json) : Except String Nat := do
  let v ← parseIntJson j
  if v < 0 then throw s!"expected non-negative integer, got {v}"
  pure v.toNat

private def envToJson (e : Env) : Json :=
  let valsArr := e.vals.toArray.map fun (v, iv) =>
    Json.mkObj [("var", Json.num v), ("iv", intervalToJson iv)]
  let diffsArr := e.diffs.toArray.map fun (dk, c) =>
    Json.mkObj [
      ("x", Json.num dk.x),
      ("y", Json.num dk.y),
      ("c", Json.str (toString c))
    ]
  Json.mkObj [
    ("unreachable", Json.bool e.unreachable),
    ("vals", Json.arr valsArr),
    ("diffs", Json.arr diffsArr)
  ]

private def parseValsJson (j : Json) : Except String (List (Nat × Interval)) := do
  let arr ← j.getArr?
  let mut out : List (Nat × Interval) := []
  let mut seen : List Nat := []
  for elem in arr do
    let v ← parseNatJson (← elem.getObjVal? "var")
    if seen.contains v then
      throw s!"duplicate var id {v} in vals"
    seen := v :: seen
    let iv ← parseIntervalJson (← elem.getObjVal? "iv")
    out := (v, iv) :: out
  pure out.reverse

private def parseDiffsJson (j : Json) : Except String (List (DiffKey × Int)) := do
  let arr ← j.getArr?
  let mut out : List (DiffKey × Int) := []
  let mut seen : List DiffKey := []
  for elem in arr do
    let x ← parseNatJson (← elem.getObjVal? "x")
    let y ← parseNatJson (← elem.getObjVal? "y")
    let dk : DiffKey := ⟨x, y⟩
    if seen.contains dk then
      throw s!"duplicate diff key ({x}, {y}) in diffs"
    seen := dk :: seen
    let c ← parseIntJson (← elem.getObjVal? "c")
    out := (dk, c) :: out
  pure out.reverse

private def parseEnvJson (j : Json) : Except String Env := do
  let unr ←
    match j.getObjVal? "unreachable" with
    | .ok (.bool b) => pure b
    | .ok _ => throw "field 'unreachable' must be bool"
    | .error _ => throw "missing required field 'unreachable'"
  if unr then
    pure botEnv
  else
    let vals ← parseValsJson (← j.getObjVal? "vals")
    let diffs ← parseDiffsJson (← j.getObjVal? "diffs")
    pure { unreachable := false, vals := vals, diffs := diffs }

/-- Decode `CertStmt` with explicit recursion depth fuel (avoids `partial def`). -/
private def parseCertStmtFuel : Nat → Json → Except String CertStmt
  | 0, _ => throw "CertStmt nesting exceeds depth limit"
  | fuel + 1, j => do
    let kind ← j.getObjValAs? String "kind"
    match kind with
    | "skip" => pure .skip
    | "assign_const" =>
      let dst ← parseNatJson (← j.getObjVal? "dst")
      let val ← parseIntJson (← j.getObjVal? "val")
      pure (.assignConst dst val)
    | "assign_var" =>
      let dst ← parseNatJson (← j.getObjVal? "dst")
      let src ← parseNatJson (← j.getObjVal? "src")
      pure (.assignVar dst src)
    | "assign_binop" =>
      let dst ← parseNatJson (← j.getObjVal? "dst")
      let op ← parseBinArithOp (← j.getObjValAs? String "op")
      let lhs ← parseNatJson (← j.getObjVal? "lhs")
      let rhs ← parseNatJson (← j.getObjVal? "rhs")
      let claimed ← parseStatus (← j.getObjValAs? String "claimed")
      pure (.assignBinOp dst op lhs rhs claimed)
    | "assign_neg" =>
      let dst ← parseNatJson (← j.getObjVal? "dst")
      let src ← parseNatJson (← j.getObjVal? "src")
      let claimed ← parseStatus (← j.getObjValAs? String "claimed")
      pure (.assignNeg dst src claimed)
    | "seq" =>
      let s1 ← parseCertStmtFuel fuel (← j.getObjVal? "s1")
      let s2 ← parseCertStmtFuel fuel (← j.getObjVal? "s2")
      pure (.seq s1 s2)
    | "ite_cmp" =>
      let op ← parseCmpOp (← j.getObjValAs? String "op")
      let lhs ← parseNatJson (← j.getObjVal? "lhs")
      let rhs ← parseNatJson (← j.getObjVal? "rhs")
      let thenB ← parseCertStmtFuel fuel (← j.getObjVal? "then")
      let elseB ← parseCertStmtFuel fuel (← j.getObjVal? "else")
      pure (.iteCmp op lhs rhs thenB elseB)
    | "while_cmp" =>
      let op ← parseCmpOp (← j.getObjValAs? String "op")
      let lhs ← parseNatJson (← j.getObjVal? "lhs")
      let rhs ← parseNatJson (← j.getObjVal? "rhs")
      let headInv ← parseEnvJson (← j.getObjVal? "head_inv")
      let body ← parseCertStmtFuel fuel (← j.getObjVal? "body")
      pure (.whileCmp op lhs rhs headInv body)
    | other => throw s!"unknown CertStmt kind: {other}"

private def handleInterval (j : Json) : Except String Json := do
  let op ← j.getObjValAs? String "op"
  match op with
  | "neg" =>
    let a ← parseIntervalJson (← j.getObjVal? "a")
    let (res, st) := neg a
    pure (Json.mkObj [("ok", true), ("res", intervalToJson res), ("status", statusToString st)])
  | "add" =>
    let a ← parseIntervalJson (← j.getObjVal? "a")
    let b ← parseIntervalJson (← j.getObjVal? "b")
    let (res, st) := add a b
    pure (Json.mkObj [("ok", true), ("res", intervalToJson res), ("status", statusToString st)])
  | "sub" =>
    let a ← parseIntervalJson (← j.getObjVal? "a")
    let b ← parseIntervalJson (← j.getObjVal? "b")
    let (res, st) := sub a b
    pure (Json.mkObj [("ok", true), ("res", intervalToJson res), ("status", statusToString st)])
  | "mul" =>
    let a ← parseIntervalJson (← j.getObjVal? "a")
    let b ← parseIntervalJson (← j.getObjVal? "b")
    let (res, st) := mul a b
    pure (Json.mkObj [("ok", true), ("res", intervalToJson res), ("status", statusToString st)])
  | "div" =>
    let a ← parseIntervalJson (← j.getObjVal? "a")
    let b ← parseIntervalJson (← j.getObjVal? "b")
    let (res, st) := div a b
    pure (Json.mkObj [("ok", true), ("res", intervalToJson res), ("status", statusToString st)])
  | "mod" =>
    let a ← parseIntervalJson (← j.getObjVal? "a")
    let b ← parseIntervalJson (← j.getObjVal? "b")
    let (res, st) := mod a b
    pure (Json.mkObj [("ok", true), ("res", intervalToJson res), ("status", statusToString st)])
  | "join" =>
    let a ← parseIntervalJson (← j.getObjVal? "a")
    let b ← parseIntervalJson (← j.getObjVal? "b")
    pure (Json.mkObj [("ok", true), ("res", intervalToJson (join a b))])
  | "meet" =>
    let a ← parseIntervalJson (← j.getObjVal? "a")
    let b ← parseIntervalJson (← j.getObjVal? "b")
    pure (Json.mkObj [("ok", true), ("res", intervalToJson (meet a b))])
  | "narrow_compare" =>
    let cmp ← j.getObjValAs? String "cmp"
    let a ← parseIntervalJson (← j.getObjVal? "a")
    let b ← parseIntervalJson (← j.getObjVal? "b")
    let ((tl, tr), (fl, fr)) := narrowCompare cmp a b
    pure (Json.mkObj [
      ("ok", true),
      ("true_l", intervalToJson tl),
      ("true_r", intervalToJson tr),
      ("false_l", intervalToJson fl),
      ("false_r", intervalToJson fr)
    ])
  | "widen" =>
    let a ← parseIntervalJson (← j.getObjVal? "a")
    let b ← parseIntervalJson (← j.getObjVal? "b")
    let ts ←
      match j.getObjVal? "thresholds" with
      | .ok arr => parseIntListJson arr
      | .error _ => pure []
    pure (Json.mkObj [("ok", true), ("res", intervalToJson (widen a b ts))])
  | other => throw s!"unknown interval op: {other}"

private def handleDBM (j : Json) : Except String Json := do
  let op ← j.getObjValAs? String "op"
  match op with
  | "add_diff_closure" =>
    let env ← parseEnvJson (← j.getObjVal? "env")
    let x ← parseNatJson (← j.getObjVal? "x")
    let y ← parseNatJson (← j.getObjVal? "y")
    let c ← parseIntJson (← j.getObjVal? "c")
    let maxE ←
      match j.getObjVal? "max_entries" with
      | .ok m => parseNatJson m
      | .error _ => pure maxDiffClosureEntries
    pure (Json.mkObj [("ok", true), ("env", envToJson (addDiffWithClosure env x y c maxE))])
  | "subset" =>
    let env ← parseEnvJson (← j.getObjVal? "env")
    let other ← parseEnvJson (← j.getObjVal? "other")
    pure (Json.mkObj [("ok", true), ("subset", Json.bool (subsetEnv env other))])
  | "join" =>
    let env ← parseEnvJson (← j.getObjVal? "env")
    let other ← parseEnvJson (← j.getObjVal? "other")
    pure (Json.mkObj [("ok", true), ("env", envToJson (joinEnv env other))])
  | "widen" =>
    let env ← parseEnvJson (← j.getObjVal? "env")
    let other ← parseEnvJson (← j.getObjVal? "other")
    let ts ←
      match j.getObjVal? "thresholds" with
      | .ok arr => parseIntListJson arr
      | .error _ => pure []
    let decls ←
      match j.getObjVal? "decl_bounds" with
      | .ok arr => parseValsJson arr
      | .error _ => pure []
    pure (Json.mkObj [("ok", true), ("env", envToJson (widenEnv env other ts decls))])
  | "refine_cmp" =>
    let env ← parseEnvJson (← j.getObjVal? "env")
    let cmp ← parseCmpOp (← j.getObjValAs? String "cmp")
    let x ← parseNatJson (← j.getObjVal? "x")
    let y ← parseNatJson (← j.getObjVal? "y")
    pure (Json.mkObj [("ok", true), ("env", envToJson (refineCmpTrue cmp x y env))])
  | other => throw s!"unknown dbm op: {other}"

private def handleVerifyCert (j : Json) : Except String Json := do
  let entry ← parseEnvJson (← j.getObjVal? "entry")
  let body ← parseCertStmtFuel 4096 (← j.getObjVal? "body")
  match verifyStmt entry body with
  | some outEnv =>
    pure (Json.mkObj [("ok", true), ("valid", Json.bool true), ("out_env", envToJson outEnv)])
  | none =>
    pure (Json.mkObj [("ok", true), ("valid", Json.bool false)])

private def handleRequest (raw : String) : Json :=
  match Json.parse raw with
  | .error e => Json.mkObj [("ok", false), ("error", Json.str s!"json parse error: {e}")]
  | .ok j =>
    let res := do
      let cmd ← j.getObjValAs? String "cmd"
      match cmd with
      | "interval" => handleInterval j
      | "dbm" => handleDBM j
      | "verify_cert" => handleVerifyCert j
      | other => throw s!"unknown cmd: {other}"
    match res with
    | .ok out => out
    | .error e => Json.mkObj [("ok", false), ("error", Json.str e)]

end Probatio.Kernel

def main (args : List String) : IO UInt32 := do
  let stdin ← IO.getStdin
  let raw ← stdin.readToEnd
  if args.contains "--jsonl" then
    let lines := raw.splitOn "\n"
    let mut anyErr := false
    for line in lines do
      let trimmed := line.trimAscii.toString
      if !trimmed.isEmpty then
        let out := Probatio.Kernel.handleRequest trimmed
        IO.println out.compress
        match out.getObjValAs? Bool "ok" with
        | .ok true => pure ()
        | _ => anyErr := true
    pure (if anyErr then 1 else 0)
  else
    let out := Probatio.Kernel.handleRequest raw
    IO.println out.compress
    match out.getObjValAs? Bool "ok" with
    | .ok true => pure 0
    | _ => pure 1
