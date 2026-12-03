/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import BB

/-!
# Statement freeze and full axiom audit of the `BB` library (verification V1, V2)

As `scripts/Freeze.lean`, for the library `BB` (modules `BB.*`, internal names excluded):
for every declaration print one line:
`kind name : type`, with fully qualified names; definitions also get a hash of their body. A
refactoring must leave this list unchanged (V1). Also report every declaration that depends on an axiom
other than `propext`, `Classical.choice`, `Quot.sound` (V2).
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let std : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut lines : Array String := #[]
  let mut bad : Array String := #[]
  for (n, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx.toNat]!
    unless (`BB).isPrefixOf m do continue
    -- Skip compiler-generated names. `isInternalDetail` alone would also hide statements named after
    -- the paper's equations (`eq_2_30`, `eq_3_16`): a name `p.eq_…` (or `match_…`, `proof_…`) is
    -- generated only when `p` is itself a declaration.
    let generated := match n with
      | .str p _ => n.isInternalDetail && (env.contains p || p.isInternalOrNum)
      | _ => n.isInternalDetail
    if n.isInternal || generated then continue
    let kind := match ci with
      | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .axiomInfo _ => "AXIOM"
      | .inductInfo _ => "inductive" | .ctorInfo _ => "ctor" | .recInfo _ => "rec"
      | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot"
    let ty ← liftTermElabM do
      let fmt ← withOptions (fun o => (o.setBool `pp.fullNames true).set `format.width (100000 : Nat)) do
        Meta.ppExpr ci.type
      pure ((toString fmt).replace "\n" " ")
    let body := match ci with
      | .defnInfo d => s!"  [body#{hash d.value}]"
      | _ => ""
    lines := lines.push s!"{kind} {n} : {ty}{body}"
    let axs ← collectAxioms n
    for a in axs do
      unless std.contains a do bad := bad.push s!"{n} uses {a}"
  let sorted := lines.qsort (· < ·)
  IO.FS.writeFile "snapshot/statements_bb.new.txt" (String.intercalate "\n" sorted.toList ++ "\n")
  logInfo m!"{sorted.size} declarations frozen; {bad.size} non-standard axiom uses"
  for b in bad do logError b
