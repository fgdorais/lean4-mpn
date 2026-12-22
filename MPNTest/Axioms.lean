/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MPN.Default
import MPN32

/-!
Every declaration of the three libraries depends on the standard axioms alone: `propext`,
`Classical.choice` and `Quot.sound`, so no `sorry` and no `native_decide`. It checks every
declaration of the modules `MPN.*`, `MPN32.*` and `MPN64.*`.

The check walks the dependencies of all the declarations at once, visiting each constant once.
Calling `collectAxioms` for each declaration instead walks the whole of its dependencies afresh
each time, since Lean v4.38 no longer records the axioms of imported declarations: about 13
minutes in CI, against a few seconds for one walk. Only when the walk finds another axiom does the
check call `collectAxioms`, to name the declarations that use it.
-/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let ours (m : Name) : Bool := [`MPN, `MPN32, `MPN64].any (·.isPrefixOf m)
  let names := env.constants.map₁.fold (init := #[]) fun acc n _ =>
    match env.getModuleIdxFor? n with
    | some i => if ours env.header.moduleNames[i.toNat]! then acc.push n else acc
    | none => acc
  if names.size < 1000 then
    throwError "only {names.size} declarations found in the libraries' modules"
  -- One walk over the dependencies of all the declarations, collecting the axioms it reaches.
  let mut visited : NameSet := {}
  let mut stack := names
  let mut seen : NameSet := {}
  while h : stack.size > 0 do
    let c := stack[stack.size - 1]
    stack := stack.pop
    if visited.contains c then continue
    visited := visited.insert c
    let some info := env.find? c | continue
    if info matches .axiomInfo _ then seen := seen.insert c
    for d in info.getUsedConstantsAsSet do
      unless visited.contains d do stack := stack.push d
  let std := [``propext, ``Classical.choice, ``Quot.sound]
  let others := seen.toList.filter (!std.contains ·)
  unless others.isEmpty do
    let mut bad : Array (Name × Name) := #[]
    for n in names do
      if bad.size ≥ 20 then break
      for ax in ← collectAxioms n do
        unless std.contains ax do bad := bad.push (n, ax)
    throwError "axioms beyond the standard ones {others}; (declaration, axiom): {bad.toList}"
  -- The proofs use all three, so finding none would mean the check saw no proofs.
  unless std.all seen.contains do
    throwError "the standard axioms not all found: {seen.toList}"
