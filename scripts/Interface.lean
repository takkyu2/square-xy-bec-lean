module

import Lean
import Lake.Check.Compare
import Lake.Check.Axioms

/-!
# Preflight of the public interfaces using the Lake comparison functions

This developer diagnostic uses the constant maps of the two independently
built modules before serialization. It must only read local builds whose
origin is known. The official comparison instead reads untrusted exports
and rechecks proofs with the kernels. This file is never imported by a proof.
-/

open Lean

private structure Targets where
  challenge_module : String
  solution_module : String
  theorem_names : Array String
  permitted_axioms : Array String
  definition_names : Option (Array String) := none
  deriving FromJson

/-- Kernel constants requested by the v4.36.0 comparison driver. -/
private def primitives : Array Name :=
  #[``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.pow, ``Nat.gcd, ``Nat.div,
    ``Nat.mod, ``Nat.beq, ``Nat.ble, ``Nat.land, ``Nat.lor, ``Nat.xor,
    ``Nat.shiftLeft, ``Nat.shiftRight, ``String.ofList, ``Char.ofNat,
    ``List, ``eagerReduce, ``Nat, ``String, ``String.mk, ``Char,
    ``optParam, ``autoParam, ``semiOutParam, ``outParam]

/-- Fork from the same immutable Mathlib input. Each side loads its own project
modules and gets a separate full environment, including all proof bodies. -/
private def declarations (base : ImportState) (n : String) : IO LeanExport.ExportedEnv := do
  let imports : Array Import := #[{module := n.toName}]
  let (_, state) ← (importModulesCore imports).run base
  let env ← finalizeImport state imports {} (leakEnv := false) (loadExts := false)
  -- Neither function uses the order in which declarations would be written.
  return { constMap := env.constants.map₁, constOrder := #[] }

public def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let [path] := args | throw (IO.userError "Expected a single comparison configuration")
  let obj ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let cfg : Targets ← IO.ofExcept (fromJson? obj)
  let names := cfg.theorem_names.map String.toName
  let permitted := cfg.permitted_axioms.map String.toName
  let defs := (cfg.definition_names.getD #[]).map String.toName
  let (challenge, solution) ← withImporting do
    let (_, base) ← (importModulesCore #[{module := `Mathlib}]).run
    let challenge ← declarations base cfg.challenge_module
    let solution ← declarations base cfg.solution_module
    pure (challenge, solution)
  IO.ofExcept (Lake.Check.compareAt challenge solution (names ++ permitted) defs primitives)
  IO.println s!"{path} declarations match for {names.size} targets"
  IO.ofExcept (Lake.Check.checkAxioms solution names defs permitted)
  IO.println s!"{path} dependencies satisfy the permitted list"
  IO.println "Local interface diagnostic only. No export or kernel replay."
