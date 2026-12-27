import Client
import Copies
import Solution

/- Inspect dependencies after both proofs have compiled. This module does
   not participate in either proof. Its positive control is Solution.onL2. -/
open Lean

private partial def visit (env : Environment) (name : Name) : StateM NameSet Unit := do
  if (← get).contains name then return
  modify (·.insert name)
  if let some decl := env.checked.get.find? name then
    for dep in decl.getUsedConstantsAsSet do
      visit env dep

run_cmd do
  let env ← getEnv
  let ours := ((visit env ``OneTail.onL2).run {}).2
  let theirs := ((visit env ``Solution.onL2).run {}).2
  for n in [``IspMinimal.Tower.fibers, ``IspMinimal.Tower.splitting,
      ``IspMinimal.Tower.exists_limit, ``IspMinimal.tower, ``IspMinimal.lemma2] do
    unless ours.contains n && theirs.contains n do throwError "missing common dependency {n}"
    logInfo m!"shared {n}"
  for n in [``IspMinimal.Tower.limit_step, ``IspMinimal.Tower.no_invariant_subspace,
      ``IspMinimal.exists_no_invariant_subspace, ``Solution.onL2] do
    unless theirs.contains n && !(ours.contains n) do throwError "unexpected path at {n}"
    logInfo m!"original only {n}"
  for n in [``OneTail.transfer, ``OneTail.one_tail, ``OneTail.budget, ``OneTail.witness,
      ``OneTail.simultaneous, ``OneTail.positive] do
    unless ours.contains n && !(theirs.contains n) do throwError "missing new step {n}"
    logInfo m!"review only {n}"
  for n in [``sorryAx, ``Copies.exact_gap, ``Copies.product_bound] do
    if ours.contains n || theirs.contains n then throwError "unexpected dependency {n}"
  logInfo "Two dependency paths checked."

example : Statement.OnL2 := OneTail.onL2
example : Statement.OnL2 := Solution.onL2
#print axioms OneTail.onL2
#print axioms Solution.onL2
