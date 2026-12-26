import Lean
import FvSsz2.Proofs.All
/-! Which definitions of `FvSsz2.Model` does the *statement* `Claims.Verified` depend on? A model
that no statement depends on can be anything. This test fails if there is one. A reviewer of the
statements wrote it and found `FromRoot` and `Value.zero` with it. -/
open Lean

def constsOf (c : ConstantInfo) : NameSet :=
  let s := c.type.getUsedConstantsAsSet
  let s := match c.value? (allowOpaque := true) with
    | some v => v.getUsedConstantsAsSet.toList.foldl (fun s n => s.insert n) s
    | none => s
  match c with
  | .inductInfo i => i.ctors.foldl (fun s n => s.insert n) s
  | _ => s

partial def close (env : Environment) (todo : List Name) (seen : NameSet) : NameSet :=
  match todo with
  | [] => seen
  | n :: rest =>
    if seen.contains n then close env rest seen
    else match env.find? n with
      | none => close env rest (seen.insert n)
      | some c => close env ((constsOf c).toList ++ rest) (seen.insert n)

def isUser (env : Environment) (n : Name) : Bool :=
  (`FvSsz2.Model).isPrefixOf n && !n.isInternal &&
  (match env.find? n with | some (.defnInfo _) => true | _ => false) &&
  (env.getModuleIdxFor? n).any (fun i => (`FvSsz2.Model).isPrefixOf (env.header.moduleNames[i.toNat]!)) &&
  !(n.components.any fun c => let s := c.toString
     ["match_", "eq_", "proof_", "rec", "recOn", "casesOn", "noConfusion", "noConfusionType", "brecOn", "below",
      "ctorIdx", "toCtorIdx", "ctorElim", "ctorElimType", "sizeOf", "inst", "decEq", "repr", "ofNat", "elim"].any (s.startsWith ·))

/-- The definitions named in the text of the statements: reached from `Claims.*` through `Claims.*`
and `FvSsz2.*` (the driver) only, without unfolding a definition of the model. -/
partial def named (env : Environment) (todo : List Name) (seen : NameSet) : NameSet :=
  match todo with
  | [] => seen
  | n :: rest =>
    if seen.contains n then named env rest seen
    else if (`FvSsz2.Model).isPrefixOf n then named env rest (seen.insert n)
    else if !((`FvSsz2).isPrefixOf n) then named env rest (seen.insert n)
    else match env.find? n with
      | none => named env rest (seen.insert n)
      | some c => named env ((constsOf c).toList ++ rest) (seen.insert n)

#eval show CoreM Unit from do
  let env ← getEnv
  let reach := close env [`FvSsz2.Claims.Verified] {}
  let all := env.constants.fold (fun acc n _ => if isUser env n then n :: acc else acc) ([] : List Name)
  let missing := all.filter (!reach.contains ·)
  IO.println s!"definitions of the models: {all.length}; not reachable from Claims.Verified: {missing}"
  if !missing.isEmpty then
    throwError "no statement depends on {missing}"
