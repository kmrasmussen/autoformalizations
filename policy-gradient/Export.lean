/-
JSON export of the frozen-goal corpus, for the browsable front end.

Everything here is READ-ONLY over the same `paperExt` extension the linter
uses, so the API cannot drift from the gate: if a goal is open in the census it
is open in the JSON, because it is literally the same query.
-/
import PolicyGradient
import PolicyGradient.Meta.Notation
import Lean

open Lean

namespace PolicyGradient.Export

/-- Escape a string for JSON via Lean's own serializer. -/
def esc (s : String) : String := (Json.str s).compress

/-- Is this declaration open? Uses `collectAxioms` — the SAME query the linter
uses (`Lint.lean:222`). `Expr.hasSorry` inspects only the immediate value and
misses a `sorry` reached through a dependency, which reported all 41 claims
open when the census said 8. -/
def isOpenM (n : Name) : MetaM Bool := do
  let axs ← collectAxioms n
  return axs.any (fun a => a == ``sorryAx)

/-- What a result ASSUMES: its hypotheses, each as `name : statement`.

This is the "you need to know / you are being granted" list, and it is read off
the type rather than written by hand — every theorem has one automatically.
Instance and type binders are dropped: `[Fintype S]` is plumbing, `hγ₁ : γ < 1`
is a real assumption a reader must hold in mind. -/
def hypotheses (n : Name) : MetaM (Array (String × String)) := do
  match (← getEnv).find? n with
  | none => return #[]
  | some ci =>
    Meta.forallTelescopeReducing ci.type fun xs _ => do
      let mut out : Array (String × String) := #[]
      for x in xs do
        let d ← x.fvarId!.getDecl
        if d.binderInfo == .instImplicit then continue
        let ty ← Meta.inferType x
        -- keep only Props: a value binder like `(ε : ℝ)` is data, not an
        -- assumption the reader must discharge.
        if !(← Meta.isProp ty) then continue
        out := out.push (toString d.userName, toString (← Meta.ppExpr ty))
      return out

/-- Constants from OUTSIDE this development that the proof relies on — i.e.
Mathlib. These are the imported facts a reader is expected to take on trust,
and naming them is the difference between "this was proved here" and "this was
assembled from things proved elsewhere." -/
def externalDeps (env : Environment) (n : Name) : Array Name :=
  let used := match env.find? n with
    | some (.thmInfo ti) => ti.value.getUsedConstants
    | some (.defnInfo di) => di.value.getUsedConstants
    | _ => #[]
  used.filter fun c =>
    !((`PolicyGradient).isPrefixOf c) && !c.isInternal
      && ((`Mathlib).isPrefixOf c || (`Finset).isPrefixOf c || (`Real).isPrefixOf c
          || (`Filter).isPrefixOf c || (`Summable).isPrefixOf c || (`tsum).isPrefixOf c
          || (`HasSum).isPrefixOf c || (`Tendsto).isPrefixOf c)

/-- The `PolicyGradient` constants a declaration's PROOF uses.

Must match on `.thmInfo` rather than reading `ci.value?`: for theorems the proof
term lives in the `thmInfo` payload, and an earlier attempt through `value?`
returned nothing, which is what made an earlier reuse measurement report zero
consumers for lemmas that plainly had them. -/
def proofDeps (env : Environment) (n : Name) : Array Name :=
  match env.find? n with
  | some (.thmInfo ti) =>
      ti.value.getUsedConstants.filter fun c =>
        (`PolicyGradient).isPrefixOf c && c != n
  | some (.defnInfo di) =>
      -- For a definition the "dependencies" are what its BODY mentions, which
      -- is how a reader unfolds `Vinf` down to `visit` and `stepReward`.
      di.value.getUsedConstants.filter fun c =>
        (`PolicyGradient).isPrefixOf c && c != n
  | _ => #[]

/-- Pretty-print a declaration's type. -/
def typeStr (n : Name) : MetaM String := do
  match (← getEnv).find? n with
  | none => return "<missing>"
  | some ci => return toString (← Meta.ppExpr ci.type)

def run : MetaM String := do
  -- The notation delaborators must be enabled HERE, not only in the Core
  -- context: `ppExpr` reads options from the local MetaM state, and without
  -- this, types print as `Real.instLE.le` rather than `≤`.
  withOptions (fun o => (o.setBool `pp.fullNames false).setBool `pp.notation true) do
    let env ← getEnv
    let claims := paperExt.getState env
      ++ (paperExt.toEnvExtension.getState env).importedEntries.flatten
    -- Index the tagged claims so every declaration can say whether it is a
    -- paper result or a supporting lemma. A learner stepping into a proof
    -- lands on supporting lemmas constantly; they need first-class entries.
    let mut tagged : Std.HashMap Name PaperClaim := {}
    for c in claims do
      tagged := tagged.insert c.decl c
    let mut parts : Array String := #[]
    let mut decls : Array Name := #[]
    -- Theorems AND definitions. The definitions (`Vinf`, `advInf`, `dinf`, the
    -- MDP itself) are what a reader needs most: every theorem is stated in
    -- terms of them, and a course that cannot link to `advInf` has to explain
    -- the advantage in prose and hope. Emitting only `.thmInfo` left 8 of the
    -- course's own anchors dangling.
    for (n, ci) in env.constants.toList do
      if (`PolicyGradient).isPrefixOf n && !n.isInternal then
        match ci with
        | .thmInfo _ => decls := decls.push n
        | .defnInfo _ => decls := decls.push n
        | .inductInfo _ => decls := decls.push n
        | _ => pure ()
    for dn in decls do
      let c : PaperClaim := match tagged.get? dn with
        | some c => c
        | none => { decl := dn, paper := "", result := "", isFull := false }
      let ty ← typeStr c.decl
      let doc := (← findDocString? env c.decl).getD ""
      let opn ← isOpenM c.decl
      let mod := match env.getModuleFor? c.decl with
        | some m => toString m | none => ""
      let hyps ← hypotheses c.decl
      let hypsJson := "[" ++ String.intercalate ","
        (hyps.toList.map (fun (nm, ty) =>
          "{\"name\":" ++ esc nm ++ ",\"type\":" ++ esc ty ++ "}")) ++ "]"
      let ext := externalDeps env c.decl
      let extJson := "[" ++ String.intercalate ","
        (ext.toList.map (fun d => esc (toString d))) ++ "]"
      -- The TeX template, read from the `@[texNotation]` attribute attached to
      -- the definition itself. Living in Lean is the point: renaming the
      -- definition moves its notation with it.
      let texAll := texExt.getState env
        ++ (texExt.toEnvExtension.getState env).importedEntries.flatten
      let tex := (texAll.find? (·.decl == c.decl)).map (·.tex) |>.getD ""
      let deps := proofDeps env c.decl
      let depsJson := "[" ++ String.intercalate ","
        (deps.toList.map (fun d => esc (toString d))) ++ "]"
      parts := parts.push <|
        "{\"decl\":" ++ esc (toString c.decl) ++
        ",\"paper\":" ++ esc c.paper ++
        ",\"result\":" ++ esc c.result ++
        ",\"module\":" ++ esc mod ++
        ",\"isFull\":" ++ (if c.isFull then "true" else "false") ++
        ",\"isInfra\":" ++ (if c.isInfra then "true" else "false") ++
        ",\"open\":" ++ (if opn then "true" else "false") ++
        ",\"type\":" ++ esc ty ++
        ",\"kind\":" ++ esc (match env.find? c.decl with
          | some (.thmInfo _) => "theorem"
          | some (.defnInfo _) => "def"
          | some (.inductInfo _) => "structure"
          | _ => "other") ++
        ",\"tex\":" ++ esc tex ++
        ",\"hyps\":" ++ hypsJson ++
        ",\"ext\":" ++ extJson ++
        ",\"deps\":" ++ depsJson ++
        ",\"doc\":" ++ esc doc ++ "}"
    return "[" ++ String.intercalate ",\n" parts.toList ++ "]"

end PolicyGradient.Export

unsafe def exportImpl : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `PolicyGradient }]
    (opts := {}) (trustLevel := 1024)
  let opts : Options := ((({} : Options)
    |>.setBool `pp.fullNames false)
    |>.setBool `pp.notation true)
    |>.set `maxHeartbeats (0 : Nat)
  let (s, _) ← Core.CoreM.toIO
    (PolicyGradient.Export.run.run')
    { fileName := "<goal_export>", fileMap := default, options := opts }
    { env := env }
  IO.println s
  return 0

@[implemented_by exportImpl]
opaque exportMain : IO UInt32

def main : IO UInt32 := exportMain
