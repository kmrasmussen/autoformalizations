/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
import Lean

/-!
# `@[texNotation]` — how a definition is written in mathematics

A definition's Lean name is not how anyone writes it on paper. `Vinf M π s₀` is
`V^π(s₀)`; `trpoSurrogate M π π' s₀` is `L_π(π')`. Without that translation a
reader of the rendered proofs is doing symbol-by-symbol decoding of every line.

**Why this lives in Lean rather than in the renderer.** The obvious shortcut is
a lookup table in the front end. That is wrong for the same reason a docstring
claiming "this is Mei Theorem 4" is wrong: it is invisible to the build, so it
drifts from the definition it describes, and nothing ever catches it. Attaching
the notation to the declaration means renaming or removing the definition moves
or removes its notation with it, and a template referring to an argument the
definition does not have is a compile-time error rather than a silently
mis-rendered formula.

Usage — one attribute on the definition, and every statement mentioning it
renders correctly everywhere, forever:

```
@[texNotation "V^{#1}(#2)"]
noncomputable def Vinf (M : FiniteMDP S A) (π : Policy S A) (s₀ : S) : ℝ := ...
```

`#n` is the `n`-th EXPLICIT argument, 1-indexed. Arguments the mathematics
suppresses — the ambient MDP `M`, instance and implicit binders — are simply
not mentioned in the template. `#0` is the whole application, for the rare case
where that is wanted.
-/

open Lean

/-- `@[texNotation "V^{#1}(#2)"]`: how to render an application of this
definition as TeX. `#n` is the `n`-th explicit argument. -/
syntax (name := texNotationAttr) "texNotation" str : attr

/-- A recorded notation: the declaration and its TeX template. -/
structure TexNotation where
  decl : Name
  tex : String
  deriving Inhabited

initialize texExt :
    SimplePersistentEnvExtension TexNotation (Array TexNotation) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun as => as.foldl (init := #[]) (· ++ ·)
  }

initialize registerBuiltinAttribute {
  name := `texNotationAttr
  descr := "how an application of this definition is written in mathematics"
  add := fun decl stx _ => do
    let tex := stx[1].isStrLit?.getD ""
    if tex.isEmpty then
      throwError "texNotation: empty template on {decl}"
    modifyEnv (texExt.addEntry · ⟨decl, tex⟩)
}

/-! ## The arity check

A template referring to `#4` on a three-argument definition renders garbage —
and worse, a template that mentions FEWER arguments than the definition takes
leaves the surplus dangling after the rendered head, so `L_π(π')` comes out as
`L_π(π') s₀`. Both happened on the first pass, because the source signature of
a definition using section variables (`variable (M : FiniteMDP S A)`) shows
fewer arguments than the elaborated term actually has.

That is exactly the kind of drift `@[paper]` exists to prevent, so it gets the
same treatment: checked against the real type, at build time. -/

open Meta in
/-- Number of explicit arguments in a declaration's type. -/
def explicitArity (n : Name) : MetaM Nat := do
  match (← getEnv).find? n with
  | none => return 0
  | some ci =>
    forallTelescopeReducing ci.type fun xs _ => do
      let mut k := 0
      for x in xs do
        if (← x.fvarId!.getDecl).binderInfo.isExplicit then k := k + 1
      return k

/-- The highest `#n` a template refers to. -/
def maxSlot (tex : String) : Nat := Id.run do
  let mut best := 0
  let cs := tex.toList
  let mut i := 0
  while h : i < cs.length do
    if cs[i]! == '#' then
      let mut j := i + 1
      let mut v := 0
      while h2 : j < cs.length do
        if cs[j]!.isDigit then v := v * 10 + (cs[j]!.toNat - 48); j := j + 1
        else break
      if v > best then best := v
    i := i + 1
  return best

/-- Every `@[texNotation]` template must refer to exactly the definition's
explicit arguments: no index beyond its arity, and none left dangling. -/
def checkNotations : MetaM (Array String) := do
  let env ← getEnv
  let all := texExt.getState env
    ++ (texExt.toEnvExtension.getState env).importedEntries.flatten
  let mut bad : Array String := #[]
  for e in all do
    let ar ← explicitArity e.decl
    let hi := maxSlot e.tex
    if hi > ar then
      bad := bad.push s!"{e.decl}: template mentions #{hi} but only {ar} explicit args"
    else if hi < ar then
      bad := bad.push s!"{e.decl}: {ar} explicit args but template stops at #{hi} — the rest would dangle"
  return bad
