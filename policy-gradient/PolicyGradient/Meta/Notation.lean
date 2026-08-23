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
