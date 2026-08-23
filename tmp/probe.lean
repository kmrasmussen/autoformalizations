import Mathlib
open Finset
example (f : ℕ → ℝ) (h : Summable f) : |∑' n, f n| ≤ ∑' n, |f n| := by exact? says exact norm_tsum_le_tsum_norm h.abs
