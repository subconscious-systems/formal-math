import Mathlib

/-!
# Paper A — shared basic definitions

* `PaperA.eC x = exp(2πix)` (the additive character `e(x)` of the paper).
* `PaperA.T P α = ∑_{p ∈ P} e(α p)` for a finite set `P` of natural numbers
  (the paper's `T^*(α)` for `P = 𝒫^*`).
* `PaperA.distZ x = |x - round x|`, the distance from `x` to the nearest integer (`‖x‖` in the paper).
* `PaperA.IsCusp P A α : ‖T P α‖ ≥ card P / A` (the paper's `α ∈ 𝒞(𝒫^*, A)`).
* `PaperA.WellSpaced δ X`: pairwise `distZ (x - x') ≥ δ` for distinct `x, x' ∈ X`.

This file is fixed; the other modules only import it.
-/

namespace PaperA

open Complex

noncomputable section

/-- `e(x) = exp(2πix)`. -/
def eC (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

/-- `T P α = ∑_{p∈P} e(α p)`. -/
def T (P : Finset ℕ) (α : ℝ) : ℂ := ∑ p ∈ P, eC (α * p)

/-- Distance to the nearest integer. -/
def distZ (x : ℝ) : ℝ := |x - round x|

/-- `α` is an `A`-cusp of `P`: `‖T P α‖ ≥ |P| / A`. -/
def IsCusp (P : Finset ℕ) (A : ℝ) (α : ℝ) : Prop := ‖T P α‖ ≥ (P.card : ℝ) / A

/-- A finite set of reals is `δ`-well spaced modulo `1`. -/
def WellSpaced (δ : ℝ) (X : Finset ℝ) : Prop :=
  ∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → δ ≤ distZ (x - x')

lemma norm_eC (x : ℝ) : ‖eC x‖ = 1 := by
  unfold eC
  rw [Complex.norm_exp]
  simp

end

end PaperA
