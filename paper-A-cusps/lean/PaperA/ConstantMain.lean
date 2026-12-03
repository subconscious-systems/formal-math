import PaperA.Hypotheses
import PaperA.Counterexample
import PaperA.GaussFlat

/-!
# Paper A — Theorem 1.3 (`thm:constant`), its dual form, and Corollary 1.4 (`cor:cuspconst`)

Formalization of §4.3 and §4.5–§4.7 of `s4-constant.tex` and of §1.3 of `s1-intro.tex`: the
large sieve for primes with few points and the constant `2e^γ`.  The proof follows the paper:
Selberg's majorant `ψ` of `[0, N]`, Poisson summation (the kernel `Ψ`, `lem:const-kernel`),
Ramaré's enveloping sieve `β` with an unsifted part, the expansion `β = ∑_q w_q c_q`, the diagonal
`q = 1` and the dyadic off-diagonal lemma (`lem:const-dyadic`, case `M = 1`), then the asymptotic
choice of parameters (`prop:const-asymp`), duality, and the cusp corollary.

## Hypotheses
* `H_Selberg : Hyp.SelbergMajorant` — Selberg's majorant (`lem:const-majorant`, [Ra26, Lemma 6.1]).
* `H_Mertens : Hyp.MertensThird` — Mertens' third theorem, ratio form (`eq:const-mertens`).
* `H_ConstantSieve_package : ∀ z0 z : ℝ, 8 ≤ z0 → 1 ≤ z → Interface.SieveMajorantPackage z0 z`
  — **interface**, to be discharged by `ConstantSieve.sieveMajorantPackage` (Ramaré's Lemma 3.1
  expansion `eq:const-beta`, `lem:const-weights` (i), (v), `lem:const-eta` (b) and
  `lem:const-dyadic` with `M = 1`).
* Only for `rem:const-farey`: `H_SW : Hyp.SiegelWalfisz` (in the `li`-free form
  `Hyp.SiegelWalfisz.uniform_pi`, with `B = 1`, `A = 4`) and
  `H_Classical_vLR : Interface.VanLintRichert` — **interface**, to be discharged by
  `Classical.vanLint_richert` (used with `z₀ = 2`: `∑_{q≤Q} μ²(q)/φ(q) ≥ H(Q) ≥ log Q`).

Everything else is proved here from Mathlib (and `GaussFlat.norm_ramSum`): Poisson summation
(`Real.tsum_eq_tsum_fourier_of_rpow_decay`), continuity of the Fourier transform of an `L¹`
function, the large sieve with the constant `N + δ⁻¹` (from `H_Selberg`), duality, and all the
real-variable estimates of `prop:const-asymp` and `cor:cuspconst`.

## Main results

| Lean name | statement | paper label | hypotheses |
|---|---|---|---|
| `kernel` | for `ψ` with the properties of `Hyp.SelbergMajorant N δ₁` (`SelbergProps`) and `0 < δ₁ ≤ 1/2`: `∑_n ψ(n)` converges, `∑_n ψ(n) = Ψ(0) = N + δ₁⁻¹`, `Ψ(γ) = 0` for `‖γ‖ ≥ δ₁`, `|Ψ(γ)| ≤ N + δ₁⁻¹` | `lem:const-kernel` | — (the properties of `ψ` are hypotheses of the lemma) |
| `dual_large_sieve` | `∑_{1≤n≤N} |∑_{x∈X} c_x e(xn)|² ≤ (N + δ⁻¹) ∑_x |c_x|²` for `δ`-well spaced `X` | large sieve [MV73] (dual form), used in §4.7 | `H_Selberg` |
| `large_sieve` | `∑_{x∈X} |∑_{1≤n≤N} u_n e(xn)|² ≤ (N + δ⁻¹) ∑_n |u_n|²` | large sieve [MV73, Thm 1], used in §4.7 | `H_Selberg` |
| `prop_const_explicit` | `∑_{p≤N} |S_f(p)|² ≤ π(z) s(f) ‖f‖₂² + (N+δ₁⁻¹)/(V(z₀)H(z)) ‖f‖₂² (1 + s(f)(1/(z₀−1) + E₀))` | `prop:const-explicit` (`eq:const-explicit`) | `H_Selberg`, package |
| `prop_const_explicit_of_data` | the same bound for explicit sieve data `(Q, w, G, η, β)` with the package's properties, with that `η` in `E₀` | `prop:const-explicit` (with `η = η(z₀)` once instantiated, `Final.prop_const_explicit`) | `H_Selberg` |
| `prop_const_asymp` | `∀ε ∃ t₀≥5, N₀≥3, κ∈(0,1/20]`: `N ≥ N₀`, `t₀ ≤ t ≤ N^κ`, `s(f) ≤ t` ⇒ `∑_{p≤N} |S_f(p)|² ≤ (2e^γ+ε)(N+δ⁻¹)‖f‖₂² log t/log N` | `prop:const-asymp` (`eq:const-asymp`) | `H_Selberg`, `H_Mertens`, package |
| `thm_constant_R` | `eq:intro-constant` with `R = |B|`, `t₀ ≤ R ≤ N^κ`, all `f` | `thm:constant` | same |
| `thm_constant_s` | `eq:intro-constant` with `s(f)`, `t₀ ≤ s(f) ≤ N^κ` | `thm:constant` | same |
| `thm_constant_dual` | `eq:intro-dual`, `t₀ ≤ |X| ≤ N^κ`, all `(u_p)` | `thm:constant` (dual form) | same |
| `cor_cuspconst` | `ε ∈ (0,1]`: `A₀² ≤ A'² ≤ N^{2κ'}` ⇒ every `δ`-well spaced `X ⊂ 𝒞(𝒫*,A)` has `|X| ≤ (2e^γ+ε) A'² log(A'²)` | `cor:cuspconst` (precise form, §4.7) | same |
| `cor_cuspconst_one_over_N` | `δ = 1/N`: `|X| ≤ (8e^γ+ε) A²K log(A√(2K))` for `A₀² ≤ 2A²K ≤ N^{2κ'}` | `cor:cuspconst`, second sentence | same |
| `rem_const_range` | if `log N ≤ 2e^γ log|B|`: `∑_{p≤N}|S_f(p)|² ≤ (N+δ⁻¹)‖f‖₂² ≤ 2e^γ(N+δ⁻¹)‖f‖₂² log|B|/log N` | `rem:const-range`, second item | `H_Selberg` |
| `rem_const_farey` | for every `c < 1/2`, `¬ DualFormWith c` (Ramaré's Farey example: `X` = Farey fractions of order `⌊log N⌋`, `δ = Q⁻²`, `u_p = 1`) | `rem:const-farey` | `H_SW`, `H_Classical_vLR` |
| `best_constant_ge_half` | if `DualFormWith (c + ε)` for every `ε > 0` then `c ≥ 1/2`, i.e. `c* ≥ 1/2` | `rem:const-farey` | `H_SW`, `H_Classical_vLR` |
| `best_constant_le` | `DualFormWith (2e^γ + ε)` for every `ε > 0`, i.e. `c* ≤ 2e^γ` | `rem:const-farey` (first sentence), `thm:constant` | `H_Selberg`, `H_Mertens`, package |

## Encoding
* `S_f(n) = ∑_{b∈B} f b * eC (b * n)`, `‖f‖₂² = ∑_{b∈B} ‖f b‖²`,
  `sF B f = (∑_{b∈B} ‖f b‖)² / ∑_{b∈B} ‖f b‖²` (the paper's `s(f)`; it is `0` if `f ≡ 0` on `B`).
* `∑_{p≤N}` is `∑ p ∈ Nat.primesLE ⌊N⌋₊`; `π(z) = Nat.primeCounting ⌊z⌋₊`; `e^γ` is
  `Real.exp Real.eulerMascheroniConstant`; `V(z₀) = Shared.Vmert z₀`, `H(z) = Shared.Hharm z`.
* "`o(1)`" follows §4.1 (*Meaning of o(1)*): `∀ ε > 0, ∃ t₀ N₀ κ > 0` such that the inequality
  with `c + ε` holds for `N ≥ N₀` and `t₀ ≤ t ≤ N^κ`, uniformly in `δ`, the point set and the
  coefficients.  In `cor_cuspconst` the size parameter is `A'` (`A₀ ≤ A' ≤ N^{κ'}` is written
  `A₀² ≤ A'² ≤ N^{2κ'}`).
* `𝒫* ⊂ [√N, N]`, `|𝒫*| ≥ 2` is `Kdep.RamareSetting N P`; `K = Kdep.Kpar P N`;
  `A'² = A ^ 2 * Kdep.Kpar P N * (1 + 1 / (N * δ))`.  "`ℛ_δ(𝒫*, A) ≤ g`" is written "every
  `δ`-well spaced `X` of `A`-cusps has `|X| ≤ g`".
* `rem:const-farey`: `DualFormWith c` is the dual inequality with the constant `c` on a range
  `N ≥ N₀`, `t₀ ≤ |X| ≤ N^κ`, uniformly in `δ` and `(u_p)`; "the dual form holds with
  `c + o(1)`" is `∀ ε > 0, DualFormWith (c + ε)`, and `c*` is the infimum of such `c`.  The Farey
  set `farey Q = {a/q : 1 ≤ q ≤ Q, 0 ≤ a < q, (a, q) = 1}` is `Q⁻²`-well spaced (`farey_wellSpaced`,
  Fact (F) of §4.4 as `farey_spacing`) and `Q ≤ |farey Q| ≤ Q²`; `|c_q(a)| = 1` for squarefree `q`
  (`norm_cR`) is taken from `GaussFlat.norm_ramSum`.

## Deviations from the paper (all of them)
1. `prop_const_explicit`: the exponent `η` is the one supplied by the sieve package, with
   `0 ≤ η ≤ 0.4838` and `η log z₀ ≤ 1.161`.  The paper uses `η = η(z₀)` (`def:const-eta`), which
   satisfies the same two bounds (`lem:const-eta` (b)); nothing else about `η` is used.  The
   paper's literal form (with `η = η(z₀)`) is `prop_const_explicit_of_data` instantiated with
   Ramaré's data in `Final.prop_const_explicit`.
2. `prop_const_asymp`: the statement is the paper's.  The proof takes `ϖ = 4κ` instead of
   `ϖ = 4 log(z₀ + log N)/log N`, and uses the upper bound `1.161/log t` for `η(z₀)` in the
   definition of the level `z`.  Only the intermediate constants change.
3. The large sieve is proved with the constant `N + δ⁻¹` (from `H_Selberg` and Poisson
   summation) rather than quoted from [MV73]; this is the constant used in §4.7.
4. `kernel` assumes `δ₁ ≤ 1/2` (the paper: `δ₁ < 1/2`), i.e. a weaker hypothesis.  As in
   `Hyp.SelbergMajorant`, the majorant is only assumed continuous, not smooth.
5. `cor_cuspconst_one_over_N` is stated for every `ε > 0` (it is derived from `cor_cuspconst`
   applied with `min(ε, 1)/4`).
6. `rem:const-farey`: the paper takes `Q = Q(N) → ∞` with `Q ≤ log N`; the proof here takes
   `Q = ⌊log N⌋` and `A = 4` in Siegel–Walfisz (the paper writes `(log N)^{−10}`).  The lower
   bound `|S(a/q)| = (1 + o(1)) π(N)/φ(q)` is proved for squarefree `q` only, which is all the
   argument uses.
7. In `cor_cuspconst` and `cor_cuspconst_one_over_N`, `N` is a natural number (project convention,
   `Kdep.RamareSetting`); the paper allows real `N ≥ 2`.  (Theorem 1.3 itself, `thm_constant_*`,
   `prop_const_*` and the large sieve, is stated for real `N`.)
8. `H_Selberg` and `H_Mertens` are no longer needed in the final statements: they are proved in
   `SelbergMajorant.lean` and `Mertens3.lean` and discharged in `Final.lean`.

## Not formalized (in this module)
* `rem:const-range`, first and third items (a remark on the shape of the bound for `R = 1`, and
  "no claim"); `rem:const-onefraction`, `rem:const-level`, `rem:const-cor`, `rem:const-M`
  (discussion; no statements).
-/

namespace PaperA
namespace ConstantMain

open Filter Topology MeasureTheory
open scoped FourierTransform ComplexConjugate

local notation "eγ" => Real.exp Real.eulerMascheroniConstant

noncomputable section

/-! ### Basic facts about `eC` -/

lemma eC_add (x y : ℝ) : eC (x + y) = eC x * eC y := by
  unfold eC; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma eC_zero : eC 0 = 1 := by simp [eC]

lemma conj_eC (x : ℝ) : conj (eC x) = eC (-x) := by
  unfold eC
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast; ring

lemma fourierChar_eq_eC (x : ℝ) : ((Real.fourierChar x : Circle) : ℂ) = eC x := by
  rw [Real.fourierChar_apply, eC]; congr 1; push_cast; ring

/-! ### The majorant and the kernel (`lem:const-kernel`) -/

/-- The conjunction provided by `Hyp.SelbergMajorant N δ` for a given `ψ`. -/
def SelbergProps (N δ : ℝ) (ψ : ℝ → ℝ) : Prop :=
  Continuous ψ ∧ (∀ t, 0 ≤ ψ t) ∧ (∀ t ∈ Set.Icc (0 : ℝ) N, 1 ≤ ψ t) ∧
    (∃ C : ℝ, ∀ t, ψ t ≤ C / (1 + t ^ 2)) ∧ MeasureTheory.Integrable ψ ∧
    ∫ t, ψ t = N + δ⁻¹ ∧
    ∀ α : ℝ, δ < |α| → 𝓕 (fun t : ℝ => (ψ t : ℂ)) α = 0

lemma selberg_exists (H : Hyp.SelbergMajorant) (N δ : ℝ) (hN : 0 < N) (hδ : 0 < δ) :
    ∃ ψ, SelbergProps N δ ψ := H N δ hN hδ

/-- `Ψ(γ) = ∑_n ψ(n) e(nγ)`. -/
def Psi (ψ : ℝ → ℝ) (γ : ℝ) : ℂ := ∑' n : ℤ, (ψ n : ℂ) * eC (n * γ)

lemma C_nonneg_of_bound {g : ℝ → ℝ} (h0 : ∀ t, 0 ≤ g t) {C : ℝ}
    (hC : ∀ t, g t ≤ C / (1 + t ^ 2)) : 0 ≤ C := by
  have := (h0 0).trans (hC 0); simpa using this

lemma bound_rpow {C : ℝ} (hC0 : 0 ≤ C) {x : ℝ} (hx : 1 ≤ |x|) :
    C / (1 + x ^ 2) ≤ C * |x| ^ (-(2 : ℝ)) := by
  rw [Real.rpow_neg (abs_nonneg _), Real.rpow_two, sq_abs, ← div_eq_mul_inv]
  have hx2 : 0 < x ^ 2 := by
    have : 0 < |x| := lt_of_lt_of_le one_pos hx
    rw [← sq_abs]; positivity
  exact div_le_div_of_nonneg_left hC0 hx2 (by linarith)

lemma summable_psi_int {ψ : ℝ → ℝ} (h0 : ∀ t, 0 ≤ ψ t) (C : ℝ)
    (hC : ∀ t, ψ t ≤ C / (1 + t ^ 2)) : Summable (fun n : ℤ => ψ n) := by
  have hC0 := C_nonneg_of_bound h0 hC
  apply summable_of_isBigO (Real.summable_abs_int_rpow (b := 2) (by norm_num))
  apply Asymptotics.IsBigO.of_bound C
  filter_upwards [eventually_cofinite_ne 0] with n hn
  have hn' : (1 : ℝ) ≤ |(n : ℝ)| := by
    have : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
    exact_mod_cast this
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (h0 _),
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact (hC _).trans (bound_rpow hC0 hn')

lemma isBigO_cocompact_of_bound {g : ℝ → ℂ} (C : ℝ) (hC : ∀ t, ‖g t‖ ≤ C / (1 + t ^ 2)) :
    g =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2 : ℝ))) := by
  have hC0 : 0 ≤ C := C_nonneg_of_bound (fun t => norm_nonneg (g t)) hC
  apply Asymptotics.IsBigO.of_bound C
  have hmem : {x : ℝ | 1 ≤ |x|} ∈ cocompact ℝ := by
    rw [mem_cocompact]
    refine ⟨Set.Icc (-1) 1, isCompact_Icc, fun x hx => ?_⟩
    simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hx
    show 1 ≤ |x|
    rcases hx with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  filter_upwards [hmem] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact (hC x).trans (bound_rpow hC0 hx)

lemma eventually_zero_isBigO {g : ℝ → ℂ} {c r : ℝ}
    (h : ∀ w, r < |w - c| → g w = 0) :
    g =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2 : ℝ))) := by
  apply Asymptotics.IsBigO.of_bound 1
  have hmem : {w : ℝ | r < |w - c|} ∈ cocompact ℝ := by
    rw [mem_cocompact]
    refine ⟨Set.Icc (c - r) (c + r), isCompact_Icc, fun x hx => ?_⟩
    simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hx
    show r < |x - c|
    rcases hx with h | h
    · exact lt_abs.mpr (Or.inr (by linarith))
    · exact lt_abs.mpr (Or.inl (by linarith))
  filter_upwards [hmem] with x hx
  rw [h x hx, norm_zero]; exact mul_nonneg zero_le_one (norm_nonneg _)

/-- Poisson summation for `Ψ`: `Ψ(γ) = ∑_k ψ̂(k − γ)`. -/
lemma Psi_eq_tsum_fourier {ψ : ℝ → ℝ} (hc : Continuous ψ) (C : ℝ)
    (hC : ∀ t, ‖(ψ t : ℂ)‖ ≤ C / (1 + t ^ 2)) (δ : ℝ)
    (hF : ∀ α, δ < |α| → 𝓕 (fun t : ℝ => (ψ t : ℂ)) α = 0) (γ : ℝ) :
    Psi ψ γ = ∑' k : ℤ, 𝓕 (fun t : ℝ => (ψ t : ℂ)) (k - γ) := by
  set g : ℝ → ℂ := fun x => (ψ x : ℂ) * eC (x * γ) with hgdef
  have hgc : Continuous g := by
    simp only [hgdef, eC]
    fun_prop
  have hg : g =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2 : ℝ))) := by
    apply isBigO_cocompact_of_bound C
    intro t
    simp only [hgdef, norm_mul, norm_eC, mul_one]
    exact hC t
  have hFg : ∀ w, 𝓕 g w = 𝓕 (fun t : ℝ => (ψ t : ℂ)) (w - γ) := by
    intro w
    rw [Real.fourier_real_eq, Real.fourier_real_eq]
    congr 1; ext v
    simp only [Circle.smul_def, smul_eq_mul, fourierChar_eq_eC, hgdef]
    rw [show -(v * (w - γ)) = -(v * w) + v * γ by ring, eC_add]; ring
  have hFgO : 𝓕 g =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2 : ℝ))) := by
    apply eventually_zero_isBigO (c := γ) (r := δ)
    intro w hw
    rw [hFg]; exact hF _ hw
  have key := Real.tsum_eq_tsum_fourier_of_rpow_decay hgc (b := 2) (by norm_num) hg hFgO 0
  simp only [zero_add] at key
  unfold Psi
  rw [show (fun n : ℤ => (ψ n : ℂ) * eC (n * γ)) = fun n : ℤ => g n from rfl, key]
  congr 1; ext k
  rw [hFg]
  simp

lemma eq_zero_of_le_abs {F : ℝ → ℂ} (hF : Continuous F) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ α, δ < |α| → F α = 0) (α : ℝ) (hα : δ ≤ |α|) : F α = 0 := by
  rcases hα.lt_or_eq with hlt | heq
  · exact h α hlt
  · have hα0 : 0 < |α| := heq ▸ hδ
    have hclosed : IsClosed {x | F x = 0} := isClosed_eq hF continuous_const
    have ht : Tendsto (fun n : ℕ => α * (1 + 1 / ((n : ℝ) + 1))) atTop (𝓝 α) := by
      have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have := (h0.const_add 1).const_mul α
      simpa using this
    apply hclosed.mem_of_tendsto ht
    refine Eventually.of_forall (fun n => ?_)
    apply h
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have h1 : |(1 : ℝ) + 1 / ((n : ℝ) + 1)| = 1 + 1 / ((n : ℝ) + 1) := abs_of_pos (by linarith)
    rw [abs_mul, h1, heq]; nlinarith

/-- **`lem:const-kernel`.**  Let `ψ` be a Selberg majorant for `N` and `δ₁` (the conjunction
provided by `Hyp.SelbergMajorant N δ₁`), with `0 < δ₁ ≤ 1/2`.  Then `∑_n ψ(n)` converges
(absolutely, `ψ ≥ 0`), `Ψ(0) = ∑_n ψ(n) = ψ̂(0) = N + δ₁⁻¹`, `Ψ(γ) = 0` when `‖γ‖ ≥ δ₁`, and
`|Ψ(γ)| ≤ N + δ₁⁻¹` for all `γ`.  The proof uses Mathlib's Poisson summation formula. -/
theorem kernel (N δ₁ : ℝ) (_hN : 0 < N) (hδ₁ : 0 < δ₁) (hδ₁2 : δ₁ ≤ 1 / 2) (ψ : ℝ → ℝ)
    (hψ : SelbergProps N δ₁ ψ) :
    Summable (fun n : ℤ => ψ n) ∧ (∑' n : ℤ, ψ n = N + δ₁⁻¹) ∧
    (∀ γ : ℝ, δ₁ ≤ distZ γ → ∑' n : ℤ, (ψ n : ℂ) * eC (n * γ) = 0) ∧
    (∀ γ : ℝ, ‖∑' n : ℤ, (ψ n : ℂ) * eC (n * γ)‖ ≤ N + δ₁⁻¹) := by
  obtain ⟨hc, h0, _h1, ⟨C, hC⟩, hint, hI, hF⟩ := hψ
  have hsum := summable_psi_int h0 C hC
  have hCc : ∀ t, ‖(ψ t : ℂ)‖ ≤ C / (1 + t ^ 2) := by
    intro t; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h0 t)]; exact hC t
  have hFc : Continuous (𝓕 (fun t : ℝ => (ψ t : ℂ))) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hint.ofReal
  have hF' : ∀ α, δ₁ ≤ |α| → 𝓕 (fun t : ℝ => (ψ t : ℂ)) α = 0 :=
    eq_zero_of_le_abs hFc hδ₁ hF
  have hnorm : ∀ γ : ℝ, ∀ n : ℤ, ‖(ψ n : ℂ) * eC (n * γ)‖ = ψ n := by
    intro γ n
    rw [norm_mul, norm_eC, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h0 _)]
  -- value at 0
  have hval : ∑' n : ℤ, ψ n = N + δ₁⁻¹ := by
    have h1 := Psi_eq_tsum_fourier hc C hCc δ₁ hF 0
    have h2 : ∑' k : ℤ, 𝓕 (fun t : ℝ => (ψ t : ℂ)) ((k : ℝ) - 0) =
        𝓕 (fun t : ℝ => (ψ t : ℂ)) 0 := by
      rw [tsum_eq_single 0]
      · simp
      · intro k hk
        apply hF'
        have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
        have : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast this
        simp only [sub_zero]; linarith
    have h3 : 𝓕 (fun t : ℝ => (ψ t : ℂ)) 0 = ((∫ t, ψ t : ℝ) : ℂ) := by
      rw [Real.fourier_real_eq]
      simp only [mul_zero, neg_zero, AddChar.map_zero_eq_one, one_smul]
      exact integral_complex_ofReal
    have h4 : Psi ψ 0 = ((∑' n : ℤ, ψ n : ℝ) : ℂ) := by
      unfold Psi
      rw [Complex.ofReal_tsum]
      congr 1; ext n; simp [eC_zero]
    rw [h4, h2, h3, hI] at h1
    exact_mod_cast h1
  refine ⟨hsum, hval, ?_, ?_⟩
  · intro γ hγ
    have h1 := Psi_eq_tsum_fourier hc C hCc δ₁ hF γ
    unfold Psi at h1
    rw [h1]
    have : ∀ k : ℤ, 𝓕 (fun t : ℝ => (ψ t : ℂ)) ((k : ℝ) - γ) = 0 := by
      intro k
      apply hF'
      have := round_le γ k
      unfold distZ at hγ
      rw [abs_sub_comm]; linarith
    simp [this]
  · intro γ
    have hs : Summable (fun n : ℤ => ‖(ψ n : ℂ) * eC (n * γ)‖) := by
      simp only [hnorm]; exact hsum
    calc ‖∑' n : ℤ, (ψ n : ℂ) * eC (n * γ)‖ ≤ ∑' n : ℤ, ‖(ψ n : ℂ) * eC (n * γ)‖ :=
          norm_tsum_le_tsum_norm hs
      _ = ∑' n : ℤ, ψ n := by simp only [hnorm]
      _ = N + δ₁⁻¹ := hval

/-! ### Expansions against the kernel -/

/-- Kernel facts used downstream (derived from `kernel`). -/
structure KernelFacts (ψ : ℝ → ℝ) (N δ₁ : ℝ) : Prop where
  nonneg : ∀ t, 0 ≤ ψ t
  ge_one : ∀ t ∈ Set.Icc (0 : ℝ) N, 1 ≤ ψ t
  summable : Summable (fun n : ℤ => ψ n)
  at_zero : Psi ψ 0 = ((N + δ₁⁻¹ : ℝ) : ℂ)
  vanish : ∀ γ : ℝ, δ₁ ≤ distZ γ → Psi ψ γ = 0
  bound : ∀ γ : ℝ, ‖Psi ψ γ‖ ≤ N + δ₁⁻¹

lemma kernelFacts_of (N δ₁ : ℝ) (hN : 0 < N) (hδ₁ : 0 < δ₁) (hδ₁2 : δ₁ ≤ 1 / 2) (ψ : ℝ → ℝ)
    (hψ : SelbergProps N δ₁ ψ) : KernelFacts ψ N δ₁ := by
  obtain ⟨hs, hv, hz, hb⟩ := kernel N δ₁ hN hδ₁ hδ₁2 ψ hψ
  refine ⟨hψ.2.1, hψ.2.2.1, hs, ?_, hz, hb⟩
  unfold Psi
  rw [← hv, Complex.ofReal_tsum]
  congr 1; ext n; simp [eC_zero]

lemma summable_psi_mul {ψ : ℝ → ℝ} (h0 : ∀ t, 0 ≤ ψ t) (hsum : Summable (fun n : ℤ => ψ n))
    (c : ℂ) (γ : ℝ) : Summable (fun n : ℤ => (ψ n : ℂ) * (c * eC (n * γ))) := by
  refine Summable.of_norm_bounded (g := fun n : ℤ => ψ n * ‖c‖) (hsum.mul_right _) ?_
  intro n
  rw [norm_mul, norm_mul, norm_eC, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (h0 _)]

lemma tsum_psi_trig {ψ : ℝ → ℝ} (h0 : ∀ t, 0 ≤ ψ t) (hsum : Summable (fun n : ℤ => ψ n))
    {ι : Type*} (s : Finset ι) (c : ι → ℂ) (γ : ι → ℝ) :
    ∑' n : ℤ, (ψ n : ℂ) * ∑ i ∈ s, c i * eC (n * γ i) = ∑ i ∈ s, c i * Psi ψ (γ i) := by
  simp_rw [Finset.mul_sum]
  rw [Summable.tsum_finsetSum (fun i _ => summable_psi_mul h0 hsum (c i) (γ i))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  unfold Psi
  rw [← tsum_mul_left]
  congr 1; ext n; ring

lemma summable_psi_trig {ψ : ℝ → ℝ} (h0 : ∀ t, 0 ≤ ψ t) (hsum : Summable (fun n : ℤ => ψ n))
    {ι : Type*} (s : Finset ι) (c : ι → ℂ) (γ : ι → ℝ) :
    Summable (fun n : ℤ => (ψ n : ℂ) * ∑ i ∈ s, c i * eC (n * γ i)) := by
  simp_rw [Finset.mul_sum]
  exact summable_sum (fun i _ => summable_psi_mul h0 hsum (c i) (γ i))

/-- A real function whose complexification is `ψ(n)` times a trigonometric polynomial is
summable, and its sum is computed by the kernel `Ψ`. -/
lemma tsum_real_of_expansion {ψ : ℝ → ℝ} (h0 : ∀ t, 0 ≤ ψ t)
    (hsum : Summable (fun n : ℤ => ψ n)) {ι : Type*} (s : Finset ι) (c : ι → ℂ) (γ : ι → ℝ)
    {F : ℤ → ℝ} (hF : ∀ n : ℤ, (F n : ℂ) = (ψ n : ℂ) * ∑ i ∈ s, c i * eC (n * γ i)) :
    Summable F ∧ ((∑' n : ℤ, F n : ℝ) : ℂ) = ∑ i ∈ s, c i * Psi ψ (γ i) := by
  have hfun : (fun n : ℤ => (F n : ℂ)) =
      fun n : ℤ => (ψ n : ℂ) * ∑ i ∈ s, c i * eC (n * γ i) := funext hF
  constructor
  · rw [← Complex.summable_ofReal, hfun]
    exact summable_psi_trig h0 hsum s c γ
  · rw [Complex.ofReal_tsum, hfun]
    exact tsum_psi_trig h0 hsum s c γ

/-- `|∑_b f(b) e(bx)|² = ∑_{b,b'} f(b) \overline{f(b')} e(x(b − b'))`. -/
lemma normSq_expand (B : Finset ℝ) (f : ℝ → ℂ) (x : ℝ) :
    ((‖∑ b ∈ B, f b * eC (b * x)‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ B ×ˢ B, f i.1 * conj (f i.2) * eC (x * (i.1 - i.2)) := by
  set S := ∑ b ∈ B, f b * eC (b * x) with hS
  have h1 : ((‖S‖ ^ 2 : ℝ) : ℂ) = S * conj S := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h1, Finset.sum_product]
  rw [hS, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun b' _ => ?_))
  rw [map_mul, conj_eC, show x * (b - b') = b * x + -(b' * x) by ring, eC_add]
  ring

/-- The diagonal: for a `δ`-well spaced `B` and `δ₁ ≤ δ`, only `b = b'` survives. -/
lemma diag_sum {ψ : ℝ → ℝ} {N δ₁ : ℝ} (hK : KernelFacts ψ N δ₁) {δ : ℝ} (hδ₁δ : δ₁ ≤ δ)
    (B : Finset ℝ) (hB : WellSpaced δ B) (c : ℝ × ℝ → ℂ) :
    ∑ i ∈ B ×ˢ B, c i * Psi ψ (i.1 - i.2) = ((N + δ₁⁻¹ : ℝ) : ℂ) * ∑ b ∈ B, c (b, b) := by
  rw [Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b hb => ?_)
  rw [Finset.sum_eq_single b]
  · simp [hK.at_zero, mul_comm]
  · intro b' hb' hne
    rw [hK.vanish _ (hδ₁δ.trans (hB b hb b' hb' (Ne.symm hne))), mul_zero]
  · intro h; exact absurd hb h

lemma norm_sum_le_l1 (B : Finset ℝ) (f : ℝ → ℂ) (x : ℝ) :
    ‖∑ b ∈ B, f b * eC (b * x)‖ ≤ ∑ b ∈ B, ‖f b‖ := by
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [norm_mul, norm_eC, mul_one]

lemma card_le_one_of_wellSpaced {δ : ℝ} (hδ : 1 / 2 < δ) {X : Finset ℝ} (hX : WellSpaced δ X) :
    X.card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  by_contra hne
  have h1 := hX a ha b hb hne
  have h2 : distZ (a - b) ≤ 1 / 2 := abs_sub_round _
  linarith

/-! ### The large sieve with the constant `N + δ⁻¹` -/

/-- **Dual large sieve** with the constant `N + δ⁻¹` (from Selberg's majorant via the kernel):
`∑_{1≤n≤N} |∑_{x∈X} c_x e(xn)|² ≤ (N + δ⁻¹) ∑_x |c_x|²` for `δ`-well spaced `X`. -/
theorem dual_large_sieve (H_Selberg : Hyp.SelbergMajorant) (N δ : ℝ) (hN : 0 < N) (hδ : 0 < δ)
    (X : Finset ℝ) (hX : WellSpaced δ X) (c : ℝ → ℂ) :
    ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, ‖∑ x ∈ X, c x * eC (x * n)‖ ^ 2 ≤
      (N + δ⁻¹) * ∑ x ∈ X, ‖c x‖ ^ 2 := by
  have hNδ : 0 ≤ N + δ⁻¹ := by positivity
  by_cases hδ2 : 1 / 2 < δ
  · -- at most one point
    have hcard := card_le_one_of_wellSpaced hδ2 hX
    rcases X.eq_empty_or_nonempty with hX0 | hXne
    · simp [hX0]
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 (le_antisymm hcard (Finset.card_pos.2 hXne))
      simp only [Finset.sum_singleton, norm_mul, norm_eC, mul_one]
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      have h1 : ((⌊N⌋₊ + 1 - 1 : ℕ) : ℝ) ≤ N := by
        simp only [Nat.add_sub_cancel]; exact Nat.floor_le hN.le
      have h2 : 0 ≤ ‖c a‖ ^ 2 := by positivity
      have h3 : 0 ≤ δ⁻¹ := by positivity
      nlinarith
  · push Not at hδ2
    obtain ⟨ψ, hψ⟩ := selberg_exists H_Selberg N δ hN hδ
    have hK := kernelFacts_of N δ hN hδ hδ2 ψ hψ
    set F : ℤ → ℝ := fun n => ψ n * ‖∑ x ∈ X, c x * eC (x * n)‖ ^ 2 with hFdef
    have hFexp : ∀ n : ℤ, (F n : ℂ) = (ψ n : ℂ) *
        ∑ i ∈ X ×ˢ X, (c i.1 * conj (c i.2)) * eC (n * (i.1 - i.2)) := by
      intro n
      simp only [hFdef]
      rw [Complex.ofReal_mul, normSq_expand]
    obtain ⟨hFs, hFt⟩ := tsum_real_of_expansion hK.nonneg hK.summable (X ×ˢ X)
      (fun i => c i.1 * conj (c i.2)) (fun i => i.1 - i.2) hFexp
    rw [diag_sum hK le_rfl X hX (fun i => c i.1 * conj (c i.2))] at hFt
    have hdiag : ∑ b ∈ X, c b * conj (c b) = ((∑ b ∈ X, ‖c b‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
    simp only at hFt
    rw [hdiag, ← Complex.ofReal_mul] at hFt
    have hFt' : ∑' n : ℤ, F n = (N + δ⁻¹) * ∑ b ∈ X, ‖c b‖ ^ 2 := by exact_mod_cast hFt
    rw [← hFt']
    calc ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, ‖∑ x ∈ X, c x * eC (x * n)‖ ^ 2
        ≤ ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, F n := by
          refine Finset.sum_le_sum (fun n hn => ?_)
          simp only [hFdef, Int.cast_natCast]
          have hn' := Finset.mem_Icc.1 hn
          have h1 : 1 ≤ ψ n := hK.ge_one _ ⟨by positivity,
            (Nat.cast_le.2 hn'.2).trans (Nat.floor_le hN.le)⟩
          have h2 : 0 ≤ ‖∑ x ∈ X, c x * eC (x * n)‖ ^ 2 := by positivity
          nlinarith
      _ = ∑ n ∈ (Finset.Icc 1 ⌊N⌋₊).map Nat.castEmbedding, F n := by
          rw [Finset.sum_map]; rfl
      _ ≤ ∑' n : ℤ, F n := by
          refine hFs.sum_le_tsum _ (fun n _ => ?_)
          simp only [hFdef]
          exact mul_nonneg (hK.nonneg _) (by positivity)

/-- Duality (as in `thm:constant`, dual form, following [Ra26, §7]): an upper bound for
`∑_n |∑_x \overline{S(x)} e(xn)|²` gives the dual inequality for `S(x) = ∑_n u_n e(xn)`. -/
lemma duality_aux (X : Finset ℝ) (I : Finset ℕ) (u : ℕ → ℂ) (D : ℝ) (hD : 0 ≤ D)
    (h : 0 < ∑ x ∈ X, ‖∑ n ∈ I, u n * eC (x * n)‖ ^ 2 →
      ∑ n ∈ I, ‖∑ x ∈ X, conj (∑ m ∈ I, u m * eC (x * m)) * eC (x * n)‖ ^ 2 ≤
        D * ∑ x ∈ X, ‖∑ n ∈ I, u n * eC (x * n)‖ ^ 2) :
    ∑ x ∈ X, ‖∑ n ∈ I, u n * eC (x * n)‖ ^ 2 ≤ D * ∑ n ∈ I, ‖u n‖ ^ 2 := by
  set S : ℝ → ℂ := fun x => ∑ n ∈ I, u n * eC (x * n) with hSdef
  set Sig := ∑ x ∈ X, ‖S x‖ ^ 2 with hSig
  set g : ℕ → ℂ := fun n => ∑ x ∈ X, conj (S x) * eC (x * n) with hgdef
  have hU : 0 ≤ ∑ n ∈ I, ‖u n‖ ^ 2 := by positivity
  rcases (show 0 ≤ Sig by positivity).lt_or_eq with hpos | hzero
  · have hg := h hpos
    have key : (Sig : ℂ) = ∑ n ∈ I, u n * g n := by
      simp only [hSig, hgdef]
      push_cast
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      have hSx : S x = ∑ n ∈ I, u n * eC (x * n) := rfl
      calc ((‖S x‖ : ℂ)) ^ 2 = conj (S x) * S x := by
            rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm]
        _ = conj (S x) * ∑ n ∈ I, u n * eC (x * n) := by rw [← hSx]
        _ = ∑ n ∈ I, u n * (conj (S x) * eC (x * n)) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun n _ => by ring)
    have h1 : Sig ≤ ∑ n ∈ I, ‖u n‖ * ‖g n‖ := by
      have : ‖(Sig : ℂ)‖ = Sig := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
      rw [← this, key]
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      exact Finset.sum_congr rfl (fun n _ => norm_mul _ _)
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq I (fun n => ‖u n‖) (fun n => ‖g n‖)
    have h3 : Sig ^ 2 ≤ (∑ n ∈ I, ‖u n‖ ^ 2) * (D * Sig) := by
      have h0 : 0 ≤ Sig := hpos.le
      calc Sig ^ 2 ≤ (∑ n ∈ I, ‖u n‖ * ‖g n‖) ^ 2 := pow_le_pow_left₀ h0 h1 2
        _ ≤ (∑ n ∈ I, ‖u n‖ ^ 2) * ∑ n ∈ I, ‖g n‖ ^ 2 := h2
        _ ≤ (∑ n ∈ I, ‖u n‖ ^ 2) * (D * Sig) := mul_le_mul_of_nonneg_left hg hU
    nlinarith
  · rw [← hzero]; positivity

/-- **Large sieve** with the constant `N + δ⁻¹`:
`∑_{x∈X} |∑_{1≤n≤N} u_n e(xn)|² ≤ (N + δ⁻¹) ∑_n |u_n|²` for `δ`-well spaced `X`
(`[MV73, Theorem 1]`; here deduced from Selberg's majorant). -/
theorem large_sieve (H_Selberg : Hyp.SelbergMajorant) (N δ : ℝ) (hN : 0 < N) (hδ : 0 < δ)
    (X : Finset ℝ) (hX : WellSpaced δ X) (u : ℕ → ℂ) :
    ∑ x ∈ X, ‖∑ n ∈ Finset.Icc 1 ⌊N⌋₊, u n * eC (x * n)‖ ^ 2 ≤
      (N + δ⁻¹) * ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, ‖u n‖ ^ 2 :=
  duality_aux X _ u _ (by positivity) (fun _ => by
    have h := dual_large_sieve H_Selberg N δ hN hδ X hX
      (fun x => conj (∑ m ∈ Finset.Icc 1 ⌊N⌋₊, u m * eC (x * m)))
    simp only [Complex.norm_conj] at h
    exact h)

/-! ### `prop:const-explicit` -/

/-- `s(f) = ‖f‖₁² / ‖f‖₂²` (with `0/0 = 0`). -/
def sF (B : Finset ℝ) (f : ℝ → ℂ) : ℝ := (∑ b ∈ B, ‖f b‖) ^ 2 / ∑ b ∈ B, ‖f b‖ ^ 2

lemma l2_pos {B : Finset ℝ} {f : ℝ → ℂ} (hf : ∃ b ∈ B, f b ≠ 0) :
    0 < ∑ b ∈ B, ‖f b‖ ^ 2 := by
  obtain ⟨b, hb, hfb⟩ := hf
  exact Finset.sum_pos' (fun i _ => by positivity) ⟨b, hb, by positivity⟩

lemma l1_sq_eq {B : Finset ℝ} {f : ℝ → ℂ} (hf : ∃ b ∈ B, f b ≠ 0) :
    (∑ b ∈ B, ‖f b‖) ^ 2 = sF B f * ∑ b ∈ B, ‖f b‖ ^ 2 := by
  unfold sF; field_simp [(l2_pos hf).ne']

lemma sF_nonneg (B : Finset ℝ) (f : ℝ → ℂ) : 0 ≤ sF B f := by unfold sF; positivity

/-- Cauchy's inequality: `s(f) ≤ |B|`. -/
lemma sF_le_card (B : Finset ℝ) (f : ℝ → ℂ) : sF B f ≤ B.card := by
  unfold sF
  rcases (show 0 ≤ ∑ b ∈ B, ‖f b‖ ^ 2 by positivity).lt_or_eq with h | h
  · rw [div_le_iff₀ h]
    have := Finset.sum_mul_sq_le_sq_mul_sq B (fun b => ‖f b‖) (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at this
    linarith
  · rw [← h, div_zero]; positivity

lemma Vmert_pos (z0 : ℝ) : 0 < Shared.Vmert z0 := by
  unfold Shared.Vmert
  apply Finset.prod_pos
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.1 hp).2.two_le
  have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
  linarith

lemma Hharm_pos {z : ℝ} (hz : 1 ≤ z) : 0 < Shared.Hharm z := by
  unfold Shared.Hharm
  apply Finset.sum_pos
  · intro m hm; have := (Finset.mem_Icc.1 hm).1; positivity
  · exact ⟨1, Finset.mem_Icc.2 ⟨le_rfl, (Nat.one_le_floor_iff z).2 hz⟩⟩

/-- Off-diagonal terms for one pair `(b, b')`, `γ = b − b'`: by the kernel bound and vanishing,
each fraction `a/q` contributes at most `(N + δ₁⁻¹)` if `‖γ + a/q‖ < δ₁` and nothing otherwise. -/
lemma offdiag_bound {ψ : ℝ → ℝ} {N δ₁ : ℝ} (hK : KernelFacts ψ N δ₁) (Q : Finset ℕ)
    (w : ℕ → ℝ) (c : ℂ) (γ : ℝ) :
    ‖∑ q ∈ Q, ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        ((w q : ℂ) * c) * Psi ψ (γ + (a : ℝ) / (q : ℝ))‖ ≤
      ‖c‖ * (N + δ₁⁻¹) * ∑ q ∈ Q, |w q| *
        (((Finset.range q).filter
          (fun a => Nat.Coprime a q ∧ distZ (γ + (a : ℝ) / (q : ℝ)) < δ₁)).card : ℝ) := by
  have hNδ : 0 ≤ N + δ₁⁻¹ := (norm_nonneg _).trans (hK.bound 0)
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun q _ => ?_)
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      ‖((w q : ℂ) * c) * Psi ψ (γ + (a : ℝ) / (q : ℝ))‖ ≤
        |w q| * ‖c‖ * (N + δ₁⁻¹) *
          (if distZ (γ + (a : ℝ) / (q : ℝ)) < δ₁ then (1 : ℝ) else 0) := by
    intro a _
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    split_ifs with hlt
    · rw [mul_one]
      exact mul_le_mul_of_nonneg_left (hK.bound _) (by positivity)
    · rw [hK.vanish _ (not_lt.1 hlt)]; simp
  refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, Finset.sum_boole, Finset.filter_filter]
  ring

/-- **`prop:const-explicit`, data form.**  The same bound as `prop_const_explicit` for *explicitly
given* sieve data `(Q, w, G, η, β)` satisfying the facts listed in
`Interface.SieveMajorantPackage` (hypothesis `hpkg`), with the exponent `η` of the data in `E₀`.
Instantiated with Ramaré's data (`ConstantSieve.Qset`, `w`, `G`, `eta z₀`, `beta`) this is the
paper's statement with `η = η(z₀)` (`Final.prop_const_explicit`). -/
theorem prop_const_explicit_of_data (H_Selberg : Hyp.SelbergMajorant) (z0 z : ℝ)
    (Q : Finset ℕ) (w : ℕ → ℝ) (G η : ℝ) (β : ℤ → ℝ)
    (hpkg : 1 ∈ Q ∧ (∀ q ∈ Q, 1 ≤ q) ∧ 0 < G ∧ w 1 = 1 / G ∧
      (∀ n : ℤ, 0 ≤ β n) ∧
      (∀ p : ℕ, p.Prime → z < p → β p = 1) ∧
      (∀ n : ℤ, (β n : ℂ) = ∑ q ∈ Q, (w q : ℂ) *
          ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            eC ((a : ℝ) * (n : ℝ) / (q : ℝ))) ∧
      Shared.Vmert z0 * Shared.Hharm z ≤ G ∧
      0 ≤ η ∧ η ≤ 0.4838 ∧ η * Real.log z0 ≤ 1.161 ∧
      ∀ γ δ' Q₁ : ℝ, 0 < δ' → δ' ≤ 1 / 2 → 1 ≤ Q₁ → 2 * δ' * Q₁ ^ 2 ≤ 1 →
        G * ∑ q ∈ Q.filter (fun q => 1 < q), |w q| *
            (((Finset.range q).filter
              (fun a => Nat.Coprime a q ∧ distZ (γ + (a : ℝ) / (q : ℝ)) < δ')).card : ℝ)
          ≤ 1 / (z0 - 1) +
            (Q₁ ^ (-(1 - η)) / (1 - (2 : ℝ) ^ (-(1 - η))) + 16 * δ' * z ^ (2 + 2 * η)))
    (N δ δ₁ : ℝ) (hN : 2 ≤ N) (_hz0 : 8 ≤ z0) (hz : 1 ≤ z) (_hδ : 0 < δ) (B : Finset ℝ)
    (hB : WellSpaced δ B) (f : ℝ → ℂ) (hf : ∃ b ∈ B, f b ≠ 0) (hδ₁ : 0 < δ₁) (hδ₁δ : δ₁ ≤ δ)
    (hδ₁2 : δ₁ < 1 / 2) :
      ∑ p ∈ Nat.primesLE ⌊N⌋₊, ‖∑ b ∈ B, f b * eC (b * p)‖ ^ 2 ≤
        (Nat.primeCounting ⌊z⌋₊ : ℝ) * sF B f * (∑ b ∈ B, ‖f b‖ ^ 2) +
        (N + δ₁⁻¹) / (Shared.Vmert z0 * Shared.Hharm z) * (∑ b ∈ B, ‖f b‖ ^ 2) *
          (1 + sF B f * (1 / (z0 - 1) +
            ((2 * δ₁) ^ ((1 - η) / 2) / (1 - (2 : ℝ) ^ (-(1 - η))) +
              16 * δ₁ * z ^ (2 + 2 * η)))) := by
  obtain ⟨h1Q, hQ1, hG, hw1, hβ0, hβp, hβexp, hVH, hη0, hη1, hηlog, hdy⟩ := hpkg
  have hN0 : 0 < N := by linarith
  have hδ₁2' : δ₁ ≤ 1 / 2 := hδ₁2.le
  obtain ⟨ψ, hψ⟩ := selberg_exists H_Selberg N δ₁ hN0 hδ₁
  have hK := kernelFacts_of N δ₁ hN0 hδ₁ hδ₁2' ψ hψ
  set L1 := ∑ b ∈ B, ‖f b‖ with hL1
  set L2 := ∑ b ∈ B, ‖f b‖ ^ 2 with hL2
  have hL2pos : 0 < L2 := l2_pos hf
  have hL1sq : L1 ^ 2 = sF B f * L2 := l1_sq_eq hf
  have hsF0 : 0 ≤ sF B f := sF_nonneg B f
  set D₁ := N + δ₁⁻¹ with hD₁
  have hD₁pos : 0 < D₁ := by positivity
  set E₀ := (2 * δ₁) ^ ((1 - η) / 2) / (1 - (2 : ℝ) ^ (-(1 - η))) +
    16 * δ₁ * z ^ (2 + 2 * η) with hE₀
  -- the choice `Q₁ = (2δ₁)^{-1/2}` in the dyadic lemma
  have h2δ : 0 < 2 * δ₁ := by positivity
  have h2δ1 : 2 * δ₁ ≤ 1 := by linarith
  set Q₁ : ℝ := (2 * δ₁) ^ (-(1 / 2 : ℝ)) with hQ₁
  have hQ₁1 : 1 ≤ Q₁ :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos h2δ h2δ1 (by norm_num)
  have hQ₁sq : 2 * δ₁ * Q₁ ^ 2 ≤ 1 := by
    rw [hQ₁, ← Real.rpow_natCast, ← Real.rpow_mul h2δ.le]
    norm_num
    rw [Real.rpow_neg_one, mul_inv_cancel₀ h2δ.ne']
  have hQ₁E : Q₁ ^ (-(1 - η)) = (2 * δ₁) ^ ((1 - η) / 2) := by
    rw [hQ₁, ← Real.rpow_mul h2δ.le]; congr 1; ring
  have hdy' : ∀ γ : ℝ, G * ∑ q ∈ Q.filter (fun q => 1 < q), |w q| *
      (((Finset.range q).filter
        (fun a => Nat.Coprime a q ∧ distZ (γ + (a : ℝ) / (q : ℝ)) < δ₁)).card : ℝ) ≤
      1 / (z0 - 1) + E₀ := by
    intro γ
    have := hdy γ δ₁ Q₁ hδ₁ hδ₁2' hQ₁1 hQ₁sq
    rwa [hQ₁E] at this
  have hE₀nn : 0 ≤ 1 / (z0 - 1) + E₀ := by
    refine le_trans ?_ (hdy' 0)
    exact mul_nonneg hG.le (Finset.sum_nonneg (fun q _ => by positivity))
  -- the exponential sum
  set S : ℝ → ℂ := fun x => ∑ b ∈ B, f b * eC (b * x) with hS
  have hSle : ∀ x, ‖S x‖ ^ 2 ≤ L1 ^ 2 := fun x =>
    pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le_l1 B f x) 2
  show ∑ p ∈ Nat.primesLE ⌊N⌋₊, ‖S p‖ ^ 2 ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not (Nat.primesLE ⌊N⌋₊) (fun p : ℕ => (p : ℝ) ≤ z)]
  -- small primes
  have hsmall : ∑ p ∈ (Nat.primesLE ⌊N⌋₊).filter (fun p : ℕ => (p : ℝ) ≤ z), ‖S p‖ ^ 2 ≤
      (Nat.primeCounting ⌊z⌋₊ : ℝ) * sF B f * L2 := by
    have hcard : ((Nat.primesLE ⌊N⌋₊).filter (fun p : ℕ => (p : ℝ) ≤ z)).card ≤
        Nat.primeCounting ⌊z⌋₊ := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      apply Finset.card_le_card
      intro p hp
      rw [Finset.mem_filter, Nat.mem_primesLE] at hp
      rw [Nat.mem_primesLE]
      exact ⟨Nat.le_floor hp.2, hp.1.2⟩
    calc _ ≤ ∑ p ∈ (Nat.primesLE ⌊N⌋₊).filter (fun p : ℕ => (p : ℝ) ≤ z), L1 ^ 2 :=
          Finset.sum_le_sum (fun p _ => hSle p)
      _ = (((Nat.primesLE ⌊N⌋₊).filter (fun p : ℕ => (p : ℝ) ≤ z)).card : ℝ) * L1 ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Nat.primeCounting ⌊z⌋₊ : ℝ) * L1 ^ 2 := by
          gcongr
      _ = _ := by rw [hL1sq]; ring
  -- large primes: majorant ψ β
  set F : ℤ → ℝ := fun n => ψ n * β n * ‖S n‖ ^ 2 with hF
  have hF0 : ∀ n, 0 ≤ F n := fun n => mul_nonneg (mul_nonneg (hK.nonneg _) (hβ0 _)) (by positivity)
  set idx := (B ×ˢ B) ×ˢ (Q.sigma (fun q => (Finset.range q).filter (fun a => Nat.Coprime a q)))
    with hidx
  have hFexp : ∀ n : ℤ, (F n : ℂ) = (ψ n : ℂ) * ∑ i ∈ idx,
      ((w i.2.1 : ℂ) * (f i.1.1 * conj (f i.1.2))) *
        eC (n * (i.1.1 - i.1.2 + (i.2.2 : ℝ) / (i.2.1 : ℝ))) := by
    intro n
    simp only [hF]
    rw [Complex.ofReal_mul, Complex.ofReal_mul, mul_assoc]
    congr 1
    rw [hβexp n, hS, normSq_expand, hidx, Finset.sum_product (B ×ˢ B), mul_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun bb _ => ?_)
    rw [Finset.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [show (n : ℝ) * (bb.1 - bb.2 + (a : ℝ) / (q : ℝ)) =
      (n : ℝ) * (bb.1 - bb.2) + (a : ℝ) * (n : ℝ) / (q : ℝ) by ring, eC_add]
    ring
  obtain ⟨hFs, hFt⟩ := tsum_real_of_expansion hK.nonneg hK.summable idx _ _ hFexp
  have hW : ∑ p ∈ (Nat.primesLE ⌊N⌋₊).filter (fun p : ℕ => ¬ (p : ℝ) ≤ z), ‖S p‖ ^ 2 ≤
      ∑' n : ℤ, F n := by
    calc _ ≤ ∑ p ∈ (Nat.primesLE ⌊N⌋₊).filter (fun p : ℕ => ¬ (p : ℝ) ≤ z), F p := by
          refine Finset.sum_le_sum (fun p hp => ?_)
          rw [Finset.mem_filter, Nat.mem_primesLE] at hp
          have hpN : (p : ℝ) ≤ N := (Nat.cast_le.2 hp.1.1).trans (Nat.floor_le hN0.le)
          have hβ1 : β p = 1 := hβp p hp.1.2 (not_le.1 hp.2)
          have hψ1 : 1 ≤ ψ p := hK.ge_one _ ⟨by positivity, hpN⟩
          simp only [hF, Int.cast_natCast, hβ1, mul_one]
          have : 0 ≤ ‖S p‖ ^ 2 := by positivity
          nlinarith
      _ = ∑ n ∈ ((Nat.primesLE ⌊N⌋₊).filter (fun p : ℕ => ¬ (p : ℝ) ≤ z)).map
            Nat.castEmbedding, F n := by
          rw [Finset.sum_map]; rfl
      _ ≤ ∑' n : ℤ, F n := hFs.sum_le_tsum _ (fun n _ => hF0 n)
  -- decomposition into the diagonal `q = 1` and the off-diagonal `q > 1`
  set A : ℕ → Finset ℕ := fun q => (Finset.range q).filter (fun a => Nat.Coprime a q) with hA
  set Sig1 : ℂ := ∑ bb ∈ B ×ˢ B, ((w 1 : ℂ) * (f bb.1 * conj (f bb.2))) *
    Psi ψ (bb.1 - bb.2) with hSig1
  set Sig2 : ℂ := ∑ bb ∈ B ×ˢ B, ∑ q ∈ Q.filter (fun q => 1 < q), ∑ a ∈ A q,
    ((w q : ℂ) * (f bb.1 * conj (f bb.2))) * Psi ψ (bb.1 - bb.2 + (a : ℝ) / (q : ℝ))
    with hSig2
  have hQsplit : Q.filter (fun q => ¬ 1 < q) = {1} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_singleton, not_lt]
    constructor
    · rintro ⟨hq, hq1⟩; exact le_antisymm hq1 (hQ1 q hq)
    · rintro rfl; exact ⟨h1Q, le_rfl⟩
  have hA1 : A 1 = {0} := by simp [hA]
  have hdecomp : ∑ i ∈ idx, ((w i.2.1 : ℂ) * (f i.1.1 * conj (f i.1.2))) *
      Psi ψ (i.1.1 - i.1.2 + (i.2.2 : ℝ) / (i.2.1 : ℝ)) = Sig1 + Sig2 := by
    rw [hidx, Finset.sum_product (B ×ˢ B), hSig1, hSig2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun bb _ => ?_)
    rw [Finset.sum_sigma, ← Finset.sum_filter_add_sum_filter_not Q (fun q => 1 < q), hQsplit,
      Finset.sum_singleton, add_comm]
    congr 1
    show ∑ a ∈ A 1, _ = _
    rw [hA1, Finset.sum_singleton]
    simp
  have hSig1eq : Sig1 = ((D₁ * w 1 * L2 : ℝ) : ℂ) := by
    rw [hSig1, diag_sum hK hδ₁δ B hB (fun bb => (w 1 : ℂ) * (f bb.1 * conj (f bb.2)))]
    simp only
    rw [← Finset.mul_sum, hL2]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hD₁]; push_cast; ring
  have hSig2le : ‖Sig2‖ ≤ D₁ * ((1 / (z0 - 1) + E₀) / G) * L1 ^ 2 := by
    rw [hSig2]
    refine (norm_sum_le _ _).trans ?_
    have hper : ∀ bb ∈ B ×ˢ B, ‖∑ q ∈ Q.filter (fun q => 1 < q), ∑ a ∈ A q,
        ((w q : ℂ) * (f bb.1 * conj (f bb.2))) * Psi ψ (bb.1 - bb.2 + (a : ℝ) / (q : ℝ))‖ ≤
        D₁ * ((1 / (z0 - 1) + E₀) / G) * (‖f bb.1‖ * ‖f bb.2‖) := by
      intro bb _
      refine (offdiag_bound hK (Q.filter (fun q => 1 < q)) w _ (bb.1 - bb.2)).trans ?_
      rw [norm_mul, Complex.norm_conj]
      have h2 := hdy' (bb.1 - bb.2)
      have h3 : ∑ q ∈ Q.filter (fun q => 1 < q), |w q| *
          (((Finset.range q).filter (fun a => Nat.Coprime a q ∧
            distZ (bb.1 - bb.2 + (a : ℝ) / (q : ℝ)) < δ₁)).card : ℝ) ≤
          (1 / (z0 - 1) + E₀) / G := by
        rw [le_div_iff₀ hG]; linarith
      have h4 : 0 ≤ ‖f bb.1‖ * ‖f bb.2‖ := by positivity
      calc ‖f bb.1‖ * ‖f bb.2‖ * D₁ * _ ≤ ‖f bb.1‖ * ‖f bb.2‖ * D₁ * ((1 / (z0 - 1) + E₀) / G) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = _ := by ring
    refine (Finset.sum_le_sum hper).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, Finset.sum_product, hL1, sq, Finset.sum_mul_sum]
  -- the large primes
  have hT : ∑' n : ℤ, F n ≤ D₁ * w 1 * L2 + D₁ * ((1 / (z0 - 1) + E₀) / G) * L1 ^ 2 := by
    rw [hdecomp, hSig1eq] at hFt
    have hre : ∑' n : ℤ, F n = (((D₁ * w 1 * L2 : ℝ) : ℂ) + Sig2).re := by
      rw [← hFt]; simp
    rw [hre, Complex.add_re, Complex.ofReal_re]
    have := Complex.re_le_norm Sig2
    linarith
  -- assembly
  have hVHpos : 0 < Shared.Vmert z0 * Shared.Hharm z := mul_pos (Vmert_pos z0) (Hharm_pos hz)
  have hfin : D₁ * w 1 * L2 + D₁ * ((1 / (z0 - 1) + E₀) / G) * L1 ^ 2 =
      D₁ / G * L2 * (1 + sF B f * (1 / (z0 - 1) + E₀)) := by
    rw [hw1, hL1sq]; field_simp
  have hG' : D₁ / G ≤ D₁ / (Shared.Vmert z0 * Shared.Hharm z) :=
    div_le_div_of_nonneg_left hD₁pos.le hVHpos hVH
  have hbr : 0 ≤ L2 * (1 + sF B f * (1 / (z0 - 1) + E₀)) := by positivity
  calc _ ≤ (Nat.primeCounting ⌊z⌋₊ : ℝ) * sF B f * L2 +
        D₁ / G * L2 * (1 + sF B f * (1 / (z0 - 1) + E₀)) := by
        rw [← hfin]; exact add_le_add hsmall (hW.trans hT)
    _ ≤ (Nat.primeCounting ⌊z⌋₊ : ℝ) * sF B f * L2 +
        D₁ / (Shared.Vmert z0 * Shared.Hharm z) * L2 * (1 + sF B f * (1 / (z0 - 1) + E₀)) := by
        have := mul_le_mul_of_nonneg_right hG' hbr
        nlinarith

/-- **`prop:const-explicit`.**  For `N ≥ 2`, `z₀ ≥ 8`, `z ≥ 1`, a `δ`-well spaced `B`,
`f ≢ 0` on `B` and `0 < δ₁ ≤ δ`, `δ₁ < 1/2`:
`∑_{p≤N} |S_f(p)|² ≤ π(z) s(f) ‖f‖₂² + (N + δ₁⁻¹)/(V(z₀) H(z)) ‖f‖₂² (1 + s(f)(1/(z₀−1) + E₀))`,
with `E₀ = (2δ₁)^{(1−η)/2}/(1 − 2^{−(1−η)}) + 16 δ₁ z^{2+2η}`.  Here `η` is the exponent supplied
by the sieve package (`Interface.SieveMajorantPackage`); the paper's `η(z₀)` satisfies the same
bounds `0 ≤ η ≤ 0.4838`, `η log z₀ ≤ 1.161`, which are all that is used downstream.  The form with
`η = η(z₀)` literally is `prop_const_explicit_of_data` applied to Ramaré's data
(`Final.prop_const_explicit`). -/
theorem prop_const_explicit (H_Selberg : Hyp.SelbergMajorant)
    (H_ConstantSieve_package : ∀ z0 z : ℝ, 8 ≤ z0 → 1 ≤ z →
      Interface.SieveMajorantPackage z0 z)
    (N z0 z δ δ₁ : ℝ) (hN : 2 ≤ N) (hz0 : 8 ≤ z0) (hz : 1 ≤ z) (hδ : 0 < δ) (B : Finset ℝ)
    (hB : WellSpaced δ B) (f : ℝ → ℂ) (hf : ∃ b ∈ B, f b ≠ 0) (hδ₁ : 0 < δ₁) (hδ₁δ : δ₁ ≤ δ)
    (hδ₁2 : δ₁ < 1 / 2) :
    ∃ η : ℝ, 0 ≤ η ∧ η ≤ 0.4838 ∧ η * Real.log z0 ≤ 1.161 ∧
      ∑ p ∈ Nat.primesLE ⌊N⌋₊, ‖∑ b ∈ B, f b * eC (b * p)‖ ^ 2 ≤
        (Nat.primeCounting ⌊z⌋₊ : ℝ) * sF B f * (∑ b ∈ B, ‖f b‖ ^ 2) +
        (N + δ₁⁻¹) / (Shared.Vmert z0 * Shared.Hharm z) * (∑ b ∈ B, ‖f b‖ ^ 2) *
          (1 + sF B f * (1 / (z0 - 1) +
            ((2 * δ₁) ^ ((1 - η) / 2) / (1 - (2 : ℝ) ^ (-(1 - η))) +
              16 * δ₁ * z ^ (2 + 2 * η)))) := by
  obtain ⟨Q, w, G, η, β, h1Q, hQ1, hG, hw1, hβ0, hβp, hβexp, hVH, hη0, hη1, hηlog, hdy⟩ :=
    H_ConstantSieve_package z0 z hz0 hz
  exact ⟨η, hη0, hη1, hηlog, prop_const_explicit_of_data H_Selberg z0 z Q w G η β
    ⟨h1Q, hQ1, hG, hw1, hβ0, hβp, hβexp, hVH, hη0, hη1, hηlog, hdy⟩ N δ δ₁ hN hz0 hz hδ B hB f hf
    hδ₁ hδ₁δ hδ₁2⟩

/-! ### Elementary asymptotic inputs for `prop:const-asymp` -/

/-- `m(x) = (∏_{p≤x} p/(p−1)) / log x`; Mertens' third theorem says `m(x) → e^γ`. -/
def Mfun (x : ℝ) : ℝ := (∏ p ∈ Nat.primesLE ⌊x⌋₊, ((p : ℝ) / ((p : ℝ) - 1))) / Real.log x

/-- The function `a(t)` of the proof of `prop:const-asymp` (with `z₀ = t log t`). -/
def afun (t : ℝ) : ℝ :=
  Mfun (t * Real.log t) * (Real.log (t * Real.log t) / Real.log t) *
    (1 + 1.161 / Real.log t) * (1 + 2 / Real.log t)

lemma tendsto_afun (H_Mertens : Hyp.MertensThird) : Tendsto afun atTop (𝓝 eγ) := by
  have h1 : Tendsto (fun t : ℝ => t * Real.log t) atTop atTop :=
    tendsto_id.atTop_mul_atTop₀ Real.tendsto_log_atTop
  have h2 : Tendsto (fun t : ℝ => Mfun (t * Real.log t)) atTop (𝓝 eγ) := H_Mertens.comp h1
  have hll : Tendsto (fun t : ℝ => Real.log (Real.log t) / Real.log t) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp Real.tendsto_log_atTop
  have h3 : Tendsto (fun t : ℝ => Real.log (t * Real.log t) / Real.log t) atTop (𝓝 1) := by
    have := hll.const_add 1
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop (Real.exp 1)] with t ht
    have ht0 : 0 < t := lt_trans (Real.exp_pos 1) ht
    have hlt : 1 < Real.log t := by rwa [Real.lt_log_iff_exp_lt ht0]
    rw [Real.log_mul ht0.ne' (by linarith)]
    field_simp
  have h4 : ∀ c : ℝ, Tendsto (fun t : ℝ => 1 + c / Real.log t) atTop (𝓝 1) := by
    intro c
    have := (tendsto_const_nhds (x := c)).div_atTop Real.tendsto_log_atTop
    simpa using this.const_add 1
  have := ((h2.mul h3).mul (h4 1.161)).mul (h4 2)
  unfold afun; simpa using this

lemma tendsto_cfun {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun N : ℝ => (1 + N ^ (-(2 * κ))) * (1 + 8 * N ^ (-(7 / 40 : ℝ)) + 16 * N ^ (-κ)))
      atTop (𝓝 1) := by
  have a := tendsto_rpow_neg_atTop (y := 2 * κ) (by positivity)
  have b := tendsto_rpow_neg_atTop (y := (7 / 40 : ℝ)) (by norm_num)
  have c := tendsto_rpow_neg_atTop (y := κ) hκ
  have := (a.const_add 1).mul (((b.const_mul 8).const_add 1).add (c.const_mul 16))
  simpa using this

lemma tendsto_log_mul_rpow :
    Tendsto (fun N : ℝ => Real.log N * N ^ (-(9 / 20 : ℝ))) atTop (𝓝 0) := by
  have := (isLittleO_log_rpow_atTop (r := (9 / 20 : ℝ)) (by norm_num)).tendsto_div_nhds_zero
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [Real.rpow_neg hN.le, div_eq_mul_inv]

lemma primeCounting_le_self (n : ℕ) : Nat.primeCounting n ≤ n := by
  rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Icc_one]
  refine (Finset.card_filter_le _ _).trans ?_
  simp

lemma log_le_Hharm {z : ℝ} (hz : 1 ≤ z) : Real.log z ≤ Shared.Hharm z := by
  have h1 : Shared.Hharm z = (harmonic ⌊z⌋₊ : ℝ) := by
    rw [harmonic_eq_sum_Icc, Shared.Hharm]; push_cast
    refine Finset.sum_congr rfl (fun m _ => by rw [one_div])
  rw [h1]
  refine le_trans ?_ (log_add_one_le_harmonic ⌊z⌋₊)
  apply Real.log_le_log (by linarith)
  push_cast
  exact (Nat.lt_floor_add_one z).le

lemma inv_Vmert_le (z0 : ℝ) :
    1 / Shared.Vmert z0 ≤ ∏ p ∈ Nat.primesLE ⌊z0⌋₊, ((p : ℝ) / ((p : ℝ) - 1)) := by
  have heq : 1 / Shared.Vmert z0 =
      ∏ p ∈ (Finset.range ⌈z0⌉₊).filter Nat.Prime, ((p : ℝ) / ((p : ℝ) - 1)) := by
    rw [Shared.Vmert, one_div, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.1 hp).2.two_le
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    field_simp
  rw [heq]
  apply Finset.prod_le_prod_of_subset_of_one_le₀
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_range] at hp
    rw [Nat.mem_primesLE]
    refine ⟨Nat.le_floor ?_, hp.2⟩
    exact (Nat.lt_ceil.1 hp.1).le
  · intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.1 hp).2.two_le
    exact div_nonneg (by linarith) (by linarith)
  · intro p hp _
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.1 hp).2.two_le
    rw [le_div_iff₀ (by linarith)]; linarith

lemma prod_ratio_pos (x : ℝ) : 0 < ∏ p ∈ Nat.primesLE ⌊x⌋₊, ((p : ℝ) / ((p : ℝ) - 1)) := by
  apply Finset.prod_pos
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.1 hp).2.two_le
  exact div_pos (by linarith) (by linarith)

/-- `1/(1 − 2^{−(1−η)}) ≤ 4` for `0 ≤ η ≤ 1/2`. -/
lemma inv_one_sub_two_rpow_le {η : ℝ} (hη1 : η ≤ 1 / 2) :
    0 < 1 - (2 : ℝ) ^ (-(1 - η)) ∧ 1 / (1 - (2 : ℝ) ^ (-(1 - η))) ≤ 4 := by
  have h1 : (2 : ℝ) ^ (-(1 - η)) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h2 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
    set y := (2 : ℝ) ^ (-(1 / 2 : ℝ)) with hy
    have hy0 : 0 ≤ y := Real.rpow_nonneg (by norm_num) _
    have hy2 : y ^ 2 = 1 / 2 := by
      rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    nlinarith
  have h3 : 1 / 4 ≤ 1 - (2 : ℝ) ^ (-(1 - η)) := by linarith
  refine ⟨by linarith, ?_⟩
  rw [div_le_iff₀ (by linarith)]; linarith


/-! ### `prop:const-asymp` -/

lemma factor_bound {u κ c : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) (hκ0 : 0 < κ) (hκu : κ ≤ u / 64)
    (hc : c ≤ 1 + u / 8) : 2 * c / (1 - 4 * κ) ≤ 2 + u := by
  have h14 : 0 < 1 - 4 * κ := by linarith
  have hinv : 1 / (1 - 4 * κ) ≤ 1 + u / 8 := by
    rw [div_le_iff₀ h14]; nlinarith
  have h1 : 2 * c / (1 - 4 * κ) = 2 * c * (1 / (1 - 4 * κ)) := by ring
  rw [h1]
  calc 2 * c * (1 / (1 - 4 * κ)) ≤ 2 * (1 + u / 8) * (1 + u / 8) :=
        mul_le_mul (by linarith) hinv (by positivity) (by positivity)
    _ ≤ 2 + u := by nlinarith

lemma combine_const {e ε ε₁ u : ℝ} (hε₁ : 0 < ε₁) (hε₁le : ε₁ ≤ ε)
    (hε₁1 : ε₁ ≤ 1) (hu0 : 0 ≤ u) (hue : u * (e + 1) = ε₁ / 4) :
    ε₁ / 4 + (2 + u) * (e + ε₁ / 8) ≤ 2 * e + ε := by
  have h1 : u * (ε₁ / 8) ≤ u * 1 := mul_le_mul_of_nonneg_left (by linarith) hu0
  nlinarith

/-- The `E₀` term of `prop:const-explicit` in the regime of `prop:const-asymp`. -/
lemma E0_bound {N t δ₁ η κ ηp z x : ℝ} (hN1 : 1 ≤ N) (hκ20 : κ ≤ 1 / 20)
    (htN : t ≤ N ^ κ) (ht0 : 0 < t) (hδ₁pos : 0 < δ₁) (hδ₁x : δ₁ ≤ x)
    (hxdef : x = N ^ (-1 + 2 * κ)) (hz1 : 1 ≤ z) (hzpow : z ^ (2 + 2 * ηp) = N ^ (1 - 4 * κ))
    (hηηp : η ≤ ηp) (hη1 : η ≤ 1 / 2) (hδ₁2 : δ₁ < 1 / 2) :
    0 ≤ (2 * δ₁) ^ ((1 - η) / 2) / (1 - (2 : ℝ) ^ (-(1 - η))) + 16 * δ₁ * z ^ (2 + 2 * η) ∧
    t * ((2 * δ₁) ^ ((1 - η) / 2) / (1 - (2 : ℝ) ^ (-(1 - η))) + 16 * δ₁ * z ^ (2 + 2 * η)) ≤
      8 * N ^ (-(7 / 40 : ℝ)) + 16 * N ^ (-κ) := by
  have hN0 : 0 < N := by linarith
  obtain ⟨hden, hden4⟩ := inv_one_sub_two_rpow_le hη1
  have h2δ : 0 < 2 * δ₁ := by positivity
  have hx910 : x ≤ N ^ (-(9 / 10 : ℝ)) :=
    hxdef ▸ Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hfirst : (2 * δ₁) ^ ((1 - η) / 2) / (1 - (2 : ℝ) ^ (-(1 - η))) ≤
      8 * N ^ (-(9 / 40 : ℝ)) := by
    have h1 : (2 * δ₁) ^ ((1 - η) / 2) ≤ (2 * δ₁) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge h2δ (by linarith) (by linarith)
    have h2 : (2 * δ₁) ^ (1 / 4 : ℝ) ≤ (2 * N ^ (-(9 / 10 : ℝ))) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow h2δ.le (by linarith) (by norm_num)
    have h3 : (2 * N ^ (-(9 / 10 : ℝ))) ^ (1 / 4 : ℝ) =
        (2 : ℝ) ^ (1 / 4 : ℝ) * N ^ (-(9 / 40 : ℝ)) := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hN0.le _), ← Real.rpow_mul hN0.le]
      norm_num
    have h4 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
      have := Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num)
        (show (1 / 4 : ℝ) ≤ 1 by norm_num)
      rwa [Real.rpow_one] at this
    have h5 : 0 ≤ N ^ (-(9 / 40 : ℝ)) := Real.rpow_nonneg hN0.le _
    have h6 : (2 * δ₁) ^ ((1 - η) / 2) ≤ 2 * N ^ (-(9 / 40 : ℝ)) :=
      ((h1.trans h2).trans h3.le).trans (mul_le_mul_of_nonneg_right h4 h5)
    rw [div_eq_mul_one_div]
    calc (2 * δ₁) ^ ((1 - η) / 2) * (1 / (1 - (2 : ℝ) ^ (-(1 - η))))
        ≤ (2 * N ^ (-(9 / 40 : ℝ))) * 4 := mul_le_mul h6 hden4 (by positivity) (by positivity)
      _ = 8 * N ^ (-(9 / 40 : ℝ)) := by ring
  have hsecond : 16 * δ₁ * z ^ (2 + 2 * η) ≤ 16 * N ^ (-(2 * κ)) := by
    have h1 : z ^ (2 + 2 * η) ≤ z ^ (2 + 2 * ηp) :=
      Real.rpow_le_rpow_of_exponent_le hz1 (by linarith)
    have h3 : x * N ^ (1 - 4 * κ) = N ^ (-(2 * κ)) := by
      rw [hxdef, ← Real.rpow_add hN0]; congr 1; ring
    have h4 : 0 ≤ z ^ (2 + 2 * η) := Real.rpow_nonneg (by linarith) _
    have h5 : δ₁ * z ^ (2 + 2 * η) ≤ x * N ^ (1 - 4 * κ) := by
      rw [← hzpow]
      exact mul_le_mul hδ₁x h1 h4 (hδ₁pos.le.trans hδ₁x)
    linarith
  have ht20 : t ≤ N ^ (1 / 20 : ℝ) :=
    htN.trans (Real.rpow_le_rpow_of_exponent_le hN1 hκ20)
  have hn2p : 0 ≤ N ^ (-(2 * κ)) := Real.rpow_nonneg hN0.le _
  constructor
  · have : 0 ≤ (2 * δ₁) ^ ((1 - η) / 2) := Real.rpow_nonneg h2δ.le _
    have : 0 ≤ z ^ (2 + 2 * η) := Real.rpow_nonneg (by linarith) _
    have : 0 ≤ 1 - (2 : ℝ) ^ (-(1 - η)) := hden.le
    positivity
  · have h1 : t * N ^ (-(9 / 40 : ℝ)) ≤ N ^ (-(7 / 40 : ℝ)) := by
      calc t * N ^ (-(9 / 40 : ℝ)) ≤ N ^ (1 / 20 : ℝ) * N ^ (-(9 / 40 : ℝ)) :=
            mul_le_mul_of_nonneg_right ht20 (Real.rpow_nonneg hN0.le _)
        _ = N ^ (-(7 / 40 : ℝ)) := by rw [← Real.rpow_add hN0]; norm_num
    have h2 : t * N ^ (-(2 * κ)) ≤ N ^ (-κ) := by
      calc t * N ^ (-(2 * κ)) ≤ N ^ κ * N ^ (-(2 * κ)) := mul_le_mul_of_nonneg_right htN hn2p
        _ = N ^ (-κ) := by rw [← Real.rpow_add hN0]; congr 1; ring
    have h3 : t * ((2 * δ₁) ^ ((1 - η) / 2) / (1 - (2 : ℝ) ^ (-(1 - η))) +
        16 * δ₁ * z ^ (2 + 2 * η)) ≤ t * (8 * N ^ (-(9 / 40 : ℝ)) + 16 * N ^ (-(2 * κ))) :=
      mul_le_mul_of_nonneg_left (by linarith) ht0.le
    have h4 : t * (8 * N ^ (-(9 / 40 : ℝ)) + 16 * N ^ (-(2 * κ))) =
        8 * (t * N ^ (-(9 / 40 : ℝ))) + 16 * (t * N ^ (-(2 * κ))) := by ring
    linarith

/-- The bracket `1 + s(f)(1/(z₀−1) + E₀)` with `z₀ = t log t`. -/
lemma bracket_bound {t sf E a b : ℝ} (ht8 : 8 ≤ t) (hsf0 : 0 ≤ sf) (hsF : sf ≤ t)
    (hE0 : 0 ≤ E) (htE : t * E ≤ a + b) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ 1 + sf * (1 / (t * Real.log t - 1) + E) ∧
    1 + sf * (1 / (t * Real.log t - 1) + E) ≤ (1 + 2 / Real.log t) * (1 + a + b) := by
  have ht0 : 0 < t := by linarith
  have hℓ1 : 1 ≤ Real.log t := by
    have : 1 < Real.log t := by
      rw [Real.lt_log_iff_exp_lt ht0]
      have := Real.exp_one_lt_d9; linarith
    linarith
  have hℓ0 : 0 < Real.log t := by linarith
  have hz0 : 8 ≤ t * Real.log t := le_trans ht8 (le_mul_of_one_le_right ht0.le hℓ1)
  have hz0t : t / (t * Real.log t - 1) ≤ 2 / Real.log t := by
    have h1 : t * Real.log t / 2 ≤ t * Real.log t - 1 := by linarith
    have h2 : 0 < t * Real.log t / 2 := by positivity
    calc t / (t * Real.log t - 1) ≤ t / (t * Real.log t / 2) :=
          div_le_div_of_nonneg_left ht0.le h2 h1
      _ = 2 / Real.log t := by field_simp
  have hz01 : 0 ≤ 1 / (t * Real.log t - 1) := by
    have : 0 < t * Real.log t - 1 := by linarith
    positivity
  constructor
  · have := mul_nonneg hsf0 (add_nonneg hz01 hE0); linarith
  · have h1 : sf * (1 / (t * Real.log t - 1) + E) ≤ t * (1 / (t * Real.log t - 1) + E) :=
      mul_le_mul_of_nonneg_right hsF (by linarith)
    have h2 : t * (1 / (t * Real.log t - 1) + E) = t / (t * Real.log t - 1) + t * E := by ring
    have h3 : 0 ≤ 2 / Real.log t * (a + b) := by positivity
    have h4 : (1 + 2 / Real.log t) * (1 + a + b) =
        1 + 2 / Real.log t + (a + b) + 2 / Real.log t * (a + b) := by ring
    linarith

/-- The contribution `π(z) s(f) ‖f‖₂²` of the small primes is negligible. -/
lemma small_primes_bound {N t z sf L2 D ε₁ : ℝ} (hN1 : 1 ≤ N) (hLg : 0 < Real.log N)
    (hz1 : 1 ≤ z) (hzN : z ≤ N ^ (1 / 2 : ℝ)) (ht20 : t ≤ N ^ (1 / 20 : ℝ)) (ht0 : 0 < t)
    (hsf0 : 0 ≤ sf) (hsF : sf ≤ t) (hL2 : 0 ≤ L2) (hND : N ≤ D) (hℓ1 : 1 ≤ Real.log t)
    (hNl : Real.log N * N ^ (-(9 / 20 : ℝ)) ≤ ε₁ / 4) (hε₁ : 0 < ε₁) :
    (Nat.primeCounting ⌊z⌋₊ : ℝ) * sf * L2 ≤ ε₁ / 4 * (D * L2 * (Real.log t / Real.log N)) := by
  have hN0 : 0 < N := by linarith
  have hDpos : 0 < D := by linarith
  have h1 : (Nat.primeCounting ⌊z⌋₊ : ℝ) ≤ z :=
    (Nat.cast_le.2 (primeCounting_le_self _)).trans (Nat.floor_le (by linarith))
  have h2 : (Nat.primeCounting ⌊z⌋₊ : ℝ) * sf ≤ z * t := mul_le_mul h1 hsF hsf0 (by linarith)
  have h3 : z * t ≤ N ^ (11 / 20 : ℝ) := by
    calc z * t ≤ N ^ (1 / 2 : ℝ) * N ^ (1 / 20 : ℝ) :=
          mul_le_mul hzN ht20 ht0.le (Real.rpow_nonneg hN0.le _)
      _ = N ^ (11 / 20 : ℝ) := by rw [← Real.rpow_add hN0]; norm_num
  have h4 : N ^ (11 / 20 : ℝ) = N * N ^ (-(9 / 20 : ℝ)) := by
    rw [← Real.rpow_one_add' hN0.le (by norm_num)]; norm_num
  have h5 : N ^ (11 / 20 : ℝ) * Real.log N ≤ ε₁ / 4 * N := by
    rw [h4]
    have := mul_le_mul_of_nonneg_left hNl hN0.le
    calc N * N ^ (-(9 / 20 : ℝ)) * Real.log N = N * (Real.log N * N ^ (-(9 / 20 : ℝ))) := by
          ring
      _ ≤ N * (ε₁ / 4) := this
      _ = ε₁ / 4 * N := by ring
  have h6 : z * t ≤ ε₁ / 4 * (D * (Real.log t / Real.log N)) := by
    have h7 : N ^ (11 / 20 : ℝ) ≤ ε₁ / 4 * N / Real.log N := by
      rw [le_div_iff₀ hLg]; linarith
    have h8 : ε₁ / 4 * N / Real.log N ≤ ε₁ / 4 * (D * (Real.log t / Real.log N)) := by
      rw [show ε₁ / 4 * (D * (Real.log t / Real.log N)) = ε₁ / 4 * (D * Real.log t) /
        Real.log N by ring]
      apply div_le_div_of_nonneg_right _ hLg.le
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact hND.trans (le_mul_of_one_le_right hDpos.le hℓ1)
    linarith
  calc (Nat.primeCounting ⌊z⌋₊ : ℝ) * sf * L2 ≤ z * t * L2 :=
        mul_le_mul_of_nonneg_right h2 hL2
    _ ≤ ε₁ / 4 * (D * (Real.log t / Real.log N)) * L2 := mul_le_mul_of_nonneg_right h6 hL2
    _ = ε₁ / 4 * (D * L2 * (Real.log t / Real.log N)) := by ring

/-- The main term of `prop:const-explicit` in the regime of `prop:const-asymp`. -/
lemma main_term_bound {D₁ D V H L2 br P0 a ℓ Lg ηp κ u e ε₁ n2 c1 : ℝ}
    (hD₁ : D₁ ≤ D * (1 + n2)) (hD : 0 ≤ D) (hn2 : 0 ≤ n2)
    (hV : 0 < V) (hH : 0 < H) (hVinv : 1 / V ≤ P0) (hP0 : 0 ≤ P0)
    (hHinv : 1 / H ≤ (2 + 2 * ηp) / ((1 - 4 * κ) * Lg)) (hηp : 0 ≤ ηp)
    (hκpos : 0 < κ) (hκu : κ ≤ u / 64) (hu0 : 0 < u) (hu1 : u ≤ 1)
    (hLg : 0 < Lg) (hℓ : 0 < ℓ) (hL2 : 0 ≤ L2) (hbr0 : 0 ≤ br)
    (hbr : br ≤ (1 + 2 / ℓ) * c1)
    (hafun : a = P0 / ℓ * (1 + ηp) * (1 + 2 / ℓ)) (hat : a ≤ e + ε₁ / 8)
    (hNc : (1 + n2) * c1 ≤ 1 + u / 8) :
    D₁ / (V * H) * L2 * br ≤ (2 + u) * (e + ε₁ / 8) * (D * L2 * (ℓ / Lg)) := by
  have h14 : 0 < 1 - 4 * κ := by linarith
  have hk0 : 0 ≤ (2 + 2 * ηp) / ((1 - 4 * κ) * Lg) := by positivity
  have h1 : D₁ / (V * H) ≤ D * (1 + n2) * (P0 * ((2 + 2 * ηp) / ((1 - 4 * κ) * Lg))) := by
    have hs : D₁ / (V * H) = D₁ * (1 / V * (1 / H)) := by field_simp
    rw [hs]
    exact mul_le_mul hD₁ (mul_le_mul hVinv hHinv (by positivity) hP0) (by positivity)
      (by positivity)
  have h2 : D₁ / (V * H) * L2 * br ≤
      D * (1 + n2) * (P0 * ((2 + 2 * ηp) / ((1 - 4 * κ) * Lg))) * L2 * ((1 + 2 / ℓ) * c1) :=
    mul_le_mul (mul_le_mul_of_nonneg_right h1 hL2) hbr hbr0 (by positivity)
  have ha0 : 0 ≤ a := by rw [hafun]; positivity
  have hident : D * (1 + n2) * (P0 * ((2 + 2 * ηp) / ((1 - 4 * κ) * Lg))) * L2 *
      ((1 + 2 / ℓ) * c1) = (2 * ((1 + n2) * c1) / (1 - 4 * κ)) * a * (D * L2 * (ℓ / Lg)) := by
    rw [hafun]
    field_simp
  have hfac := factor_bound hu0 hu1 hκpos hκu hNc
  have h3 : (2 * ((1 + n2) * c1) / (1 - 4 * κ)) * a ≤ (2 + u) * (e + ε₁ / 8) :=
    mul_le_mul hfac hat ha0 (by linarith)
  have hW0 : 0 ≤ D * L2 * (ℓ / Lg) := by positivity
  calc _ ≤ _ := h2
    _ = _ := hident
    _ ≤ (2 + u) * (e + ε₁ / 8) * (D * L2 * (ℓ / Lg)) := mul_le_mul_of_nonneg_right h3 hW0

/-- **`prop:const-asymp`.**  For every `ε > 0` there are `t₀ ≥ 5`, `N₀ ≥ 3`, `κ ∈ (0, 1/20]` such
that for `N ≥ N₀`, `t₀ ≤ t ≤ N^κ`, every `δ > 0`, every `δ`-well spaced `B` and every `f ≢ 0` on
`B` with `s(f) ≤ t`:
`∑_{p≤N} |S_f(p)|² ≤ (2e^γ + ε)(N + δ⁻¹) ‖f‖₂² (log t)/(log N)`.
The parameters are `z₀ = t log t`, `δ₁ = min(δ, N^{−1+2κ})` and
`z = N^{(1−4κ)/(2+2·1.161/log t)}` (the paper's `ϖ = 4 log(z₀ + log N)/log N` is replaced by
`ϖ = 4κ`, and `η(z₀)` by its upper bound `1.161/log t`; the conclusion is the same). -/
theorem prop_const_asymp (H_Selberg : Hyp.SelbergMajorant) (H_Mertens : Hyp.MertensThird)
    (H_ConstantSieve_package : ∀ z0 z : ℝ, 8 ≤ z0 → 1 ≤ z →
      Interface.SieveMajorantPackage z0 z) :
    ∀ ε : ℝ, 0 < ε → ∃ t₀ N₀ κ : ℝ, 5 ≤ t₀ ∧ 3 ≤ N₀ ∧ 0 < κ ∧ κ ≤ 1 / 20 ∧
      ∀ N : ℝ, N₀ ≤ N → ∀ t : ℝ, t₀ ≤ t → t ≤ N ^ κ → ∀ δ : ℝ, 0 < δ → ∀ B : Finset ℝ,
      WellSpaced δ B → ∀ f : ℝ → ℂ, (∃ b ∈ B, f b ≠ 0) → sF B f ≤ t →
        ∑ p ∈ Nat.primesLE ⌊N⌋₊, ‖∑ b ∈ B, f b * eC (b * p)‖ ^ 2 ≤
          (2 * eγ + ε) * (N + δ⁻¹) * (∑ b ∈ B, ‖f b‖ ^ 2) * (Real.log t / Real.log N) := by
  intro ε hε
  have he1 : 1 ≤ eγ := Real.one_le_exp (by linarith [Real.one_half_lt_eulerMascheroniConstant])
  obtain ⟨ε₁, hε₁def⟩ : ∃ ε₁, ε₁ = min ε 1 := ⟨_, rfl⟩
  have hε₁pos : 0 < ε₁ := hε₁def ▸ lt_min hε one_pos
  have hε₁le : ε₁ ≤ ε := hε₁def ▸ min_le_left _ _
  have hε₁1 : ε₁ ≤ 1 := hε₁def ▸ min_le_right _ _
  obtain ⟨u, hu⟩ : ∃ u, u = ε₁ / (4 * (eγ + 1)) := ⟨_, rfl⟩
  have hupos : 0 < u := by rw [hu]; positivity
  have hue : u * (eγ + 1) = ε₁ / 4 := by rw [hu]; field_simp
  have hu1 : u ≤ 1 := by
    rw [hu, div_le_one (by positivity)]; linarith
  -- `t₀` from Mertens' theorem
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1
    ((tendsto_afun H_Mertens).eventually (Iic_mem_nhds (show eγ < eγ + ε₁ / 8 by linarith)))
  -- `κ`
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = min (1 / 20) (u / 64) := ⟨_, rfl⟩
  have hκpos : 0 < κ := hκ ▸ lt_min (by norm_num) (by positivity)
  have hκ20 : κ ≤ 1 / 20 := hκ ▸ min_le_left _ _
  have hκu : κ ≤ u / 64 := hκ ▸ min_le_right _ _
  -- `N₀`
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
    ((tendsto_cfun hκpos).eventually (Iic_mem_nhds (show (1 : ℝ) < 1 + u / 8 by linarith)))
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.1
    (tendsto_log_mul_rpow.eventually (Iic_mem_nhds (show (0 : ℝ) < ε₁ / 4 by linarith)))
  refine ⟨max 8 T₁, max 5 (max N₂ N₃), κ, le_max_of_le_left (by norm_num),
    le_max_of_le_left (by norm_num), hκpos, hκ20, ?_⟩
  intro N hN t ht htN δ hδ B hB f hf hsF
  have hN5 : 5 ≤ N := le_trans (le_max_left _ _) hN
  have hNc : (1 + N ^ (-(2 * κ))) * (1 + 8 * N ^ (-(7 / 40 : ℝ)) + 16 * N ^ (-κ)) ≤ 1 + u / 8 :=
    hN₂ N (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
  have hNl : Real.log N * N ^ (-(9 / 20 : ℝ)) ≤ ε₁ / 4 :=
    hN₃ N (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN)
  have ht8 : 8 ≤ t := le_trans (le_max_left _ _) ht
  have hat : afun t ≤ eγ + ε₁ / 8 := hT₁ t (le_trans (le_max_right _ _) ht)
  clear hN₂ hN₃ hT₁
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hLg : 0 < Real.log N := Real.log_pos (by linarith)
  -- `ℓ = log t`
  have ht0 : 0 < t := by linarith
  have hℓ1 : 1 ≤ Real.log t := by
    have : 1 < Real.log t := by
      rw [Real.lt_log_iff_exp_lt ht0]
      have := Real.exp_one_lt_d9; linarith
    linarith
  have hℓ0 : 0 < Real.log t := by linarith
  -- `z₀ = t log t`
  have hz0 : 8 ≤ t * Real.log t := le_trans ht8 (le_mul_of_one_le_right ht0.le hℓ1)
  have hlogz0 : Real.log (t * Real.log t) = Real.log t + Real.log (Real.log t) :=
    Real.log_mul ht0.ne' hℓ0.ne'
  have hlogz0ge : Real.log t ≤ Real.log (t * Real.log t) := by
    rw [hlogz0]; have := Real.log_nonneg hℓ1; linarith
  -- `η⁺ = 1.161/log t` and the level `z`
  obtain ⟨ηp, hηp⟩ : ∃ ηp : ℝ, ηp = 1.161 / Real.log t := ⟨_, rfl⟩
  have hηp0 : 0 ≤ ηp := by rw [hηp]; positivity
  have h14κ : 4 / 5 ≤ 1 - 4 * κ := by linarith
  obtain ⟨ex, hex⟩ : ∃ ex : ℝ, ex = (1 - 4 * κ) / (2 + 2 * ηp) := ⟨_, rfl⟩
  have hex0 : 0 < ex := by rw [hex]; apply div_pos <;> linarith
  have hexle : ex ≤ 1 / 2 := by
    rw [hex, div_le_iff₀ (by linarith)]; linarith
  obtain ⟨z, hzdef⟩ : ∃ z : ℝ, z = N ^ ex := ⟨_, rfl⟩
  have hz1 : 1 ≤ z := hzdef ▸ Real.one_le_rpow hN1 hex0.le
  have hzN : z ≤ N ^ (1 / 2 : ℝ) := hzdef ▸ Real.rpow_le_rpow_of_exponent_le hN1 hexle
  have hlogz : Real.log z = ex * Real.log N := hzdef ▸ Real.log_rpow hN0 _
  have hzpow : z ^ (2 + 2 * ηp) = N ^ (1 - 4 * κ) := by
    rw [hzdef, ← Real.rpow_mul hN0.le, hex]; congr 1; field_simp
  -- `δ₁ = min(δ, N^{-1+2κ})`
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = N ^ (-1 + 2 * κ) := ⟨_, rfl⟩
  have hxpos : 0 < x := hxdef ▸ Real.rpow_pos_of_pos hN0 _
  have hx12 : x < 1 / 2 := by
    have h1 : x ≤ N ^ (-(1 / 2 : ℝ)) :=
      hxdef ▸ Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have h2 : 2 < N ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.lt_sqrt (by norm_num)]; linarith
    have h3 : N ^ (-(1 / 2 : ℝ)) = (N ^ (1 / 2 : ℝ))⁻¹ := Real.rpow_neg hN0.le _
    have h4 : (N ^ (1 / 2 : ℝ))⁻¹ < 1 / 2 := by
      rw [inv_lt_comm₀ (by linarith) (by norm_num)]; linarith
    linarith
  obtain ⟨δ₁, hδ₁def⟩ : ∃ δ₁ : ℝ, δ₁ = min δ x := ⟨_, rfl⟩
  have hδ₁pos : 0 < δ₁ := hδ₁def ▸ lt_min hδ hxpos
  have hδ₁δ : δ₁ ≤ δ := hδ₁def ▸ min_le_left _ _
  have hδ₁x : δ₁ ≤ x := hδ₁def ▸ min_le_right _ _
  have hδ₁2 : δ₁ < 1 / 2 := lt_of_le_of_lt hδ₁x hx12
  -- `N + δ₁⁻¹ ≤ (N + δ⁻¹)(1 + N^{-2κ})`
  have hn2p : 0 ≤ N ^ (-(2 * κ)) := Real.rpow_nonneg hN0.le _
  have hxinv : x⁻¹ = N * N ^ (-(2 * κ)) := by
    rw [hxdef, ← Real.rpow_neg hN0.le, show -(-1 + 2 * κ) = 1 + -(2 * κ) by ring,
      Real.rpow_add hN0, Real.rpow_one]
  have hDinv : 0 ≤ δ⁻¹ := by positivity
  have hD₁ : N + δ₁⁻¹ ≤ (N + δ⁻¹) * (1 + N ^ (-(2 * κ))) := by
    have h1 : δ₁⁻¹ ≤ δ⁻¹ + N * N ^ (-(2 * κ)) := by
      rcases min_choice δ x with h | h
      · rw [hδ₁def, h]; have : 0 ≤ N * N ^ (-(2 * κ)) := by positivity
        linarith
      · rw [hδ₁def, h, hxinv]; linarith
    have h2 : N * N ^ (-(2 * κ)) ≤ (N + δ⁻¹) * N ^ (-(2 * κ)) :=
      mul_le_mul_of_nonneg_right (by linarith) hn2p
    have h3 : (N + δ⁻¹) * (1 + N ^ (-(2 * κ))) = N + δ⁻¹ + (N + δ⁻¹) * N ^ (-(2 * κ)) := by
      ring
    linarith
  -- `1/H(z) ≤ (2+2η⁺)/((1−4κ) log N)`
  have hlogzpos : 0 < Real.log z := by rw [hlogz]; positivity
  have hHinv : 1 / Shared.Hharm z ≤ (2 + 2 * ηp) / ((1 - 4 * κ) * Real.log N) := by
    have h1 : 1 / Shared.Hharm z ≤ 1 / Real.log z :=
      one_div_le_one_div_of_le hlogzpos (log_le_Hharm hz1)
    have h2 : 1 / Real.log z = (2 + 2 * ηp) / ((1 - 4 * κ) * Real.log N) := by
      rw [hlogz, hex]; field_simp
    linarith
  -- `a(t)` in terms of `∏_{p ≤ z₀} p/(p−1)`
  have hafun : afun t = (∏ p ∈ Nat.primesLE ⌊t * Real.log t⌋₊, ((p : ℝ) / ((p : ℝ) - 1))) /
      Real.log t * (1 + ηp) * (1 + 2 / Real.log t) := by
    have h0 : afun t = (∏ p ∈ Nat.primesLE ⌊t * Real.log t⌋₊, ((p : ℝ) / ((p : ℝ) - 1))) /
        Real.log (t * Real.log t) * (Real.log (t * Real.log t) / Real.log t) *
        (1 + 1.161 / Real.log t) * (1 + 2 / Real.log t) := rfl
    have hlz : 0 < Real.log (t * Real.log t) := by linarith
    rw [h0, hηp]; field_simp
  -- apply the explicit inequality
  obtain ⟨η, hη0, hη1, hηlog, hmain⟩ := prop_const_explicit H_Selberg H_ConstantSieve_package
    N (t * Real.log t) z δ δ₁ (by linarith) hz0 hz1 hδ B hB f hf hδ₁pos hδ₁δ hδ₁2
  have hηηp : η ≤ ηp := by
    rw [hηp, le_div_iff₀ hℓ0]
    calc η * Real.log t ≤ η * Real.log (t * Real.log t) :=
          mul_le_mul_of_nonneg_left hlogz0ge hη0
      _ ≤ 1.161 := hηlog
  obtain ⟨hE0, htE⟩ := E0_bound hN1 hκ20 htN ht0 hδ₁pos hδ₁x hxdef hz1 hzpow hηηp
    (by linarith) hδ₁2
  obtain ⟨hbr0, hbr⟩ := bracket_bound ht8 (sF_nonneg B f) hsF hE0 htE
    (by positivity) (by positivity)
  have hL2pos : 0 < ∑ b ∈ B, ‖f b‖ ^ 2 := l2_pos hf
  have hT1 := small_primes_bound hN1 hLg hz1 hzN
    (htN.trans (Real.rpow_le_rpow_of_exponent_le hN1 hκ20)) ht0 (sF_nonneg B f) hsF
    hL2pos.le (show N ≤ N + δ⁻¹ by linarith) hℓ1 hNl hε₁pos
  have hMT := main_term_bound (D₁ := N + δ₁⁻¹) (D := N + δ⁻¹) (V := Shared.Vmert (t * Real.log t))
    (H := Shared.Hharm z) (L2 := ∑ b ∈ B, ‖f b‖ ^ 2) hD₁ (by positivity) hn2p
    (Vmert_pos _) (Hharm_pos hz1) (inv_Vmert_le _) (prod_ratio_pos _).le hHinv hηp0 hκpos
    hκu hupos hu1 hLg hℓ0 hL2pos.le hbr0 hbr hafun hat hNc
  have hfinal := combine_const hε₁pos hε₁le hε₁1 hupos.le hue
  have hW0 : 0 ≤ (N + δ⁻¹) * (∑ b ∈ B, ‖f b‖ ^ 2) * (Real.log t / Real.log N) := by positivity
  calc _ ≤ _ := hmain
    _ ≤ ε₁ / 4 * ((N + δ⁻¹) * (∑ b ∈ B, ‖f b‖ ^ 2) * (Real.log t / Real.log N)) +
        (2 + u) * (eγ + ε₁ / 8) *
          ((N + δ⁻¹) * (∑ b ∈ B, ‖f b‖ ^ 2) * (Real.log t / Real.log N)) := add_le_add hT1 hMT
    _ = (ε₁ / 4 + (2 + u) * (eγ + ε₁ / 8)) *
          ((N + δ⁻¹) * (∑ b ∈ B, ‖f b‖ ^ 2) * (Real.log t / Real.log N)) := by ring
    _ ≤ (2 * eγ + ε) * ((N + δ⁻¹) * (∑ b ∈ B, ‖f b‖ ^ 2) * (Real.log t / Real.log N)) :=
        mul_le_mul_of_nonneg_right hfinal hW0
    _ = _ := by ring

/-! ### `thm:constant` -/

lemma sum_eq_zero_of_f {B : Finset ℝ} {f : ℝ → ℂ} (hf : ∀ b ∈ B, f b = 0) :
    (∀ x : ℝ, ∑ b ∈ B, f b * eC (b * x) = 0) ∧ ∑ b ∈ B, ‖f b‖ ^ 2 = 0 := by
  refine ⟨fun x => Finset.sum_eq_zero (fun b hb => by rw [hf b hb, zero_mul]),
    Finset.sum_eq_zero (fun b hb => by rw [hf b hb]; simp)⟩

/-- **`thm:constant`, the form with `R = |B|`.**  For every `ε > 0` there are `t₀, N₀, κ > 0` such
that for `N ≥ N₀`, every `δ > 0`, every `δ`-well spaced `B` with `t₀ ≤ |B| ≤ N^κ` and every `f`:
`∑_{p≤N} |∑_{b∈B} f(b) e(bp)|² ≤ (2e^γ + ε)(N + δ⁻¹) ‖f‖₂² (log |B|)/(log N)`. -/
theorem thm_constant_R (H_Selberg : Hyp.SelbergMajorant) (H_Mertens : Hyp.MertensThird)
    (H_ConstantSieve_package : ∀ z0 z : ℝ, 8 ≤ z0 → 1 ≤ z →
      Interface.SieveMajorantPackage z0 z) :
    ∀ ε : ℝ, 0 < ε → ∃ t₀ N₀ κ : ℝ, 0 < κ ∧ ∀ N : ℝ, N₀ ≤ N → ∀ δ : ℝ, 0 < δ →
      ∀ B : Finset ℝ, WellSpaced δ B → t₀ ≤ B.card → (B.card : ℝ) ≤ N ^ κ → ∀ f : ℝ → ℂ,
        ∑ p ∈ Nat.primesLE ⌊N⌋₊, ‖∑ b ∈ B, f b * eC (b * p)‖ ^ 2 ≤
          (2 * eγ + ε) * (N + δ⁻¹) * (∑ b ∈ B, ‖f b‖ ^ 2) *
            (Real.log B.card / Real.log N) := by
  intro ε hε
  obtain ⟨t₀, N₀, κ, _, _, hκ, _, h⟩ :=
    prop_const_asymp H_Selberg H_Mertens H_ConstantSieve_package ε hε
  refine ⟨t₀, N₀, κ, hκ, fun N hN δ hδ B hB hcard hcardN f => ?_⟩
  by_cases hf : ∃ b ∈ B, f b ≠ 0
  · exact h N hN B.card hcard hcardN δ hδ B hB f hf (sF_le_card B f)
  · push Not at hf
    obtain ⟨hS, hL⟩ := sum_eq_zero_of_f hf
    simp [hS, hL]

/-- **`thm:constant`, the form with `s = ‖f‖₁²/‖f‖₂²`** (no condition on `|B|`). -/
theorem thm_constant_s (H_Selberg : Hyp.SelbergMajorant) (H_Mertens : Hyp.MertensThird)
    (H_ConstantSieve_package : ∀ z0 z : ℝ, 8 ≤ z0 → 1 ≤ z →
      Interface.SieveMajorantPackage z0 z) :
    ∀ ε : ℝ, 0 < ε → ∃ t₀ N₀ κ : ℝ, 0 < κ ∧ ∀ N : ℝ, N₀ ≤ N → ∀ δ : ℝ, 0 < δ →
      ∀ B : Finset ℝ, WellSpaced δ B → ∀ f : ℝ → ℂ, t₀ ≤ sF B f → sF B f ≤ N ^ κ →
        ∑ p ∈ Nat.primesLE ⌊N⌋₊, ‖∑ b ∈ B, f b * eC (b * p)‖ ^ 2 ≤
          (2 * eγ + ε) * (N + δ⁻¹) * (∑ b ∈ B, ‖f b‖ ^ 2) *
            (Real.log (sF B f) / Real.log N) := by
  intro ε hε
  obtain ⟨t₀, N₀, κ, ht₀, _, hκ, _, h⟩ :=
    prop_const_asymp H_Selberg H_Mertens H_ConstantSieve_package ε hε
  refine ⟨t₀, N₀, κ, hκ, fun N hN δ hδ B hB f hs hsN => ?_⟩
  have hf : ∃ b ∈ B, f b ≠ 0 := by
    by_contra hf
    push Not at hf
    obtain ⟨_, hL⟩ := sum_eq_zero_of_f hf
    have : sF B f = 0 := by unfold sF; rw [hL, div_zero]
    linarith
  exact h N hN (sF B f) hs hsN δ hδ B hB f hf le_rfl

/-- **`thm:constant`, dual form** (`eq:intro-dual`), by the duality argument of [Ra26, §7]:
for `N ≥ N₀`, `δ`-well spaced `X` with `t₀ ≤ |X| ≤ N^κ` and all `(u_p)`:
`∑_{x∈X} |∑_{p≤N} u_p e(xp)|² ≤ (2e^γ + ε)(N + δ⁻¹) (log |X|)/(log N) ∑_{p≤N} |u_p|²`. -/
theorem thm_constant_dual (H_Selberg : Hyp.SelbergMajorant) (H_Mertens : Hyp.MertensThird)
    (H_ConstantSieve_package : ∀ z0 z : ℝ, 8 ≤ z0 → 1 ≤ z →
      Interface.SieveMajorantPackage z0 z) :
    ∀ ε : ℝ, 0 < ε → ∃ t₀ N₀ κ : ℝ, 0 < κ ∧ ∀ N : ℝ, N₀ ≤ N → ∀ δ : ℝ, 0 < δ →
      ∀ X : Finset ℝ, WellSpaced δ X → t₀ ≤ X.card → (X.card : ℝ) ≤ N ^ κ → ∀ u : ℕ → ℂ,
        ∑ x ∈ X, ‖∑ p ∈ Nat.primesLE ⌊N⌋₊, u p * eC (x * p)‖ ^ 2 ≤
          (2 * eγ + ε) * (N + δ⁻¹) * (Real.log X.card / Real.log N) *
            ∑ p ∈ Nat.primesLE ⌊N⌋₊, ‖u p‖ ^ 2 := by
  intro ε hε
  obtain ⟨t₀, N₀, κ, ht₀, hN₀, hκ, _, h⟩ :=
    prop_const_asymp H_Selberg H_Mertens H_ConstantSieve_package ε hε
  refine ⟨t₀, N₀, κ, hκ, fun N hN δ hδ X hX hcard hcardN u => ?_⟩
  have he : 0 < Real.exp Real.eulerMascheroniConstant := Real.exp_pos _
  have hlogX : 0 ≤ Real.log X.card := Real.log_nonneg (by linarith)
  have hlogN : 0 < Real.log N := Real.log_pos (by linarith)
  have hN0 : 0 < N := by linarith
  apply duality_aux X _ u _ (by positivity)
  intro hpos
  set S : ℝ → ℂ := fun x => ∑ m ∈ Nat.primesLE ⌊N⌋₊, u m * eC (x * m) with hS
  have hf : ∃ x ∈ X, conj (S x) ≠ 0 := by
    by_contra hf
    push Not at hf
    have : ∑ x ∈ X, ‖S x‖ ^ 2 = 0 :=
      Finset.sum_eq_zero (fun x hx => by
        have := hf x hx
        rw [map_eq_zero] at this
        rw [this]; simp)
    rw [this] at hpos; exact lt_irrefl _ hpos
  have h1 := h N hN X.card hcard hcardN δ hδ X hX (fun x => conj (S x)) hf (sF_le_card _ _)
  simp only [Complex.norm_conj] at h1
  calc _ ≤ _ := h1
    _ = _ := by ring

/-! ### `cor:cuspconst` -/

/-- `x ↦ x / log x` is non-decreasing on `[e, ∞)`, in the form `x log y ≤ y log x`. -/
lemma mul_log_le_mul_log {x y : ℝ} (hx : Real.exp 1 ≤ x) (hxy : x ≤ y) :
    x * Real.log y ≤ y * Real.log x := by
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
  have hy0 : 0 < y := lt_of_lt_of_le hx0 hxy
  have hlx : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hx
  have h1 : Real.log y = Real.log x + Real.log (y / x) := by
    rw [Real.log_div hy0.ne' hx0.ne']; ring
  have h2 : Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
  have h3 : x * Real.log (y / x) ≤ y - x := by
    have := mul_le_mul_of_nonneg_left h2 hx0.le
    rw [mul_sub, mul_div_cancel₀ _ hx0.ne', mul_one] at this; exact this
  have h4 : y - x ≤ (y - x) * Real.log x := le_mul_of_one_le_right (by linarith) hlx
  rw [h1]
  nlinarith

/-- Solving `R ≤ a log R`: if `b ≥ e` and `a log b < b` then `R ≤ b`. -/
lemma le_of_le_mul_log {R a b : ℝ} (hb : Real.exp 1 ≤ b)
    (hRa : R ≤ a * Real.log R) (hba : a * Real.log b < b) : R ≤ b := by
  by_contra h
  push Not at h
  have hb0 : 0 < b := lt_of_lt_of_le (Real.exp_pos 1) hb
  have hR1 : 1 < R := by
    have : 1 < Real.exp 1 := by
      have := Real.add_one_le_exp 1; linarith
    linarith
  have hlogR : 0 < Real.log R := Real.log_pos hR1
  have hlogb : 0 ≤ Real.log b := Real.log_nonneg (by
    have : 1 < Real.exp 1 := by
      have := Real.add_one_le_exp 1; linarith
    linarith)
  have h1 := mul_log_le_mul_log hb h.le
  have h2 : R * Real.log b ≤ a * Real.log R * Real.log b :=
    mul_le_mul_of_nonneg_right hRa hlogb
  have h3 : b * Real.log R ≤ a * Real.log b * Real.log R := by nlinarith
  have h4 : b ≤ a * Real.log b := le_of_mul_le_mul_right (by linarith) hlogR
  linarith

/-- The indicator coefficients of `P` turn `∑_{1≤n≤N} u_n e(xn)` into `T P x`. -/
lemma indicator_sums (N : ℕ) (P : Finset ℕ) (hP : P ⊆ Finset.Icc 1 N) (x : ℝ) :
    ∑ n ∈ Finset.Icc 1 N, (if n ∈ P then (1 : ℂ) else 0) * eC (x * n) = T P x ∧
    ∑ n ∈ Finset.Icc 1 N, ‖(if n ∈ P then (1 : ℂ) else 0)‖ ^ 2 = P.card := by
  have hfil : (Finset.Icc 1 N).filter (fun n => n ∈ P) = P := by
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hP]
  constructor
  · simp only [ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter, hfil]; rfl
  · have : ∀ n, ‖(if n ∈ P then (1 : ℂ) else 0)‖ ^ 2 = if n ∈ P then (1 : ℝ) else 0 := by
      intro n; split_ifs <;> simp
    simp only [this]
    rw [← Finset.sum_filter, hfil]; simp

lemma ramareSetting_subset {N : ℕ} {P : Finset ℕ} (hP : Kdep.RamareSetting N P) :
    P ⊆ Finset.Icc 1 N := by
  intro p hp
  obtain ⟨hpr, _, hpN⟩ := hP.2 p hp
  exact Finset.mem_Icc.2 ⟨hpr.one_lt.le, hpN⟩

/-- The a priori bound of `cor:cuspconst` (large sieve): `R |𝒫*|²/A² ≤ (N + δ⁻¹)|𝒫*|`. -/
lemma apriori_bound (H_Selberg : Hyp.SelbergMajorant) {N : ℕ} (hN : 1 ≤ N) {P : Finset ℕ}
    (hP : Kdep.RamareSetting N P) {A δ : ℝ} (hA : 0 < A) (hδ : 0 < δ) {X : Finset ℝ}
    (hX : WellSpaced δ X) (hc : ∀ x ∈ X, IsCusp P A x) :
    (X.card : ℝ) * ((P.card : ℝ) / A) ^ 2 ≤ (N + δ⁻¹) * P.card := by
  have hsub := ramareSetting_subset hP
  have hLS := large_sieve H_Selberg N δ (by exact_mod_cast hN) hδ X hX
    (fun n => if n ∈ P then (1 : ℂ) else 0)
  rw [Nat.floor_natCast] at hLS
  simp only [fun x => (indicator_sums N P hsub x).1, (indicator_sums N P hsub 0).2] at hLS
  refine le_trans ?_ hLS
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum (fun x hx => ?_)
  have h1 : (P.card : ℝ) / A ≤ ‖T P x‖ := hc x hx
  exact pow_le_pow_left₀ (by positivity) h1 2

/-- The main inequality of the proof of `cor:cuspconst` (large `R`): with the unimodular
`ε_x = \overline{T(x)}/|T(x)|` and `g(n) = ∑_x ε_x e(xn)`,
`(R |𝒫*|/A)² ≤ |𝒫*| ∑_{p≤N} |g(p)|²`. -/
lemma cusp_cauchy {N : ℕ} {P : Finset ℕ} (hP : Kdep.RamareSetting N P) {A : ℝ} (hA : 0 < A)
    {X : Finset ℝ} (hc : ∀ x ∈ X, IsCusp P A x) :
    let g : ℝ → ℂ := fun x => conj (T P x) / (‖T P x‖ : ℂ)
    (∀ x ∈ X, ‖g x‖ = 1) ∧
    ((X.card : ℝ) * ((P.card : ℝ) / A)) ^ 2 ≤
      P.card * ∑ p ∈ Nat.primesLE N, ‖∑ x ∈ X, g x * eC (x * p)‖ ^ 2 := by
  intro g
  have hPc : (0 : ℝ) < P.card := by
    have := hP.1; exact_mod_cast (show 0 < P.card by omega)
  have hTpos : ∀ x ∈ X, 0 < ‖T P x‖ := fun x hx =>
    lt_of_lt_of_le (div_pos hPc hA) (hc x hx)
  have hg1 : ∀ x ∈ X, ‖g x‖ = 1 := by
    intro x hx
    simp only [g, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hTpos x hx)]
    exact div_self (hTpos x hx).ne'
  refine ⟨hg1, ?_⟩
  have hgT : ∀ x ∈ X, g x * T P x = (‖T P x‖ : ℂ) := by
    intro x hx
    simp only [g]
    have hne : (‖T P x‖ : ℂ) ≠ 0 := by exact_mod_cast (hTpos x hx).ne'
    rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    field_simp
    push_cast; ring
  -- `∑_x |T(x)| = ∑_{p∈P} g(p)`
  have hsumC : ((∑ x ∈ X, ‖T P x‖ : ℝ) : ℂ) = ∑ p ∈ P, ∑ x ∈ X, g x * eC (x * p) := by
    push_cast
    rw [← Finset.sum_congr rfl hgT, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [T, Finset.mul_sum]
  have h1 : (X.card : ℝ) * ((P.card : ℝ) / A) ≤ ∑ x ∈ X, ‖T P x‖ := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum (fun x hx => hc x hx)
  have h2 : ∑ x ∈ X, ‖T P x‖ ≤ ∑ p ∈ P, ‖∑ x ∈ X, g x * eC (x * p)‖ := by
    have : ‖((∑ x ∈ X, ‖T P x‖ : ℝ) : ℂ)‖ = ∑ x ∈ X, ‖T P x‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [← this, hsumC]
    exact norm_sum_le _ _
  have h3 := Finset.sum_mul_sq_le_sq_mul_sq P (fun _ => (1 : ℝ))
    (fun p => ‖∑ x ∈ X, g x * eC (x * p)‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h3
  have h4 : ∑ p ∈ P, ‖∑ x ∈ X, g x * eC (x * p)‖ ^ 2 ≤
      ∑ p ∈ Nat.primesLE N, ‖∑ x ∈ X, g x * eC (x * p)‖ ^ 2 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨hpr, _, hpN⟩ := hP.2 p hp
      exact Nat.mem_primesLE.2 ⟨hpN, hpr⟩
    · intro _ _ _; positivity
  have h0 : 0 ≤ (X.card : ℝ) * ((P.card : ℝ) / A) := by positivity
  calc ((X.card : ℝ) * ((P.card : ℝ) / A)) ^ 2
      ≤ (∑ p ∈ P, ‖∑ x ∈ X, g x * eC (x * p)‖) ^ 2 := pow_le_pow_left₀ h0 (h1.trans h2) 2
    _ ≤ P.card * ∑ p ∈ P, ‖∑ x ∈ X, g x * eC (x * p)‖ ^ 2 := h3
    _ ≤ P.card * ∑ p ∈ Nat.primesLE N, ‖∑ x ∈ X, g x * eC (x * p)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left h4 hPc.le

lemma Aprime_eq {N : ℕ} (hN : 2 ≤ N) {P : Finset ℕ} (hP : 2 ≤ P.card) {A δ : ℝ} (hδ : 0 < δ) :
    A ^ 2 * ((N : ℝ) + δ⁻¹) / (P.card * Real.log N) =
      A ^ 2 * Kdep.Kpar P N * (1 + 1 / (N * δ)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hPc : (0 : ℝ) < P.card := by exact_mod_cast (show 0 < P.card by omega)
  have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  unfold Kdep.Kpar
  field_simp

/-- Generic algebra for the a priori bound: `R (p/A)² ≤ D p` gives `R ≤ A'² log N`. -/
lemma apriori_alg {R p A D L Ap : ℝ} (hp : 0 < p) (hA : 0 < A) (hL : 0 < L)
    (hApid : A ^ 2 * D / (p * L) = Ap) (hap : R * (p / A) ^ 2 ≤ D * p) : R ≤ Ap * L := by
  rw [← hApid]
  have hq : 0 < (p / A) ^ 2 := by positivity
  rw [show A ^ 2 * D / (p * L) * L = D * p / (p / A) ^ 2 by field_simp]
  rw [le_div_iff₀ hq]; exact hap

/-- Generic algebra for the large-`R` step: `(R p/A)² ≤ p c D R (log R)/L` gives
`R ≤ c A'² log R`. -/
lemma largeR_alg {R p A D L Ap c lR : ℝ} (hR : 0 < R) (hp : 0 < p) (hA : 0 < A) (hL : 0 < L)
    (hApid : A ^ 2 * D / (p * L) = Ap)
    (key : (R * (p / A)) ^ 2 ≤ p * (c * D * R * (lR / L))) : R ≤ c * Ap * lR := by
  have hX0 : 0 < R * p ^ 2 / A ^ 2 := by positivity
  have e1 : (R * (p / A)) ^ 2 = (R * p ^ 2 / A ^ 2) * R := by field_simp
  have e2 : p * (c * D * R * (lR / L)) = (R * p ^ 2 / A ^ 2) * (c * Ap * lR) := by
    rw [← hApid]; field_simp
  rw [e1, e2] at key
  exact le_of_mul_le_mul_left key hX0

/-- Solving `R ≤ c A'² log R` for `A'²` large: `R ≤ (c + ε₂) A'² log A'²`. -/
lemma cor_solve {R c ε₂ Ap Y₀ : ℝ} (hc : 2 ≤ c) (hε₂ : 0 < ε₂) (hApe : Real.exp 1 ≤ Ap)
    (hyY : Y₀ ≤ Real.log Ap)
    (hY₀ : ∀ y ≥ Y₀, (c * Real.log (c + ε₂) + c * Real.log y) / y < ε₂ ∧ 1 ≤ y)
    (hRa : R ≤ c * Ap * Real.log R) : R ≤ (c + ε₂) * Ap * Real.log Ap := by
  have hAp0 : 0 < Ap := lt_of_lt_of_le (Real.exp_pos 1) hApe
  obtain ⟨hY, hy1⟩ := hY₀ (Real.log Ap) hyY
  have hy0 : 0 < Real.log Ap := by linarith
  have hb : Real.exp 1 ≤ (c + ε₂) * Ap * Real.log Ap := by
    have h1 : 1 ≤ (c + ε₂) * Real.log Ap := by nlinarith
    nlinarith
  have hba : c * Ap * Real.log ((c + ε₂) * Ap * Real.log Ap) < (c + ε₂) * Ap * Real.log Ap := by
    have hlog : Real.log ((c + ε₂) * Ap * Real.log Ap) =
        Real.log (c + ε₂) + Real.log Ap + Real.log (Real.log Ap) := by
      rw [Real.log_mul (by positivity) hy0.ne', Real.log_mul (by positivity) hAp0.ne']
    have hY' : c * Real.log (c + ε₂) + c * Real.log (Real.log Ap) < ε₂ * Real.log Ap := by
      have := (div_lt_iff₀ hy0).1 hY; linarith
    rw [hlog]
    have : Ap * (c * Real.log (c + ε₂) + c * Real.log (Real.log Ap)) <
        Ap * (ε₂ * Real.log Ap) := mul_lt_mul_of_pos_left hY' hAp0
    nlinarith
  exact le_of_le_mul_log hb hRa hba

lemma cor_threshold {c ε₂ : ℝ} (hε₂ : 0 < ε₂) :
    ∃ Y₀ : ℝ, ∀ y ≥ Y₀, (c * Real.log (c + ε₂) + c * Real.log y) / y < ε₂ ∧ 1 ≤ y := by
  have hlim : Tendsto (fun y : ℝ => (c * Real.log (c + ε₂) + c * Real.log y) / y)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun y : ℝ => c * Real.log (c + ε₂) * y⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul (c * Real.log (c + ε₂))
    have h2 : Tendsto (fun y : ℝ => c * (Real.log y / y)) atTop (𝓝 0) := by
      simpa using (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).const_mul c
    have := h1.add h2
    rw [add_zero] at this
    refine this.congr' (Eventually.of_forall fun y => ?_)
    simp only
    ring
  exact eventually_atTop.1
    ((hlim.eventually (Iio_mem_nhds hε₂)).and (eventually_ge_atTop (1 : ℝ)))

/-- **`cor:cuspconst`** (the precise statement of §4.7).  For every `ε ∈ (0, 1]` there are
`A₀, N₁, κ' > 0` such that for `N ≥ N₁`, every `𝒫* ⊂ [√N, N]` with `|𝒫*| ≥ 2`, `A ≥ 1`, `δ > 0`
with `A₀² ≤ A'² ≤ N^{2κ'}` (`A'² = A²K(1 + (Nδ)⁻¹)`), every `δ`-well spaced set `X` of `A`-cusps
satisfies `|X| ≤ (2e^γ + ε) A'² log(A'²)`. -/
theorem cor_cuspconst (H_Selberg : Hyp.SelbergMajorant) (H_Mertens : Hyp.MertensThird)
    (H_ConstantSieve_package : ∀ z0 z : ℝ, 8 ≤ z0 → 1 ≤ z →
      Interface.SieveMajorantPackage z0 z) :
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ A₀ N₁ κ' : ℝ, 0 < κ' ∧ ∀ N : ℕ, N₁ ≤ N →
      ∀ P : Finset ℕ, Kdep.RamareSetting N P → ∀ A δ : ℝ, 1 ≤ A → 0 < δ →
      A₀ ^ 2 ≤ A ^ 2 * Kdep.Kpar P N * (1 + 1 / (N * δ)) →
      A ^ 2 * Kdep.Kpar P N * (1 + 1 / (N * δ)) ≤ (N : ℝ) ^ (2 * κ') →
      ∀ X : Finset ℝ, WellSpaced δ X → (∀ x ∈ X, IsCusp P A x) →
        (X.card : ℝ) ≤ (2 * eγ + ε) * (A ^ 2 * Kdep.Kpar P N * (1 + 1 / (N * δ))) *
          Real.log (A ^ 2 * Kdep.Kpar P N * (1 + 1 / (N * δ))) := by
  intro ε hε _hε1
  have he1 : 1 ≤ eγ := Real.one_le_exp (by linarith [Real.one_half_lt_eulerMascheroniConstant])
  obtain ⟨ε₂, hε₂⟩ : ∃ ε₂ : ℝ, ε₂ = ε / 2 := ⟨_, rfl⟩
  have hε₂pos : 0 < ε₂ := by rw [hε₂]; positivity
  obtain ⟨t₀, N₀, κ, ht₀, hN₀, hκ, hκ20, hprop⟩ :=
    prop_const_asymp H_Selberg H_Mertens H_ConstantSieve_package ε₂ hε₂pos
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = 2 * eγ + ε₂ := ⟨_, rfl⟩
  have hc2 : 2 ≤ c := by rw [hcdef]; linarith
  have hcε : c + ε₂ = 2 * eγ + ε := by rw [hcdef, hε₂]; ring
  -- threshold `Y₀` for `y = log A'²`
  obtain ⟨Y₀, hY₀⟩ := cor_threshold (c := c) hε₂pos
  -- threshold `N₄` for `log N ≤ N^{κ/2}`
  have hlim2 : Tendsto (fun x : ℝ => Real.log x / x ^ (κ / 2)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by positivity)).tendsto_div_nhds_zero
  obtain ⟨N₄, hN₄⟩ := eventually_atTop.1
    ((hlim2.eventually (Iic_mem_nhds one_pos)).and (eventually_gt_atTop (0 : ℝ)))
  obtain ⟨W₀, hW₀⟩ : ∃ W₀ : ℝ, W₀ = max (max t₀ (Real.exp 1)) (Real.exp Y₀) := ⟨_, rfl⟩
  have hW₀0 : 0 ≤ W₀ := by
    rw [hW₀]; exact le_max_of_le_right (Real.exp_pos _).le
  refine ⟨Real.sqrt W₀, max (max N₀ 3) N₄, κ / 4, by positivity, ?_⟩
  intro N hN P hP A δ hA hδ hA₀ hAN X hX hcusp
  rw [Real.sq_sqrt hW₀0] at hA₀
  have hN3 : (3 : ℝ) ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNN₀ : N₀ ≤ (N : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNN₄ : N₄ ≤ (N : ℝ) := le_trans (le_max_right _ _) hN
  have hN2 : 2 ≤ N := by exact_mod_cast (show (2 : ℝ) ≤ N by linarith)
  have hN0 : (0 : ℝ) < N := by linarith
  have hlogN : 0 < Real.log N := Real.log_pos (by linarith)
  have hPc2 : 2 ≤ P.card := hP.1
  have hPc : (0 : ℝ) < P.card := by exact_mod_cast (show 0 < P.card by omega)
  have hA0 : 0 < A := by linarith
  have hApid := Aprime_eq hN2 hPc2 (A := A) hδ
  generalize hAp : A ^ 2 * Kdep.Kpar P N * (1 + 1 / (N * δ)) = Ap at hA₀ hAN hApid ⊢
  have hApt : t₀ ≤ Ap := le_trans (by rw [hW₀]; exact le_max_of_le_left (le_max_left _ _)) hA₀
  have hApe : Real.exp 1 ≤ Ap :=
    le_trans (by rw [hW₀]; exact le_max_of_le_left (le_max_right _ _)) hA₀
  have hApY : Real.exp Y₀ ≤ Ap := le_trans (by rw [hW₀]; exact le_max_right _ _) hA₀
  have hAp0 : 0 < Ap := lt_of_lt_of_le (Real.exp_pos 1) hApe
  have hy1 : 1 ≤ Real.log Ap := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hApe
  have hyY : Y₀ ≤ Real.log Ap := by
    rw [← Real.log_exp Y₀]; exact Real.log_le_log (Real.exp_pos _) hApY
  have htarget : Ap ≤ (2 * eγ + ε) * Ap * Real.log Ap := by
    have h1 : 1 ≤ (2 * eγ + ε) * Real.log Ap := by nlinarith
    calc Ap = Ap * 1 := by ring
      _ ≤ Ap * ((2 * eγ + ε) * Real.log Ap) := mul_le_mul_of_nonneg_left h1 hAp0.le
      _ = _ := by ring
  -- trivial case
  rcases Nat.eq_zero_or_pos X.card with h0 | hXpos
  · rw [h0, Nat.cast_zero]; linarith
  -- the a priori bound: `R ≤ A'² log N ≤ N^κ`
  have hRle : (X.card : ℝ) ≤ Ap * Real.log N :=
    apriori_alg hPc hA0 hlogN hApid (apriori_bound H_Selberg (by omega) hP hA0 hδ hX hcusp)
  have hRκ : (X.card : ℝ) ≤ (N : ℝ) ^ κ := by
    have h1 : Real.log N ≤ (N : ℝ) ^ (κ / 2) := by
      have := (hN₄ N hNN₄).1
      rw [div_le_one (Real.rpow_pos_of_pos hN0 _)] at this; exact this
    have h2 : Ap ≤ (N : ℝ) ^ (κ / 2) := by
      rw [show κ / 2 = 2 * (κ / 4) by ring]; exact hAN
    calc (X.card : ℝ) ≤ Ap * Real.log N := hRle
      _ ≤ (N : ℝ) ^ (κ / 2) * (N : ℝ) ^ (κ / 2) :=
          mul_le_mul h2 h1 hlogN.le (Real.rpow_nonneg hN0.le _)
      _ = (N : ℝ) ^ κ := by rw [← Real.rpow_add hN0]; ring_nf
  by_cases hRt : (X.card : ℝ) < t₀
  · linarith
  push Not at hRt
  -- large `R`: the unimodular weights and `prop:const-asymp`
  obtain ⟨hg1, hcs⟩ := cusp_cauchy hP hA0 hcusp
  set g : ℝ → ℂ := fun x => conj (T P x) / (‖T P x‖ : ℂ) with hg
  have hg2 : ∑ x ∈ X, ‖g x‖ ^ 2 = X.card := by
    rw [Finset.sum_congr rfl (fun x hx => by rw [hg1 x hx]), Finset.sum_const]; simp
  have hgnz : ∃ x ∈ X, g x ≠ 0 := by
    obtain ⟨x, hx⟩ := Finset.card_pos.1 hXpos
    refine ⟨x, hx, fun h => ?_⟩
    have := hg1 x hx; rw [h, norm_zero] at this; exact zero_ne_one this
  have hp := hprop N hNN₀ X.card hRt hRκ δ hδ X hX g hgnz (sF_le_card X g)
  rw [Nat.floor_natCast, hg2] at hp
  have key : ((X.card : ℝ) * ((P.card : ℝ) / A)) ^ 2 ≤
      P.card * ((2 * eγ + ε₂) * ((N : ℝ) + δ⁻¹) * X.card *
        (Real.log X.card / Real.log N)) :=
    hcs.trans (mul_le_mul_of_nonneg_left hp hPc.le)
  rw [← hcdef] at key
  have hRa := largeR_alg (by exact_mod_cast hXpos) hPc hA0 hlogN hApid key
  have := cor_solve hc2 hε₂pos hApe hyY hY₀ hRa
  rw [hcε] at this
  exact this

/-- **`cor:cuspconst`, the case `δ = 1/N`**: `A'² = 2A²K`, and
`|X| ≤ (8e^γ + ε) A² K log(A√(2K))` for `A₀² ≤ 2A²K ≤ N^{2κ'}`. -/
theorem cor_cuspconst_one_over_N (H_Selberg : Hyp.SelbergMajorant)
    (H_Mertens : Hyp.MertensThird)
    (H_ConstantSieve_package : ∀ z0 z : ℝ, 8 ≤ z0 → 1 ≤ z →
      Interface.SieveMajorantPackage z0 z) :
    ∀ ε : ℝ, 0 < ε → ∃ A₀ N₁ κ' : ℝ, 0 < κ' ∧ ∀ N : ℕ, N₁ ≤ N →
      ∀ P : Finset ℕ, Kdep.RamareSetting N P → ∀ A : ℝ, 1 ≤ A →
      A₀ ^ 2 ≤ 2 * A ^ 2 * Kdep.Kpar P N → 2 * A ^ 2 * Kdep.Kpar P N ≤ (N : ℝ) ^ (2 * κ') →
      ∀ X : Finset ℝ, WellSpaced (1 / N) X → (∀ x ∈ X, IsCusp P A x) →
        (X.card : ℝ) ≤ (8 * eγ + ε) * A ^ 2 * Kdep.Kpar P N *
          Real.log (A * Real.sqrt (2 * Kdep.Kpar P N)) := by
  intro ε hε
  obtain ⟨ε', hε'⟩ : ∃ ε' : ℝ, ε' = min ε 1 / 4 := ⟨_, rfl⟩
  have hε'pos : 0 < ε' := by rw [hε']; exact div_pos (lt_min hε one_pos) (by norm_num)
  have hε'1 : ε' ≤ 1 := by rw [hε']; have := min_le_right ε 1; linarith
  have hε'ε : 4 * ε' ≤ ε := by rw [hε']; have := min_le_left ε 1; linarith
  obtain ⟨A₀, N₁, κ', hκ', h⟩ :=
    cor_cuspconst H_Selberg H_Mertens H_ConstantSieve_package ε' hε'pos hε'1
  refine ⟨max |A₀| 1, max N₁ 2, κ', hκ', fun N hN P hP A hA hA₀ hAN X hX hcusp => ?_⟩
  have hN2 : (2 : ℝ) ≤ N := le_trans (le_max_right _ _) hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hNδ : (1 : ℝ) + 1 / (N * (1 / N)) = 2 := by field_simp; norm_num
  have hK0 : 0 < Kdep.Kpar P N := by
    unfold Kdep.Kpar
    have hPc : (0 : ℝ) < P.card := by exact_mod_cast (show 0 < P.card by have := hP.1; omega)
    have hlog : 0 < Real.log N := Real.log_pos (by linarith)
    positivity
  have hA0 : 0 < A := by linarith
  have hA'eq : A ^ 2 * Kdep.Kpar P N * (1 + 1 / (N * (1 / N))) = 2 * A ^ 2 * Kdep.Kpar P N := by
    rw [hNδ]; ring
  have hsq : A₀ ^ 2 ≤ (max |A₀| 1) ^ 2 := by
    rw [← sq_abs A₀]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
  have hA₀' : A₀ ^ 2 ≤ A ^ 2 * Kdep.Kpar P N * (1 + 1 / (N * (1 / N))) := by
    rw [hA'eq]; linarith
  have h1 := h N (le_trans (le_max_left _ _) hN) P hP A (1 / N) hA (by positivity) hA₀'
    (by rw [hA'eq]; exact hAN) X hX hcusp
  rw [hA'eq] at h1
  have hlog : Real.log (2 * A ^ 2 * Kdep.Kpar P N) =
      2 * Real.log (A * Real.sqrt (2 * Kdep.Kpar P N)) := by
    have : 2 * A ^ 2 * Kdep.Kpar P N = (A * Real.sqrt (2 * Kdep.Kpar P N)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    rw [this, Real.log_pow]; norm_num
  rw [hlog] at h1
  have hlog0 : 0 ≤ Real.log (A * Real.sqrt (2 * Kdep.Kpar P N)) := by
    have h2 : 1 ≤ (max |A₀| 1) ^ 2 := by
      have := le_max_right |A₀| 1; nlinarith
    have h3 : 1 ≤ 2 * A ^ 2 * Kdep.Kpar P N := le_trans h2 hA₀
    have h4 : 0 ≤ Real.log (2 * A ^ 2 * Kdep.Kpar P N) := Real.log_nonneg h3
    rw [hlog] at h4; linarith
  have hAK : 0 ≤ A ^ 2 * Kdep.Kpar P N := by positivity
  calc (X.card : ℝ) ≤ (2 * eγ + ε') * (2 * A ^ 2 * Kdep.Kpar P N) *
        (2 * Real.log (A * Real.sqrt (2 * Kdep.Kpar P N))) := h1
    _ = (8 * eγ + 4 * ε') * (A ^ 2 * Kdep.Kpar P N) *
        Real.log (A * Real.sqrt (2 * Kdep.Kpar P N)) := by ring
    _ ≤ (8 * eγ + ε) * (A ^ 2 * Kdep.Kpar P N) *
        Real.log (A * Real.sqrt (2 * Kdep.Kpar P N)) := by
        apply mul_le_mul_of_nonneg_right _ hlog0
        exact mul_le_mul_of_nonneg_right (by linarith) hAK
    _ = (8 * eγ + ε) * A ^ 2 * Kdep.Kpar P N *
        Real.log (A * Real.sqrt (2 * Kdep.Kpar P N)) := by ring

/-! ### `rem:const-range` -/

/-- **`rem:const-range`, second item.**  When `log R ≥ (2e^γ)⁻¹ log N` (`R = |B|`), the large
sieve alone gives `∑_{p≤N} |S_f(p)|² ≤ (N + δ⁻¹)‖f‖₂² ≤ 2e^γ (N + δ⁻¹) ‖f‖₂² (log R)/(log N)`. -/
theorem rem_const_range (H_Selberg : Hyp.SelbergMajorant) (N δ : ℝ) (hN : 1 < N) (hδ : 0 < δ)
    (B : Finset ℝ) (hB : WellSpaced δ B) (f : ℝ → ℂ)
    (hR : Real.log N ≤ 2 * eγ * Real.log B.card) :
    ∑ p ∈ Nat.primesLE ⌊N⌋₊, ‖∑ b ∈ B, f b * eC (b * p)‖ ^ 2 ≤
        (N + δ⁻¹) * ∑ b ∈ B, ‖f b‖ ^ 2 ∧
      (N + δ⁻¹) * ∑ b ∈ B, ‖f b‖ ^ 2 ≤
        2 * eγ * (N + δ⁻¹) * (∑ b ∈ B, ‖f b‖ ^ 2) * (Real.log B.card / Real.log N) := by
  have hN0 : 0 < N := by linarith
  have hlogN : 0 < Real.log N := Real.log_pos hN
  constructor
  · refine le_trans ?_ (dual_large_sieve H_Selberg N δ hN0 hδ B hB f)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      rw [Nat.mem_primesLE] at hp
      exact Finset.mem_Icc.2 ⟨hp.2.one_lt.le, hp.1⟩
    · intro _ _ _; positivity
  · have h1 : 1 ≤ 2 * eγ * Real.log B.card / Real.log N := by
      rw [le_div_iff₀ hlogN]; linarith
    have h0 : 0 ≤ (N + δ⁻¹) * ∑ b ∈ B, ‖f b‖ ^ 2 := by positivity
    calc (N + δ⁻¹) * ∑ b ∈ B, ‖f b‖ ^ 2 = (N + δ⁻¹) * (∑ b ∈ B, ‖f b‖ ^ 2) * 1 := by ring
      _ ≤ (N + δ⁻¹) * (∑ b ∈ B, ‖f b‖ ^ 2) * (2 * eγ * Real.log B.card / Real.log N) :=
          mul_le_mul_of_nonneg_left h1 h0
      _ = _ := by ring

/-! ### `rem:const-farey`: periodicity and Ramanujan sums -/

lemma eC_int (n : ℤ) : eC n = 1 := by
  unfold eC
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((n : ℝ) : ℂ) = n * (2 * Real.pi * Complex.I) by
    push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

lemma eC_add_int (x : ℝ) (n : ℤ) : eC (x + n) = eC x := by
  rw [eC_add, eC_int, mul_one]

/-- `e(m/q)` only depends on `m mod q`. -/
lemma eC_mod (m q : ℕ) (hq : 0 < q) :
    eC ((m : ℝ) / q) = eC (((m % q : ℕ) : ℝ) / q) := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hm : (m : ℝ) = (m % q : ℕ) + q * (m / q : ℕ) := by
    exact_mod_cast (Nat.mod_add_div m q).symm
  obtain ⟨k, hk⟩ : ∃ k, m / q = k := ⟨_, rfl⟩
  rw [hk] at hm
  have h2 : (m : ℝ) / q = ((m % q : ℕ) : ℝ) / q + (((k : ℕ) : ℤ) : ℝ) := by
    rw [hm, Int.cast_natCast]; field_simp
  rw [h2, eC_add_int]

/-- The Ramanujan sum `c_q(a) = ∑_{h mod q, (h,q)=1} e(ah/q)`. -/
def cR (q a : ℕ) : ℂ :=
  ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q), eC ((a : ℝ) * h / q)

lemma cR_eq_ramSum (q a : ℕ) [NeZero q] : cR q a = GaussFlat.ramSum (a : ZMod q) := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  unfold cR GaussFlat.ramSum
  rw [Finset.sum_filter]
  symm
  refine Finset.sum_nbij' (fun x => x.val) (fun h => (h : ZMod q)) ?_ ?_ ?_ ?_ ?_
  · intro x _; simp [ZMod.val_lt]
  · intro h _; simp
  · intro x _; simp
  · intro h hh; simp only [Finset.mem_range] at hh; simp [ZMod.val_cast_of_lt hh]
  · intro x _
    by_cases hx : IsUnit x
    · have hc : Nat.Coprime x.val q := by
        rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]; exact hx
      rw [MulChar.one_apply hx, one_mul, GaussFlat.stdAddChar_eq_eC]
      rw [show ((a : ZMod q) * x) = ((a * x.val : ℕ) : ZMod q) by
        push_cast; rw [ZMod.natCast_zmod_val]]
      rw [ZMod.val_natCast, ← eC_mod _ _ hq, ite_eq_left hc]
      push_cast; ring_nf
    · have hc : ¬ Nat.Coprime x.val q := by
        rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]; exact hx
      rw [MulChar.map_nonunit _ hx, zero_mul, ite_eq_right hc]

lemma norm_cR {q a : ℕ} (hq : 0 < q) (hsq : Squarefree q) (ha : Nat.Coprime a q) :
    ‖cR q a‖ = 1 := by
  have : NeZero q := ⟨hq.ne'⟩
  rw [cR_eq_ramSum]
  exact GaussFlat.norm_ramSum q hsq _ ((ZMod.isUnit_iff_coprime a q).2 ha)

/-! ### The Farey set -/

/-- Index set of the Farey fractions `a/q`: `1 ≤ q ≤ Q`, `0 ≤ a < q`, `(a, q) = 1`. -/
def fareyIdx (Q : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.Icc 1 Q).sigma (fun q => (Finset.range q).filter (fun a => Nat.Coprime a q))

/-- `(q, a) ↦ a/q`. -/
def fareyMap (x : Σ _ : ℕ, ℕ) : ℝ := (x.2 : ℝ) / x.1

/-- The Farey fractions of order `Q` in `[0, 1)` (the set `X` of `rem:const-farey`). -/
def farey (Q : ℕ) : Finset ℝ := (fareyIdx Q).image fareyMap

lemma mem_fareyIdx {Q : ℕ} {x : Σ _ : ℕ, ℕ} :
    x ∈ fareyIdx Q ↔ (1 ≤ x.1 ∧ x.1 ≤ Q) ∧ x.2 < x.1 ∧ Nat.Coprime x.2 x.1 := by
  simp [fareyIdx, Finset.mem_sigma]

lemma fareyMap_injOn (Q : ℕ) : Set.InjOn fareyMap (fareyIdx Q) := by
  rintro ⟨q, a⟩ hx ⟨q', a'⟩ hx' heq
  rw [Finset.mem_coe, mem_fareyIdx] at hx hx'
  simp only at hx hx'
  obtain ⟨⟨hq1, _⟩, _, hc⟩ := hx
  obtain ⟨⟨hq1', _⟩, _, hc'⟩ := hx'
  simp only [fareyMap] at heq
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hq0' : (q' : ℝ) ≠ 0 := by exact_mod_cast (show q' ≠ 0 by omega)
  have hcross : a * q' = a' * q := by
    rw [div_eq_div_iff hq0 hq0'] at heq; exact_mod_cast heq
  have h1 : q ∣ q' := by
    have : q ∣ q' * a := ⟨a', by rw [mul_comm q' a, hcross, mul_comm]⟩
    exact (Nat.Coprime.symm hc).dvd_of_dvd_mul_right this
  have h2 : q' ∣ q := by
    have : q' ∣ q * a' := ⟨a, by rw [mul_comm q a', ← hcross, mul_comm]⟩
    exact (Nat.Coprime.symm hc').dvd_of_dvd_mul_right this
  have hqq : q = q' := Nat.dvd_antisymm h1 h2
  subst hqq
  have : a = a' := Nat.eq_of_mul_eq_mul_right (by omega) hcross
  subst this
  rfl

lemma card_farey (Q : ℕ) : (farey Q).card = ∑ q ∈ Finset.Icc 1 Q, Nat.totient q := by
  rw [farey, Finset.card_image_of_injOn (fareyMap_injOn Q), fareyIdx, Finset.card_sigma]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [Nat.totient_eq_card_coprime]
  congr 1
  ext a; simp [Nat.coprime_comm]

lemma card_farey_le (Q : ℕ) : (farey Q).card ≤ Q ^ 2 := by
  rw [card_farey]
  calc ∑ q ∈ Finset.Icc 1 Q, Nat.totient q ≤ ∑ q ∈ Finset.Icc 1 Q, Q :=
        Finset.sum_le_sum (fun q hq => (Nat.totient_le q).trans (Finset.mem_Icc.1 hq).2)
    _ = Q ^ 2 := by simp [sq]

lemma le_card_farey (Q : ℕ) : Q ≤ (farey Q).card := by
  rw [card_farey]
  calc Q = ∑ q ∈ Finset.Icc 1 Q, 1 := by simp
    _ ≤ ∑ q ∈ Finset.Icc 1 Q, Nat.totient q :=
        Finset.sum_le_sum (fun q hq => Nat.totient_pos.2 (by
          have := (Finset.mem_Icc.1 hq).1; omega))

/-- Fact (F) of §4.4: distinct reduced fractions `a/q`, `a'/q'` in `[0, 1)` are at distance
`≥ 1/(q q')` in `ℝ/ℤ`. -/
lemma farey_spacing {a q a' q' : ℕ} (hq : 1 ≤ q) (hq' : 1 ≤ q') (ha : a < q) (ha' : a' < q')
    (hne : (a : ℝ) / q ≠ (a' : ℝ) / q') :
    1 / ((q : ℝ) * q') ≤ distZ ((a : ℝ) / q - (a' : ℝ) / q') := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hq0' : (0 : ℝ) < q' := by exact_mod_cast hq'
  set k : ℤ := round ((a : ℝ) / q - (a' : ℝ) / q') with hk
  set m : ℤ := (a : ℤ) * q' - (a' : ℤ) * q - k * q * q' with hm
  have hx : (a : ℝ) / q - (a' : ℝ) / q' - k = (m : ℝ) / (q * q') := by
    rw [hm]; push_cast; field_simp
  have hx0 : 0 ≤ (a : ℝ) / q := by positivity
  have hx1 : (a : ℝ) / q < 1 := by
    rw [div_lt_one hq0]; exact_mod_cast ha
  have hx0' : 0 ≤ (a' : ℝ) / q' := by positivity
  have hx1' : (a' : ℝ) / q' < 1 := by
    rw [div_lt_one hq0']; exact_mod_cast ha'
  have hm0 : m ≠ 0 := by
    intro hm0
    rw [hm0, Int.cast_zero, zero_div, sub_eq_zero] at hx
    have hk1 : (k : ℝ) < 1 := by linarith
    have hk2 : (-1 : ℝ) < k := by linarith
    have hk0 : k = 0 := by
      have : k < 1 := by exact_mod_cast hk1
      have : -1 < k := by exact_mod_cast hk2
      omega
    rw [hk0, Int.cast_zero, sub_eq_zero] at hx
    exact hne hx
  have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
    have := Int.one_le_abs hm0; exact_mod_cast this
  unfold distZ
  rw [← hk, hx, abs_div, abs_of_pos (by positivity : (0 : ℝ) < q * q')]
  exact div_le_div_of_nonneg_right hm1 (by positivity)

lemma farey_wellSpaced (Q : ℕ) : WellSpaced (1 / (Q : ℝ) ^ 2) (farey Q) := by
  intro x hx x' hx' hne
  rw [farey, Finset.mem_image] at hx hx'
  obtain ⟨⟨q, a⟩, hmem, rfl⟩ := hx
  obtain ⟨⟨q', a'⟩, hmem', rfl⟩ := hx'
  rw [mem_fareyIdx] at hmem hmem'
  simp only at hmem hmem'
  simp only [fareyMap] at hne ⊢
  have h := farey_spacing hmem.1.1 hmem'.1.1 hmem.2.1 hmem'.2.1 hne
  refine le_trans ?_ h
  have hq : (q : ℝ) ≤ Q := by exact_mod_cast hmem.1.2
  have hq' : (q' : ℝ) ≤ Q := by exact_mod_cast hmem'.1.2
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hmem.1.1
  have hq1' : (1 : ℝ) ≤ q' := by exact_mod_cast hmem'.1.1
  apply one_div_le_one_div_of_le (by positivity)
  rw [sq]; exact mul_le_mul hq hq' (by linarith) (by linarith)

/-! ### Exponential sums over primes at `a/q` -/

lemma card_coprime_range (q : ℕ) :
    ((Finset.range q).filter (fun h => Nat.Coprime h q)).card = Nat.totient q := by
  rw [Nat.totient_eq_card_coprime]
  congr 1; ext a; simp [Nat.coprime_comm]

lemma eC_frac_prime (a q p h : ℕ) (hq : 0 < q) (hp : p % q = h) :
    eC ((a : ℝ) / q * p) = eC ((a : ℝ) * h / q) := by
  have e1 : (a : ℝ) / q * p = ((a * p : ℕ) : ℝ) / q := by push_cast; ring
  have e2 : (a : ℝ) * h / q = ((a * h : ℕ) : ℝ) / q := by push_cast; ring
  have hmod : (a * p) % q = (a * h) % q := by
    have hpq : p ≡ h [MOD q] := by
      unfold Nat.ModEq; rw [hp, ← hp, Nat.mod_mod]
    exact Nat.ModEq.mul_left a hpq
  rw [e1, e2, eC_mod _ _ hq, eC_mod (a * h) _ hq, hmod]

/-- Splitting `∑_{p≤N} e(ap/q)` along the residue classes `h mod q`: the classes coprime to `q`
give `∑_h e(ah/q) π(N; q, h)`, the others contain only primes dividing `q`. -/
lemma primes_split (N : ℝ) (q a : ℕ) (hq : 0 < q) :
    ∃ R : ℂ, ‖R‖ ≤ q ∧ ∑ p ∈ Nat.primesLE ⌊N⌋₊, eC ((a : ℝ) / q * p) =
      ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
        eC ((a : ℝ) * h / q) * (Hyp.primeCountAP N q h : ℂ) + R := by
  set P := Nat.primesLE ⌊N⌋₊ with hP
  refine ⟨∑ p ∈ P.filter (fun p => ¬ Nat.Coprime (p % q) q), eC ((a : ℝ) / q * p), ?_, ?_⟩
  · refine (norm_sum_le _ _).trans ?_
    simp only [norm_eC, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsub : P.filter (fun p => ¬ Nat.Coprime (p % q) q) ⊆ q.divisors := by
      intro p hp
      rw [Finset.mem_filter, hP, Nat.mem_primesLE] at hp
      rw [ZMod.coprime_mod_iff_coprime, hp.1.2.coprime_iff_not_dvd, not_not] at hp
      exact Nat.mem_divisors.2 ⟨hp.2, hq.ne'⟩
    have := (Finset.card_le_card hsub).trans (Nat.card_divisors_le_self q)
    exact_mod_cast this
  · rw [← Finset.sum_filter_add_sum_filter_not P (fun p => Nat.Coprime (p % q) q)]
    congr 1
    rw [← Finset.sum_fiberwise_of_maps_to (s := P.filter (fun p => Nat.Coprime (p % q) q))
      (t := (Finset.range q).filter (fun h => Nat.Coprime h q)) (g := fun p => p % q)]
    · refine Finset.sum_congr rfl (fun h hh => ?_)
      rw [Finset.mem_filter, Finset.mem_range] at hh
      rw [Finset.sum_congr rfl (fun p hp => eC_frac_prime a q p h hq (Finset.mem_filter.1 hp).2),
        Finset.sum_const, nsmul_eq_mul, mul_comm]
      congr 2
      unfold Hyp.primeCountAP
      congr 1
      ext p
      simp only [Finset.mem_filter, hP, Nat.primesLE_eq_filter_Ioc_zero, Nat.ModEq,
        Nat.mod_eq_of_lt hh.1]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, _⟩, h3⟩; exact ⟨h1, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨⟨h1, h2⟩, h3 ▸ hh.2⟩, h3⟩
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨Finset.mem_range.2 (Nat.mod_lt _ hq), hp.2⟩

/-- Lower bound for `|∑_{p≤N} e(ap/q)|` from the equidistribution of primes in the reduced
residue classes mod `q` (with error `C` per class) and `|c_q(a)| = 1`. -/
lemma S_lower {N C : ℝ} {q a : ℕ} (hq : 0 < q) (hsq : Squarefree q) (ha : Nat.Coprime a q)
    (hSW : ∀ h : ℕ, Nat.Coprime h q →
      |(Hyp.primeCountAP N q h : ℝ) - (Nat.primeCounting ⌊N⌋₊ : ℝ) / Nat.totient q| ≤ C) :
    (Nat.primeCounting ⌊N⌋₊ : ℝ) / Nat.totient q - Nat.totient q * C - q ≤
      ‖∑ p ∈ Nat.primesLE ⌊N⌋₊, eC ((a : ℝ) / q * p)‖ := by
  obtain ⟨R, hR, hS⟩ := primes_split N q a hq
  set H := (Finset.range q).filter (fun h => Nat.Coprime h q) with hH
  set M : ℝ := (Nat.primeCounting ⌊N⌋₊ : ℝ) / Nat.totient q with hM
  have hsplit : ∑ h ∈ H, eC ((a : ℝ) * h / q) * (Hyp.primeCountAP N q h : ℂ) =
      (M : ℂ) * cR q a + ∑ h ∈ H, eC ((a : ℝ) * h / q) *
        (((Hyp.primeCountAP N q h : ℝ) - M : ℝ) : ℂ) := by
    rw [cR, ← hH, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    push_cast; ring
  have herr : ‖∑ h ∈ H, eC ((a : ℝ) * h / q) *
      (((Hyp.primeCountAP N q h : ℝ) - M : ℝ) : ℂ)‖ ≤ Nat.totient q * C := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ h ∈ H, ‖eC ((a : ℝ) * h / q) * (((Hyp.primeCountAP N q h : ℝ) - M : ℝ) : ℂ)‖
        ≤ ∑ h ∈ H, C := by
          refine Finset.sum_le_sum (fun h hh => ?_)
          rw [norm_mul, norm_eC, one_mul, Complex.norm_real, Real.norm_eq_abs]
          exact hSW h (Finset.mem_filter.1 hh).2
      _ = Nat.totient q * C := by rw [Finset.sum_const, nsmul_eq_mul, hH, card_coprime_range]
  have hM0 : 0 ≤ M := by positivity
  have hmain : ‖(M : ℂ) * cR q a‖ = M := by
    rw [norm_mul, norm_cR hq hsq ha, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hM0]
  rw [hS, hsplit]
  have t1 := norm_sub_norm_le ((M : ℂ) * cR q a)
    (-(∑ h ∈ H, eC ((a : ℝ) * h / q) * (((Hyp.primeCountAP N q h : ℝ) - M : ℝ) : ℂ) + R))
  rw [sub_neg_eq_add, norm_neg] at t1
  have t2 := norm_add_le (∑ h ∈ H, eC ((a : ℝ) * h / q) *
    (((Hyp.primeCountAP N q h : ℝ) - M : ℝ) : ℂ)) R
  rw [hmain] at t1
  rw [add_assoc]
  linarith

/-! ### `rem:const-farey` -/

/-- The dual form of `thm:constant` with the constant `c`: there are `t₀, N₀, κ > 0` such that
for `N ≥ N₀`, every `δ > 0`, every `δ`-well spaced `X` with `t₀ ≤ |X| ≤ N^κ` and all `(u_p)`,
`∑_{x∈X} |∑_{p≤N} u_p e(xp)|² ≤ c (N + δ⁻¹) (log |X|)/(log N) ∑_{p≤N} |u_p|²`.
`thm_constant_dual` is `∀ ε > 0, DualFormWith (2e^γ + ε)`; the best constant `c*` of
`rem:const-farey` is the infimum of the `c` with `∀ ε > 0, DualFormWith (c + ε)`. -/
def DualFormWith (c : ℝ) : Prop :=
  ∃ t₀ N₀ κ : ℝ, 0 < κ ∧ ∀ N : ℝ, N₀ ≤ N → ∀ δ : ℝ, 0 < δ →
    ∀ X : Finset ℝ, WellSpaced δ X → t₀ ≤ X.card → (X.card : ℝ) ≤ N ^ κ → ∀ u : ℕ → ℂ,
      ∑ x ∈ X, ‖∑ p ∈ Nat.primesLE ⌊N⌋₊, u p * eC (x * p)‖ ^ 2 ≤
        c * (N + δ⁻¹) * (Real.log X.card / Real.log N) * ∑ p ∈ Nat.primesLE ⌊N⌋₊, ‖u p‖ ^ 2

lemma Vmert_two : Shared.Vmert 2 = 1 := by
  unfold Shared.Vmert; simp; rfl

lemma primorialBelow_two : Shared.primorialBelow 2 = 1 := by
  unfold Shared.primorialBelow
  simp only [Nat.ceil_ofNat]
  apply Finset.prod_eq_one
  intro p hp
  rw [Finset.mem_filter, Finset.mem_range] at hp
  obtain ⟨hp1, hp2⟩ := hp
  have : p < 2 := by simpa using hp1
  interval_cases p <;> norm_num at hp2

/-- `∑_{q ≤ Q} μ²(q)/φ(q) ≥ log Q` (van Lint–Richert with `z₀ = 2`). -/
lemma sum_sqfree_inv_totient_ge (H_Classical_vLR : Interface.VanLintRichert) {Q : ℕ}
    (hQ : 1 ≤ Q) : Real.log Q ≤
      ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree, (1 : ℝ) / Nat.totient q := by
  have h1 := H_Classical_vLR Q 2 le_rfl (by exact_mod_cast hQ)
  rw [Vmert_two, one_mul] at h1
  have h2 : Shared.Gsv 1 Q 2 = ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree, (1 : ℝ) / Nat.totient q := by
    unfold Shared.Gsv
    rw [primorialBelow_two, Nat.floor_natCast]
    congr 1
    ext q; simp
  rw [h2] at h1
  exact (log_le_Hharm (by exact_mod_cast hQ)).trans h1

lemma key_eta {c η : ℝ} (hc : c < 1 / 2) (hη : η = (1 - 2 * max c 0) / 16) :
    0 < η ∧ η ≤ 1 / 16 ∧ 2 * c * (1 + η) < (1 - η) ^ 3 := by
  have hm0 : 0 ≤ max c 0 := le_max_right _ _
  have hm1 : max c 0 < 1 / 2 := max_lt hc (by norm_num)
  have hη0 : 0 < η := by rw [hη]; linarith
  have hη1 : η ≤ 1 / 16 := by rw [hη]; linarith
  refine ⟨hη0, hη1, ?_⟩
  have h3 : 1 - 3 * η ≤ (1 - η) ^ 3 := by
    nlinarith [sq_nonneg η, mul_nonneg (sq_nonneg η) (show 0 ≤ 3 - η by linarith)]
  rcases le_or_gt c 0 with hc0 | hc0
  · have : 0 < (1 - η) ^ 3 := by have : 0 < 1 - η := by linarith
                                 positivity
    nlinarith
  · have hmc : max c 0 = c := max_eq_left hc0.le
    rw [hmc] at hη
    nlinarith

/-- The lower bound of `rem:const-farey`:
`∑_{x ∈ X_Q} |∑_{p≤N} e(xp)|² ≥ (1 − η)² π(N)² log Q`, given equidistribution of the primes
`≤ N` in the reduced classes mod `q ≤ Q` with error `E` per class and `L E + L ≤ η π(N)/L`
(`L = log N ≥ Q`). -/
lemma farey_lower (H_Classical_vLR : Interface.VanLintRichert) {N η E : ℝ} {Q : ℕ}
    (hQ1 : 1 ≤ Q) (hQL : (Q : ℝ) ≤ Real.log N) (hη1 : η ≤ 1) (hE0 : 0 ≤ E)
    (hSW : ∀ q h : ℕ, 1 ≤ q → q ≤ Q → Nat.Coprime h q →
      |(Hyp.primeCountAP N q h : ℝ) - (Nat.primeCounting ⌊N⌋₊ : ℝ) / Nat.totient q| ≤ E)
    (herr : Real.log N * E + Real.log N ≤ η * (Nat.primeCounting ⌊N⌋₊ : ℝ) / Real.log N) :
    (1 - η) ^ 2 * (Nat.primeCounting ⌊N⌋₊ : ℝ) ^ 2 * Real.log Q ≤
      ∑ x ∈ farey Q, ‖∑ p ∈ Nat.primesLE ⌊N⌋₊, eC (x * p)‖ ^ 2 := by
  set π0 := (Nat.primeCounting ⌊N⌋₊ : ℝ) with hπ0
  set L := Real.log N with hL
  have hπ0nn : 0 ≤ π0 := by positivity
  have hL1 : 1 ≤ L := le_trans (by exact_mod_cast hQ1) hQL
  have hL0 : 0 < L := by linarith
  -- each fraction `a/q`, `q` squarefree
  have hper : ∀ q ∈ (Finset.Icc 1 Q).filter Squarefree,
      ∀ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      ((1 - η) * π0 / Nat.totient q) ^ 2 ≤
        ‖∑ p ∈ Nat.primesLE ⌊N⌋₊, eC ((a : ℝ) / q * p)‖ ^ 2 := by
    intro q hq a ha
    rw [Finset.mem_filter, Finset.mem_Icc] at hq
    rw [Finset.mem_filter] at ha
    have hq0 : 0 < q := by omega
    have hφ0 : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.2 hq0
    have hφq : (Nat.totient q : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
    have hqL : (q : ℝ) ≤ L := le_trans (by exact_mod_cast hq.1.2) hQL
    have hlow := S_lower hq0 hq.2 ha.2 (fun h hh => hSW q h hq.1.1 hq.1.2 hh)
    have h1 : (Nat.totient q : ℝ) * E + q ≤ η * π0 / Nat.totient q := by
      have e1 : (Nat.totient q : ℝ) * E ≤ L * E := mul_le_mul_of_nonneg_right (hφq.trans hqL) hE0
      have e2 : η * π0 / L ≤ η * π0 / Nat.totient q := by
        apply div_le_div_of_nonneg_left _ hφ0 (hφq.trans hqL)
        have : 0 ≤ η := by
          by_contra hneg; push Not at hneg
          have : η * π0 / L ≤ 0 := div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg hneg.le hπ0nn) hL0.le
          have : 0 < L * E + L := by positivity
          linarith
        positivity
      linarith
    have h2 : (1 - η) * π0 / Nat.totient q ≤
        ‖∑ p ∈ Nat.primesLE ⌊N⌋₊, eC ((a : ℝ) / q * p)‖ := by
      have : (1 - η) * π0 / Nat.totient q = π0 / Nat.totient q - η * π0 / Nat.totient q := by
        ring
      linarith
    have h3 : 0 ≤ (1 - η) * π0 / Nat.totient q := by
      apply div_nonneg _ hφ0.le; exact mul_nonneg (by linarith) hπ0nn
    exact pow_le_pow_left₀ h3 h2 2
  -- the sum over `X_Q`
  have hsub : ((Finset.Icc 1 Q).filter Squarefree).sigma
      (fun q => (Finset.range q).filter (fun a => Nat.Coprime a q)) ⊆ fareyIdx Q := by
    intro x hx
    rw [Finset.mem_sigma, Finset.mem_filter] at hx
    exact Finset.mem_sigma.2 ⟨hx.1.1, hx.2⟩
  rw [farey, Finset.sum_image (fareyMap_injOn Q)]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
  rw [Finset.sum_sigma]
  have hvlr := sum_sqfree_inv_totient_ge H_Classical_vLR hQ1
  calc (1 - η) ^ 2 * π0 ^ 2 * Real.log Q
      ≤ (1 - η) ^ 2 * π0 ^ 2 *
          ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree, (1 : ℝ) / Nat.totient q :=
        mul_le_mul_of_nonneg_left hvlr (by positivity)
    _ = ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree,
          ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            ((1 - η) * π0 / Nat.totient q) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun q hq => ?_)
        rw [Finset.mem_filter, Finset.mem_Icc] at hq
        have hφ0 : (Nat.totient q : ℝ) ≠ 0 := by
          exact_mod_cast (Nat.totient_pos.2 (by omega)).ne'
        rw [Finset.sum_const, card_coprime_range, nsmul_eq_mul]
        field_simp
    _ ≤ ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree,
          ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            ‖∑ p ∈ Nat.primesLE ⌊N⌋₊, eC ((a : ℝ) / q * p)‖ ^ 2 :=
        Finset.sum_le_sum (fun q hq => Finset.sum_le_sum (fun a ha => hper q hq a ha))
    _ = _ := rfl

/-- The analytic thresholds of `rem:const-farey`: one real `N` satisfying all of them. -/
lemma farey_thresholds (N₀ T κ η C' : ℝ) (hκ : 0 < κ) (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ N : ℝ, N₀ ≤ N ∧ 3 ≤ N ∧ T + 1 ≤ Real.log N ∧ Real.log N ≤ N ^ (κ / 2) ∧
      Real.log N ^ 2 / N ≤ η ∧ (1 - η) * (N / Real.log N) ≤ (Nat.primeCounting ⌊N⌋₊ : ℝ) ∧
      C' / Real.log N + Real.log N ^ 3 / N ≤ η * (1 - η) := by
  have E1 : ∀ᶠ N : ℝ in atTop, N₀ ≤ N := eventually_ge_atTop _
  have E2 : ∀ᶠ N : ℝ in atTop, 3 ≤ N := eventually_ge_atTop _
  have E3 : ∀ᶠ N : ℝ in atTop, T + 1 ≤ Real.log N :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  have E4 : ∀ᶠ N : ℝ in atTop, Real.log N ≤ N ^ (κ / 2) := by
    have := (isLittleO_log_rpow_atTop (r := κ / 2) (by positivity)).tendsto_div_nhds_zero
    filter_upwards [this.eventually (Iic_mem_nhds one_pos), eventually_gt_atTop 0] with N h1 h2
    rw [div_le_one (Real.rpow_pos_of_pos h2 _)] at h1
    exact h1
  have E5 : ∀ᶠ N : ℝ in atTop, Real.log N ^ 2 / N ≤ η := by
    have := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
    filter_upwards [this.eventually (Iic_mem_nhds hη0)] with N h
    simpa using h
  have E6 : ∀ᶠ N : ℝ in atTop, (1 - η) * (N / Real.log N) ≤ (Nat.primeCounting ⌊N⌋₊ : ℝ) := by
    have hz : ∀ᶠ x : ℝ in atTop, x / Real.log x ≠ 0 := by
      filter_upwards [eventually_gt_atTop 1] with x hx
      exact (div_pos (by linarith) (Real.log_pos hx)).ne'
    have ht := (Asymptotics.isEquivalent_iff_tendsto_one hz).1 Nat.isEquivalent_primeCounting
    filter_upwards [ht.eventually_const_lt (show 1 - η < 1 by linarith), eventually_gt_atTop 1]
      with x h1 h2
    simp only [Pi.div_apply] at h1
    have hpos : 0 < x / Real.log x := div_pos (by linarith) (Real.log_pos h2)
    rw [lt_div_iff₀ hpos] at h1; linarith
  have E7 : ∀ᶠ N : ℝ in atTop, C' / Real.log N + Real.log N ^ 3 / N ≤ η * (1 - η) := by
    have h1 : Tendsto (fun N : ℝ => C' / Real.log N) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have h2 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero
    have h3 := h1.add h2
    rw [add_zero] at h3
    have hpos : (0 : ℝ) < η * (1 - η) := mul_pos hη0 (by linarith)
    filter_upwards [h3.eventually (Iic_mem_nhds hpos)] with N h
    simpa using h
  obtain ⟨N, h1, h2, h3, h4, h5, h6, h7⟩ :=
    (E1.and (E2.and (E3.and (E4.and (E5.and (E6.and E7)))))).exists
  exact ⟨N, h1, h2, h3, h4, h5, h6, h7⟩

/-- The final comparison of `rem:const-farey`. -/
lemma farey_contra {c η π0 lQ T N L Q2 lX : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 16)
    (hkey : 2 * c * (1 + η) < (1 - η) ^ 3) (hπ : 0 < π0) (hlQ : 0 < lQ) (hN : 0 < N)
    (hL : 0 < L) (hLB : (1 - η) ^ 2 * π0 ^ 2 * lQ ≤ T)
    (hUB : T ≤ c * (N + Q2) * (lX / L) * π0) (hlX : lX ≤ 2 * lQ) (hlX0 : 0 ≤ lX)
    (hNQ : N + Q2 ≤ (1 + η) * N) (hQ2 : 0 ≤ Q2) (hNπ : (1 - η) * (N / L) ≤ π0) : False := by
  have hA : 0 < π0 ^ 2 * lQ := by positivity
  have h1η : 0 < 1 - η := by linarith
  rcases le_or_gt c 0 with hc0 | hc0
  · have e1 : c * (N + Q2) * (lX / L) * π0 = c * ((N + Q2) * (lX / L) * π0) := by ring
    have e2 : 0 ≤ (N + Q2) * (lX / L) * π0 := by positivity
    have e3 : c * ((N + Q2) * (lX / L) * π0) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc0 e2
    have e4 : 0 < (1 - η) ^ 2 * π0 ^ 2 * lQ := by positivity
    linarith
  · have h1 : c * (N + Q2) * (lX / L) * π0 ≤ c * ((1 + η) * N) * (2 * lQ / L) * π0 := by
      have e1 : c * (N + Q2) ≤ c * ((1 + η) * N) := mul_le_mul_of_nonneg_left hNQ hc0.le
      have e2 : lX / L ≤ 2 * lQ / L := div_le_div_of_nonneg_right hlX hL.le
      have e3 := mul_le_mul e1 e2 (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right e3 hπ.le
    have h2 : c * ((1 + η) * N) * (2 * lQ / L) * π0 = 2 * c * (1 + η) * lQ * π0 * (N / L) := by
      ring
    have h4 : 2 * c * (1 + η) * lQ * π0 * ((1 - η) * (N / L)) ≤
        2 * c * (1 + η) * lQ * π0 * π0 :=
      mul_le_mul_of_nonneg_left hNπ (by positivity)
    have h5 : (1 - η) ^ 2 * π0 ^ 2 * lQ ≤ 2 * c * (1 + η) * lQ * π0 * (N / L) :=
      le_trans hLB (le_trans hUB (le_trans h1 h2.le))
    have h6 : (1 - η) ^ 3 * (π0 ^ 2 * lQ) ≤ 2 * c * (1 + η) * (π0 ^ 2 * lQ) := by
      calc (1 - η) ^ 3 * (π0 ^ 2 * lQ) = (1 - η) * ((1 - η) ^ 2 * π0 ^ 2 * lQ) := by ring
        _ ≤ (1 - η) * (2 * c * (1 + η) * lQ * π0 * (N / L)) :=
            mul_le_mul_of_nonneg_left h5 h1η.le
        _ = 2 * c * (1 + η) * lQ * π0 * ((1 - η) * (N / L)) := by ring
        _ ≤ 2 * c * (1 + η) * lQ * π0 * π0 := h4
        _ = 2 * c * (1 + η) * (π0 ^ 2 * lQ) := by ring
    have := le_of_mul_le_mul_right h6 hA
    linarith

/-- **`rem:const-farey`** (Ramaré's Farey example, [Ra26, §7]): the dual form of
`thm:constant` fails with any constant `c < 1/2`.  Take `X` the Farey fractions of order
`Q = ⌊log N⌋`, `δ = Q⁻²` and `u_p = 1`; Siegel–Walfisz and `|c_q(a)| = 1` give
`|∑_{p≤N} e(ap/q)| ≈ π(N)/φ(q)` for squarefree `q ≤ Q`, and van Lint–Richert (`z₀ = 2`) gives
`∑_{q≤Q} μ²(q)/φ(q) ≥ log Q`, while the right-hand side is `≤ (2c + o(1)) π(N)² log Q`. -/
theorem rem_const_farey (H_SW : Hyp.SiegelWalfisz)
    (H_Classical_vLR : Interface.VanLintRichert) (c : ℝ) (hc : c < 1 / 2) :
    ¬ DualFormWith c := by
  rintro ⟨t₀, N₀, κ, hκ, hD⟩
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = (1 - 2 * max c 0) / 16 := ⟨_, rfl⟩
  obtain ⟨hη0, hη1, hkey⟩ := key_eta hc hηdef
  obtain ⟨C, hC⟩ := H_SW.uniform_pi 1 4 one_pos
  obtain ⟨N, hN₀, hN3, hNT, hNκ, hN5, hNπ, hN7⟩ :=
    farey_thresholds N₀ (max t₀ 2) κ η (max C 0) hκ hη0 (by linarith)
  have hN0 : 0 < N := by linarith
  set L := Real.log N with hLdef
  have hL3 : 3 ≤ L := by have := le_max_right t₀ 2; linarith
  have hL0 : 0 < L := by linarith
  set Q := ⌊L⌋₊ with hQdef
  have hQL : (Q : ℝ) ≤ L := Nat.floor_le hL0.le
  have hQL' : L - 1 < Q := by
    have := Nat.lt_floor_add_one L; rw [← hQdef] at this; linarith
  have hQt : t₀ ≤ Q := by have := le_max_left t₀ 2; linarith
  have hQ2 : (2 : ℝ) ≤ Q := by have := le_max_right t₀ 2; linarith
  have hQ1 : 1 ≤ Q := by exact_mod_cast (show (1 : ℝ) ≤ Q by linarith)
  set π0 := (Nat.primeCounting ⌊N⌋₊ : ℝ) with hπ0
  have hNL : 0 < N / L := div_pos hN0 hL0
  have hπpos : 0 < π0 := lt_of_lt_of_le (mul_pos (by linarith) hNL) hNπ
  -- Siegel–Walfisz in each reduced class
  set E := max C 0 * N / L ^ 4 with hE
  have hE0 : 0 ≤ E := by positivity
  have hSW : ∀ q h : ℕ, 1 ≤ q → q ≤ Q → Nat.Coprime h q →
      |(Hyp.primeCountAP N q h : ℝ) - π0 / Nat.totient q| ≤ E := by
    intro q h hq hqQ hcop
    have hqL : (q : ℝ) ≤ L ^ (1 : ℝ) := by
      rw [Real.rpow_one]; exact le_trans (by exact_mod_cast hqQ) hQL
    have := hC N hN3 q h hq hqL hcop
    refine this.trans ?_
    rw [show L ^ (4 : ℝ) = L ^ (4 : ℕ) by exact_mod_cast Real.rpow_natCast L 4, hE]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hN0.le
  -- the error condition
  have herr : L * E + L ≤ η * π0 / L := by
    have h5 : L * E + L = (max C 0 / L + L ^ 3 / N) * (N / L ^ 2) := by
      rw [hE]; field_simp
    have h3 : (max C 0 / L + L ^ 3 / N) * (N / L ^ 2) ≤ η * (1 - η) * (N / L ^ 2) :=
      mul_le_mul_of_nonneg_right hN7 (by positivity)
    have h4 : η * (1 - η) * (N / L ^ 2) ≤ η * π0 / L := by
      rw [show η * (1 - η) * (N / L ^ 2) = η * ((1 - η) * (N / L)) / L by field_simp]
      apply div_le_div_of_nonneg_right _ hL0.le
      exact mul_le_mul_of_nonneg_left hNπ hη0.le
    linarith
  -- the lower bound
  have hLB := farey_lower H_Classical_vLR hQ1 hQL (by linarith) hE0 hSW herr
  -- the upper bound: the dual form with `X = X_Q`, `δ = Q⁻²`, `u_p = 1`
  have hQpos : (0 : ℝ) < Q := by linarith
  have hδ : (0 : ℝ) < 1 / (Q : ℝ) ^ 2 := by positivity
  have hcardQ : (Q : ℝ) ≤ (farey Q).card := by exact_mod_cast le_card_farey Q
  have hcardQ2 : ((farey Q).card : ℝ) ≤ (Q : ℝ) ^ 2 := by exact_mod_cast card_farey_le Q
  have hcardN : ((farey Q).card : ℝ) ≤ N ^ κ := by
    have h1 : (Q : ℝ) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hQpos.le hQL 2
    have h2 : L ^ 2 ≤ (N ^ (κ / 2)) ^ 2 := pow_le_pow_left₀ hL0.le hNκ 2
    have h3 : (N ^ (κ / 2)) ^ 2 = N ^ κ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; congr 1; push_cast; ring
    linarith
  have hUB := hD N hN₀ (1 / (Q : ℝ) ^ 2) hδ (farey Q) (farey_wellSpaced Q)
    (hQt.trans hcardQ) hcardN (fun _ => 1)
  simp only [one_mul, norm_one, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
    Nat.primesLE_card_eq_primeCounting, one_div, inv_inv] at hUB
  rw [← hπ0] at hUB
  -- `log |X| ≤ 2 log Q`, `N + Q² ≤ (1 + η) N`, `N/log N ≤ π(N)/(1 − η)`
  have hcard0 : (0 : ℝ) < (farey Q).card := by linarith
  have hlogQ : 0 < Real.log Q := Real.log_pos (by linarith)
  have hlogX : Real.log (farey Q).card ≤ 2 * Real.log Q := by
    have e : Real.log ((Q : ℝ) ^ 2) = 2 * Real.log Q := by rw [Real.log_pow]; norm_num
    rw [← e]; exact Real.log_le_log hcard0 hcardQ2
  have hlogX0 : 0 ≤ Real.log (farey Q).card := Real.log_nonneg (by linarith)
  have hNQ : N + (Q : ℝ) ^ 2 ≤ (1 + η) * N := by
    have h1 : (Q : ℝ) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hQpos.le hQL 2
    have h2 : L ^ 2 ≤ η * N := by rw [div_le_iff₀ hN0] at hN5; linarith
    linarith
  exact farey_contra hη0 hη1 hkey hπpos hlogQ hN0 hL0 hLB hUB hlogX hlogX0 hNQ
    (by positivity) hNπ

/-- **`rem:const-farey`, consequence for the best constant**: if the dual form holds with the
constant `c + o(1)` (i.e. `DualFormWith (c + ε)` for every `ε > 0`), then `c ≥ 1/2`.  Together
with `thm_constant_dual` (`c = 2e^γ` is admissible), the best constant lies in `[1/2, 2e^γ]`. -/
theorem best_constant_ge_half (H_SW : Hyp.SiegelWalfisz)
    (H_Classical_vLR : Interface.VanLintRichert) (c : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → DualFormWith (c + ε)) : 1 / 2 ≤ c := by
  by_contra hlt
  push Not at hlt
  have hε : 0 < (1 / 2 - c) / 2 := by linarith
  exact rem_const_farey H_SW H_Classical_vLR (c + (1 / 2 - c) / 2) (by linarith) (h _ hε)

/-- `thm:constant` (dual form) in the notation of `rem:const-farey`: the constant `2e^γ + ε` is
admissible for every `ε > 0` (so `c* ≤ 2e^γ`). -/
theorem best_constant_le (H_Selberg : Hyp.SelbergMajorant) (H_Mertens : Hyp.MertensThird)
    (H_ConstantSieve_package : ∀ z0 z : ℝ, 8 ≤ z0 → 1 ≤ z →
      Interface.SieveMajorantPackage z0 z) :
    ∀ ε : ℝ, 0 < ε → DualFormWith (2 * eγ + ε) :=
  thm_constant_dual H_Selberg H_Mertens H_ConstantSieve_package

end

end ConstantMain
end PaperA

#print axioms PaperA.ConstantMain.kernel
#print axioms PaperA.ConstantMain.dual_large_sieve
#print axioms PaperA.ConstantMain.large_sieve
#print axioms PaperA.ConstantMain.prop_const_explicit
#print axioms PaperA.ConstantMain.prop_const_explicit_of_data
#print axioms PaperA.ConstantMain.prop_const_asymp
#print axioms PaperA.ConstantMain.thm_constant_R
#print axioms PaperA.ConstantMain.thm_constant_s
#print axioms PaperA.ConstantMain.thm_constant_dual
#print axioms PaperA.ConstantMain.cor_cuspconst
#print axioms PaperA.ConstantMain.cor_cuspconst_one_over_N
#print axioms PaperA.ConstantMain.rem_const_range
#print axioms PaperA.ConstantMain.rem_const_farey
#print axioms PaperA.ConstantMain.best_constant_ge_half
#print axioms PaperA.ConstantMain.best_constant_le
