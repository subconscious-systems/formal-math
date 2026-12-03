import PaperA.Classical

/-!
# Mertens' third theorem (`Mertens3.lean`)

This file proves `PaperA.Hyp.MertensThird` **unconditionally** (from Mathlib), so the hypothesis
`H_Mertens : Hyp.MertensThird` used in `Classical.lean` (`mertens3_bigO`, `landau_ratio`,
`landau_bound`, `mertens3_inv`) can be discharged by `PaperA.Mertens3.mertensThird`.

| Lean name | statement | paper label | hypotheses |
|---|---|---|---|
| `mertensThird` | `Hyp.MertensThird`: `(∏_{p≤x} p/(p−1)) / log x → e^γ` | Mertens 3 (§2.4, `eq:prelim-mertens`, ratio form) | — |
| `const_eq_gamma` | if `|log ∏_{p≤x} p/(p−1) − log log x − L| ≤ C/log x` for `x ≥ 2`, then `L = γ` | (auxiliary) | — |
| `log_zeta_eq` | `log ζ(s) = ∑_p −log(1 − p^{−s})` for real `s > 1` | (auxiliary) | — |
| `abel` | `∑_p log(p/(p−1)) p^{−(s−1)} = (s−1) ∫_1^∞ log Π(t) t^{−s} dt` | (auxiliary) | — |
| `mertens3_bigO` | `Interface.Mertens3BigO` (`= Classical.mertens3_bigO mertensThird`) | `eq:prelim-mertens` | — |
| `landau_ratio` | `Interface.LandauRatio` (`= Classical.landau_ratio mertensThird`) | `lem:prelim-landau` | — |
| `landau_bound` | `Interface.LandauBound` (`= Classical.landau_bound mertensThird`) | `lem:prelim-landau` | — |
| `mertens3_inv` | `∏_{p≤x}(1 − 1/p) · log x → e^{−γ}` | §2.4 | — |

The statement proved is exactly `PaperA.Hyp.MertensThird` (no weakening).

## Proof

`Classical.log_prod_sharp` gives, unconditionally, constants `L, C` with
`|log Π(x) − log log x − L| ≤ C/log x` for `x ≥ 2`, where `Π(x) = ∏_{p≤x} p/(p−1)`
(`Classical.PiP`).  The only work is to show `L = γ`.  For real `s > 1` put `δ = s − 1` and
`a_p = log(p/(p−1))` (`acoef`; `0` off the primes), so that `∑_{k≤t} a_k = log Π(t)`.

1. **Abel summation** (`abel`, from Mathlib's `LSeries_eq_mul_integral_of_nonneg`):
   `∑_p a_p p^{−δ} = δ ∫_1^∞ log Π(t) t^{−s} dt`.
2. **Splitting the integral** (`integral_decomp`): with `E(t) = log Π(t) − log log t − L`,
   `δ ∫_1^∞ log Π(t) t^{−s} = (−log δ − γ) + L + δ ∫_1^∞ E(t) t^{−s} dt`.  The first term is
   Mathlib's `Real.eulerMascheroniConstant_eq_neg_integral_log_log`
   (`γ = −log δ − δ ∫_1^∞ log log t · t^{−s} dt`, i.e. `Γ'(1) = −γ`), the second is
   `δ ∫_1^∞ t^{−s} dt = 1`.
3. **The error integral vanishes** (`R_tendsto`): `δ ∫_1^∞ E(t) t^{−s} dt → 0` as `s → 1⁺`, since
   `|E(t)| ≤ C/log t → 0` for `t ≥ 2` and `|E(t)| ≤ |log log t| + O(1)` near `t = 1`
   (integrable majorant `ε t^{−s} + T² (|log log t| + K) t^{−2}`).
4. **Euler product** (`log_zeta_eq`, from Mathlib's `riemannZeta_eulerProduct_exp_log`):
   `log ζ(s) = ∑_p −log(1 − p^{−s})`.
5. **Comparison** (`dcoef_bound`, `dcoef_tendsto`): `d_p(s) = −log(1 − p^{−s}) − a_p p^{−δ}`
   satisfies `|d_p(s)| ≤ 1/(p−1) − 1/p ≤ 2/p²` (concavity of `log` and `log y ≤ y − 1`) and
   `d_p(s) → 0`; by dominated convergence `∑_p d_p(s) → 0`.
6. **Pole of `ζ`** (Mathlib's `log_riemannZeta_add_log_sub_isLittleO_ofReal`):
   `log ζ(s) + log(s − 1) → 0`.

Combining, `L − γ = (log ζ(s) + log δ) − ∑_p d_p(s) − δ ∫ E t^{−s}` for every `s > 1`; the
right side tends to `0`, so `L = γ`, and `Π(x)/log x = exp(log Π(x) − log log x) → e^γ`.
-/

open Real Filter Topology MeasureTheory Finset

namespace PaperA.Mertens3

local notation "γ" => Real.eulerMascheroniConstant

/-! ## Step 1: the coefficients `a_p = log(p/(p−1))` and Abel summation -/

/-- `a_n = log(n/(n−1))` for `n` prime, `0` otherwise. -/
noncomputable def acoef (n : ℕ) : ℝ := if n.Prime then Real.log ((n:ℝ) / ((n:ℝ) - 1)) else 0

lemma acoef_nonneg (n : ℕ) : 0 ≤ acoef n := by
  unfold acoef
  split_ifs with h
  · exact Real.log_nonneg (Classical.one_le_ratio n h.two_le)
  · exact le_rfl

lemma sum_acoef (n : ℕ) : ∑ k ∈ Icc 1 n, acoef k =
    Real.log (∏ p ∈ Nat.primesLE n, ((p : ℝ) / ((p : ℝ) - 1))) := by
  rw [Real.log_prod]
  · rw [Nat.primesLE_eq_filter_Ioc_zero, Finset.sum_filter]
    have : Icc 1 n = Ioc 0 n := by ext k; simp; omega
    rw [this]
    rfl
  · intro p hp
    have h2 : (2:ℝ) ≤ p := by exact_mod_cast Nat.two_le_of_mem_primesLE hp
    exact (div_pos (by linarith) (by linarith)).ne'

lemma sum_acoef_floor (t : ℝ) : ∑ k ∈ Icc 1 ⌊t⌋₊, acoef k = Real.log (Classical.PiP t) := by
  rw [sum_acoef]; rfl

lemma sum_acoef_isBigO {r : ℝ} (hr : 0 < r) :
    (fun n : ℕ => ∑ k ∈ Icc 1 n, acoef k) =O[atTop] fun n : ℕ => (n : ℝ) ^ r := by
  have h1 : (fun n : ℕ => ∑ k ∈ Icc 1 n, acoef k) =O[atTop] (fun n : ℕ => Real.log n) := by
    refine Asymptotics.IsBigO.of_bound 100 ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
    have hl : 0 < Real.log n := Real.log_pos (by linarith)
    have h0 : 0 ≤ ∑ k ∈ Icc 1 n, acoef k := Finset.sum_nonneg (fun k _ => acoef_nonneg k)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0, abs_of_pos hl, sum_acoef]
    have h2 := Classical.prod_le_log_explicit (n : ℝ) hn2
    rw [Nat.floor_natCast] at h2
    have h3 := Real.log_le_log (Classical.prod_pos' n) h2
    have h4 := Real.log_le_sub_one_of_pos (x := 100 * Real.log n) (by positivity)
    linarith
  exact h1.trans ((isLittleO_log_rpow_atTop hr).isBigO.comp_tendsto tendsto_natCast_atTop_atTop)

lemma term_eq (s : ℝ) (n : ℕ) :
    LSeries.term (fun n => ((acoef n : ℝ) : ℂ)) (s : ℂ) n = ((acoef n / (n:ℝ) ^ s : ℝ) : ℂ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [acoef, Nat.not_prime_zero]
  · rw [LSeries.term_of_ne_zero hn]
    push_cast
    rw [Complex.ofReal_cpow (Nat.cast_nonneg n)]
    push_cast
    rfl

lemma lseries_eq (s : ℝ) :
    LSeries (fun n => ((acoef n : ℝ) : ℂ)) (s : ℂ) = ((∑' n : ℕ, acoef n / (n:ℝ) ^ s : ℝ) : ℂ) := by
  rw [LSeries, Complex.ofReal_tsum]
  congr 1; ext n
  exact term_eq s n

lemma summable_a (s : ℝ) (hs : 0 < s) : Summable (fun n : ℕ => acoef n / (n:ℝ) ^ s) := by
  have h := LSeriesSummable_of_sum_norm_bigO_and_nonneg (f := acoef) (r := s / 2)
    (s := (s:ℂ)) (sum_acoef_isBigO (by linarith)) acoef_nonneg (by linarith)
    (by simp; linarith)
  rw [LSeriesSummable] at h
  have e : LSeries.term (fun n => ((acoef n : ℝ) : ℂ)) (s : ℂ) =
      fun n => ((acoef n / (n:ℝ) ^ s : ℝ) : ℂ) := funext (term_eq s)
  rw [e] at h
  exact Complex.summable_ofReal.mp h

lemma abel (s : ℝ) (hs : 1 < s) :
    ∑' n : ℕ, acoef n / (n:ℝ) ^ (s - 1) =
      (s - 1) * ∫ t in Set.Ioi 1, Real.log (Classical.PiP t) * t ^ (-s) := by
  have h := LSeries_eq_mul_integral_of_nonneg acoef (r := (s - 1) / 2) (by linarith)
    (s := ((s - 1 : ℝ) : ℂ)) (by simp; linarith) (sum_acoef_isBigO (by linarith)) acoef_nonneg
  rw [lseries_eq] at h
  apply Complex.ofReal_injective
  rw [h]
  push_cast
  congr 1
  rw [← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
  have ht0 : (0:ℝ) ≤ t := le_of_lt (lt_trans one_pos ht)
  rw [← Complex.ofReal_sum, sum_acoef_floor]
  push_cast
  rw [Complex.ofReal_cpow ht0]
  push_cast
  ring_nf


/-! ## Step 4–5: the Euler product and the comparison `d_p(s)` -/

/-- `b_n(s) = −log(1 − n^{−s})` for `n` prime, `0` otherwise. -/
noncomputable def bcoef (s : ℝ) (n : ℕ) : ℝ := if n.Prime then -Real.log (1 - (n:ℝ) ^ (-s)) else 0

lemma one_sub_rpow_pos (s : ℝ) (hs : 0 < s) (p : ℕ) (hp : p.Prime) : 0 < 1 - (p:ℝ) ^ (-s) := by
  have h1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have := Real.rpow_lt_one_of_one_lt_of_neg h1 (by linarith : -s < 0)
  linarith

lemma log_zeta_eq (s : ℝ) (hs : 1 < s) :
    Real.log (riemannZeta s).re = ∑' n, bcoef s n := by
  have h := riemannZeta_eulerProduct_exp_log (s := (s:ℂ)) (by simpa using hs)
  have h2 : (∑' p : Nat.Primes, -Complex.log (1 - (p:ℂ) ^ (-(s:ℂ)))) =
      ((∑' p : Nat.Primes, -Real.log (1 - (p:ℝ) ^ (-s)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    congr 1; ext p
    have hp : (0:ℝ) < p := by exact_mod_cast p.prop.pos
    have h3 : (p:ℂ) ^ (-(s:ℂ)) = (((p:ℝ) ^ (-s) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow hp.le]; push_cast; rfl
    have h4 := one_sub_rpow_pos s (by linarith) p p.prop
    rw [h3, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_log h4.le]
    push_cast; ring
  rw [h2, ← Complex.ofReal_exp] at h
  rw [← h, Complex.ofReal_re, Real.log_exp]
  rw [← (Subtype.val_injective : Function.Injective (Subtype.val : Nat.Primes → ℕ)).tsum_eq
    (f := bcoef s)]
  · refine tsum_congr (fun p => ?_); simp [bcoef, p.prop]
  · intro n hn
    simp only [Function.mem_support, bcoef, ne_eq, ite_eq_right_iff, Classical.not_imp] at hn
    exact ⟨⟨n, hn.1⟩, rfl⟩

/-- `d_n(s) = b_n(s) − a_n n^{−(s−1)}`. -/
noncomputable def dcoef (s : ℝ) (n : ℕ) : ℝ := bcoef s n - acoef n / (n:ℝ) ^ (s - 1)

lemma dcoef_bound (s : ℝ) (hs : 1 ≤ s) (n : ℕ) : |dcoef s n| ≤ 2 * ((n:ℝ) ^ 2)⁻¹ := by
  unfold dcoef bcoef acoef
  split_ifs with hp
  swap
  · simp
  have h2 : (2:ℝ) ≤ n := by exact_mod_cast hp.two_le
  have hn0 : (0:ℝ) < n := by linarith
  set u : ℝ := (n:ℝ)⁻¹ with hu
  set w : ℝ := (n:ℝ) ^ (-(s - 1)) with hw
  have hw0 : 0 < w := Real.rpow_pos_of_pos hn0 _
  have hw1 : w ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 / 2 := by rw [hu]; rw [inv_le_comm₀ hn0 (by norm_num)]; linarith
  have hns : (n:ℝ) ^ (-s) = w * u := by
    rw [hw, hu, ← Real.rpow_neg_one, ← Real.rpow_add hn0]; ring_nf
  have hdiv : 1 / (n:ℝ) ^ (s - 1) = w := by
    rw [hw, Real.rpow_neg hn0.le, one_div]
  have hphi : Real.log ((n:ℝ) / ((n:ℝ) - 1)) = -Real.log (1 - u) := by
    rw [← Real.log_inv]; congr 1; rw [hu]; field_simp
  have hb := Classical.hfun_bounds n hp.two_le
  simp only [Classical.hfun] at hb
  rw [hns, div_eq_mul_one_div, hdiv, hphi]
  -- concavity: w log(1-u) ≤ log(1 - w u)
  have hconc : w * Real.log (1 - u) ≤ Real.log (1 - w * u) := by
    have := (strictConcaveOn_log_Ioi.concaveOn).2 (show (1:ℝ) ∈ Set.Ioi 0 by simp)
      (show 1 - u ∈ Set.Ioi 0 by simp; linarith) (show 0 ≤ 1 - w by linarith) hw0.le
      (show 1 - w + w = 1 by ring)
    simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at this
    convert this using 2; ring
  have hlow : w * u ≤ -Real.log (1 - w * u) := by
    have := Real.log_le_sub_one_of_pos (x := 1 - w * u) (by nlinarith)
    linarith
  have hb2 : 1 / ((n:ℝ) - 1) - 1 / n ≤ 2 * ((n:ℝ) ^ 2)⁻¹ := by
    rw [div_sub_div _ _ (by linarith) hn0.ne', div_le_iff₀ (by nlinarith)]
    field_simp
    nlinarith
  rw [abs_le]
  constructor
  · -- lower
    have : -Real.log (1 - u) - u = Real.log ((n:ℝ) / ((n:ℝ) - 1)) - 1 / n := by
      rw [hphi, hu, one_div]
    nlinarith
  · nlinarith

lemma dcoef_tendsto (n : ℕ) : Tendsto (fun s => dcoef s n) (𝓝[>] 1) (𝓝 0) := by
  unfold dcoef bcoef acoef
  split_ifs with hp
  swap
  · simp
  have h2 : (2:ℝ) ≤ n := by exact_mod_cast hp.two_le
  have hn0 : (0:ℝ) < n := by linarith
  apply tendsto_nhdsWithin_of_tendsto_nhds
  have hc : Continuous (fun s : ℝ => (n:ℝ) ^ (-s)) :=
    continuous_const.rpow continuous_neg (fun _ => Or.inl hn0.ne')
  have hc2 : Continuous (fun s : ℝ => (n:ℝ) ^ (s - 1)) :=
    continuous_const.rpow (continuous_id.sub continuous_const) (fun _ => Or.inl hn0.ne')
  have h1 : 1 - (n:ℝ) ^ (-(1:ℝ)) ≠ 0 := (one_sub_rpow_pos 1 one_pos n hp).ne'
  have hT : Tendsto (fun s : ℝ => -Real.log (1 - (n:ℝ) ^ (-s)) -
      Real.log ((n:ℝ) / ((n:ℝ) - 1)) / (n:ℝ) ^ (s - 1)) (𝓝 1)
      (𝓝 (-Real.log (1 - (n:ℝ) ^ (-(1:ℝ))) -
        Real.log ((n:ℝ) / ((n:ℝ) - 1)) / (n:ℝ) ^ ((1:ℝ) - 1))) := by
    apply Tendsto.sub
    · exact ((tendsto_const_nhds.sub (hc.tendsto 1)).log h1).neg
    · exact tendsto_const_nhds.div (hc2.tendsto 1) (by positivity)
  convert hT using 2
  rw [sub_self, Real.rpow_zero, div_one, Real.rpow_neg_one, ← Real.log_inv]
  rw [eq_comm, sub_eq_zero]
  congr 1
  field_simp


lemma summable_d (s : ℝ) (hs : 1 ≤ s) : Summable (dcoef s) :=
  Summable.of_norm_bounded ((Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left 2)
    (fun n => by rw [Real.norm_eq_abs]; exact dcoef_bound s hs n)

/-! ## Steps 2–3: splitting the integral -/

lemma PiP_lt_two (t : ℝ) (ht : t < 2) : Classical.PiP t = 1 := by
  unfold Classical.PiP
  have h : ⌊t⌋₊ < 2 := by
    rcases le_or_gt 0 t with h0 | h0
    · exact (Nat.floor_lt h0).2 (by exact_mod_cast ht)
    · rw [Nat.floor_of_nonpos h0.le]; norm_num
  have : Nat.primesLE ⌊t⌋₊ = ∅ := by
    ext p
    simp only [Nat.mem_primesLE, Finset.notMem_empty, iff_false, not_and]
    intro hp hpr
    have := hpr.two_le
    omega
  rw [this, Finset.prod_empty]

lemma measurable_PiP : Measurable Classical.PiP := by
  have : Classical.PiP =
      (fun n : ℕ => ∏ p ∈ Nat.primesLE n, ((p:ℝ) / ((p:ℝ) - 1))) ∘ (fun t : ℝ => ⌊t⌋₊) := rfl
  rw [this]
  exact measurable_from_nat.comp Nat.measurable_floor

/-- The error term `E(t) = log Π(t) − log log t − L`. -/
noncomputable def Eerr (L t : ℝ) : ℝ := Real.log (Classical.PiP t) - Real.log (Real.log t) - L

lemma measurable_Eerr (L : ℝ) : Measurable (Eerr L) := by
  unfold Eerr
  exact ((Real.measurable_log.comp measurable_PiP).sub
    (Real.measurable_log.comp Real.measurable_log)).sub measurable_const

section

variable (L C : ℝ) (hC : 0 ≤ C)
  (hLC : ∀ x : ℝ, 2 ≤ x → |Real.log (Classical.PiP x) - Real.log (Real.log x) - L| ≤ C / Real.log x)
include hC hLC

lemma Eerr_bound (t : ℝ) :
    |Eerr L t| ≤ |Real.log (Real.log t)| + (|L| + C / Real.log 2) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC2 : 0 ≤ C / Real.log 2 := div_nonneg hC hl2.le
  rcases lt_or_ge t 2 with h2 | h2
  · rw [Eerr, PiP_lt_two t h2, Real.log_one, zero_sub]
    calc |-Real.log (Real.log t) - L| ≤ |-Real.log (Real.log t)| + |L| := abs_sub _ _
      _ = |Real.log (Real.log t)| + |L| := by rw [abs_neg]
      _ ≤ _ := by linarith
  · have h := hLC t h2
    have h3 : C / Real.log t ≤ C / Real.log 2 :=
      div_le_div_of_nonneg_left hC hl2 (Real.log_le_log (by norm_num) h2)
    rw [Eerr]
    have := abs_nonneg (Real.log (Real.log t))
    have := abs_nonneg L
    linarith

lemma integrable_Eerr (s : ℝ) (hs : 1 < s) :
    IntegrableOn (fun t => Eerr L t * t ^ (-s)) (Set.Ioi 1) := by
  have hI1 := Real.integrableOn_log_log_mul_rpow hs
  have hI2 : IntegrableOn (fun t : ℝ => t ^ (-s)) (Set.Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
  refine Integrable.mono' (hI1.norm.add (hI2.const_mul (|L| + C / Real.log 2))) ?_ ?_
  · exact ((measurable_Eerr L).mul (measurable_id.pow_const _)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 < t := ht
    have hp : 0 < t ^ (-s) := Real.rpow_pos_of_pos (by linarith) _
    simp only [Pi.add_apply, norm_mul, Real.norm_eq_abs, abs_of_pos hp]
    have := Eerr_bound L C hC hLC t
    have h0 := abs_nonneg (Real.log (Real.log t))
    nlinarith

lemma integral_decomp (s : ℝ) (hs : 1 < s) :
    (s - 1) * ∫ t in Set.Ioi 1, Real.log (Classical.PiP t) * t ^ (-s) =
      -Real.log (s - 1) - γ + L + (s - 1) * ∫ t in Set.Ioi 1, Eerr L t * t ^ (-s) := by
  have hI1 := Real.integrableOn_log_log_mul_rpow hs
  have hI2 : IntegrableOn (fun t : ℝ => t ^ (-s)) (Set.Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
  have hI3 := integrable_Eerr L C hC hLC s hs
  have e : ∀ t : ℝ, Real.log (Classical.PiP t) * t ^ (-s) =
      Real.log (Real.log t) * t ^ (-s) + (L * t ^ (-s) + Eerr L t * t ^ (-s)) := by
    intro t; unfold Eerr; ring
  simp_rw [e]
  rw [integral_add (f := fun t => Real.log (Real.log t) * t ^ (-s))
    (g := fun t => L * t ^ (-s) + Eerr L t * t ^ (-s)) hI1 (by exact (hI2.const_mul L).add hI3),
    integral_add (f := fun t => L * t ^ (-s)) (g := fun t => Eerr L t * t ^ (-s))
      (hI2.const_mul L) hI3,
    integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) one_pos, Real.one_rpow]
  have hγ := Real.eulerMascheroniConstant_eq_neg_integral_log_log hs
  have hs1 : s - 1 ≠ 0 := by linarith
  have e2 : -s + 1 = -(s - 1) := by ring
  rw [e2]
  field_simp
  linarith

lemma R_tendsto :
    Tendsto (fun s => (s - 1) * ∫ t in Set.Ioi 1, Eerr L t * t ^ (-s)) (𝓝[>] 1) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set ε' := ε / 2 with hε'
  have hε'0 : 0 < ε' := by positivity
  set K := |L| + C / Real.log 2 with hK
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK0 : 0 ≤ K := by positivity
  set T := max 2 (Real.exp (C / ε')) with hT
  have hT2 : 2 ≤ T := le_max_left _ _
  have hTe : Real.exp (C / ε') ≤ T := le_max_right _ _
  -- the majorant
  set G : ℝ → ℝ := fun t => T ^ 2 * (|Real.log (Real.log t) * t ^ (-(2:ℝ))| + K * t ^ (-(2:ℝ)))
    with hG
  have hI1 := Real.integrableOn_log_log_mul_rpow (s := 2) (by norm_num)
  have hI2' : IntegrableOn (fun t : ℝ => t ^ (-(2:ℝ))) (Set.Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
  have hGint : IntegrableOn G (Set.Ioi 1) :=
    (hI1.norm.add (hI2'.const_mul K)).const_mul _
  set B := ∫ t in Set.Ioi 1, G t with hB
  have hB0 : 0 ≤ B := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro t ht
    have : 0 ≤ t ^ (-(2:ℝ)) := Real.rpow_nonneg (by linarith [show (1:ℝ) < t from ht]) _
    positivity
  have hpos : 0 < ε' / (B + 1) := by positivity
  have hev : Set.Ioo 1 (1 + ε' / (B + 1)) ∈ 𝓝[>] (1:ℝ) := Ioo_mem_nhdsGT (by linarith)
  filter_upwards [hev] with s hs
  obtain ⟨hs1, hs2⟩ := hs
  have hI2 : IntegrableOn (fun t : ℝ => t ^ (-s)) (Set.Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
  -- pointwise majorant
  have hpt : ∀ t ∈ Set.Ioi (1:ℝ), ‖Eerr L t * t ^ (-s)‖ ≤ ε' * t ^ (-s) + G t := by
    intro t ht
    have ht1 : 1 < t := ht
    have ht0 : 0 < t := by linarith
    have hp : 0 < t ^ (-s) := Real.rpow_pos_of_pos ht0 _
    have hp1 : t ^ (-s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht1.le (by linarith)
    have hq : 0 < t ^ (-(2:ℝ)) := Real.rpow_pos_of_pos ht0 _
    have hG0 : 0 ≤ G t := by simp only [hG]; positivity
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp]
    rcases le_or_gt T t with hTt | hTt
    · -- large t
      have h2 : 2 ≤ t := hT2.trans hTt
      have hlt : 0 < Real.log t := Real.log_pos (by linarith)
      have hE := hLC t h2
      have hCl : C / Real.log t ≤ ε' := by
        rw [div_le_iff₀ hlt]
        have h3 : C / ε' ≤ Real.log t := by
          rw [← Real.log_exp (C / ε')]
          exact Real.log_le_log (Real.exp_pos _) (hTe.trans hTt)
        rw [div_le_iff₀ hε'0] at h3
        linarith
      have : |Eerr L t| ≤ ε' := (hE.trans hCl)
      nlinarith
    · -- small t
      have hE := Eerr_bound L C hC hLC t
      have hT2' : 1 ≤ T ^ 2 * t ^ (-(2:ℝ)) := by
        rw [Real.rpow_neg ht0.le, Real.rpow_two, ← div_eq_mul_inv, one_le_div (by positivity)]
        exact pow_le_pow_left₀ ht0.le hTt.le 2
      have hGt : G t = T ^ 2 * t ^ (-(2:ℝ)) * (|Real.log (Real.log t)| + K) := by
        simp only [hG]
        rw [abs_mul, abs_of_pos hq]; ring
      have h4 : |Eerr L t| * t ^ (-s) ≤ |Eerr L t| := by
        have := abs_nonneg (Eerr L t)
        nlinarith
      have h5 : |Real.log (Real.log t)| + K ≤ G t := by
        rw [hGt]
        have : 0 ≤ |Real.log (Real.log t)| + K := by positivity
        nlinarith
      have : 0 ≤ ε' * t ^ (-s) := by positivity
      linarith
  have hint : ∫ t in Set.Ioi 1, ‖Eerr L t * t ^ (-s)‖ ≤ ε' / (s - 1) + B := by
    calc ∫ t in Set.Ioi 1, ‖Eerr L t * t ^ (-s)‖
        ≤ ∫ t in Set.Ioi 1, (ε' * t ^ (-s) + G t) := by
          apply integral_mono_of_nonneg
          · exact Eventually.of_forall (fun t => norm_nonneg _)
          · exact (hI2.const_mul ε').add hGint
          · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            exact hpt t ht
      _ = ε' / (s - 1) + B := by
          rw [integral_add (f := fun t => ε' * t ^ (-s)) (hI2.const_mul ε') hGint,
            integral_const_mul,
            integral_Ioi_rpow_of_lt (by linarith) one_pos, Real.one_rpow]
          have hs1' : s - 1 ≠ 0 := by linarith
          have e2 : -s + 1 = -(s - 1) := by ring
          rw [e2, ← hB]
          field_simp
  have hnorm := norm_integral_le_integral_norm (μ := volume.restrict (Set.Ioi (1:ℝ)))
    (fun t => Eerr L t * t ^ (-s))
  rw [dist_zero_right, norm_mul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < s - 1)]
  have hsB : (s - 1) * B ≤ (s - 1) * (B + 1) := by nlinarith
  have hsB2 : (s - 1) * (B + 1) < ε' :=
    (lt_div_iff₀ (by positivity : (0:ℝ) < B + 1)).1 (show s - 1 < ε' / (B + 1) by linarith)
  calc (s - 1) * ‖∫ t in Set.Ioi 1, Eerr L t * t ^ (-s)‖
      ≤ (s - 1) * (ε' / (s - 1) + B) :=
        mul_le_mul_of_nonneg_left (hnorm.trans hint) (by linarith)
    _ = ε' + (s - 1) * B := by field_simp
    _ < ε := by linarith

end


/-! ## Conclusion -/

/-- **The constant is `γ`.**  If `|log ∏_{p≤x} p/(p−1) − log log x − L| ≤ C/log x` for all
`x ≥ 2`, then `L = γ`. -/
theorem const_eq_gamma (L C : ℝ)
    (hLC : ∀ x : ℝ, 2 ≤ x →
      |Real.log (Classical.PiP x) - Real.log (Real.log x) - L| ≤ C / Real.log x) :
    L = γ := by
  have hC : 0 ≤ C := by
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h := hLC 2 le_rfl
    have : 0 ≤ C / Real.log 2 := (abs_nonneg _).trans h
    exact (div_nonneg_iff.1 this).elim (fun h => h.1) (fun h => absurd h.2 (not_le.2 hl2))
  -- `log ζ(s) + log(s − 1) → 0`
  have hZ : Tendsto (fun s : ℝ => Real.log (riemannZeta s).re + Real.log (s - 1)) (𝓝[>] 1)
      (𝓝 0) :=
    (Asymptotics.isLittleO_one_iff ℝ).1 log_riemannZeta_add_log_sub_isLittleO_ofReal
  -- `∑_p d_p(s) → 0`
  have hD : Tendsto (fun s => ∑' n, dcoef s n) (𝓝[>] 1) (𝓝 0) := by
    have := tendsto_tsum_of_dominated_convergence (bound := fun n : ℕ => 2 * ((n:ℝ) ^ 2)⁻¹)
      ((Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left 2) dcoef_tendsto ?_
    · simpa using this
    · filter_upwards [self_mem_nhdsWithin] with s hs n
      rw [Real.norm_eq_abs]
      exact dcoef_bound s (le_of_lt hs) n
  have hR := R_tendsto L C hC hLC
  have hlim := (hZ.sub hD).sub hR
  simp only [sub_zero] at hlim
  have hconst : Tendsto (fun _ : ℝ => L - γ) (𝓝[>] 1) (𝓝 0) := by
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs : 1 < s := hs
    have h1 := log_zeta_eq s hs
    have h2 : ∑' n, bcoef s n = ∑' n, acoef n / (n:ℝ) ^ (s - 1) + ∑' n, dcoef s n := by
      rw [← Summable.tsum_add (summable_a (s - 1) (by linarith)) (summable_d s hs.le)]
      refine tsum_congr (fun n => ?_)
      unfold dcoef; ring
    have h3 := abel s hs
    have h4 := integral_decomp L C hC hLC s hs
    rw [h1, h2, h3, h4]
    ring
  have := tendsto_nhds_unique hconst tendsto_const_nhds
  linarith

/-- **Mertens' third theorem** (Mertens 1874; Hardy–Wright, Theorem 429):
`(∏_{p≤x} p/(p−1)) / log x → e^γ` as `x → ∞`.  This is exactly `PaperA.Hyp.MertensThird`. -/
theorem mertensThird : PaperA.Hyp.MertensThird := by
  obtain ⟨L, C, hLC⟩ := Classical.log_prod_sharp
  have hL := const_eq_gamma L C hLC
  rw [hL] at hLC
  have h1 : Tendsto (fun x => Real.log (Classical.PiP x) - Real.log (Real.log x)) atTop
      (𝓝 γ) := by
    have hT : Tendsto (fun x : ℝ => C / Real.log x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have hT1 : Tendsto (fun x : ℝ => γ - C / Real.log x) atTop (𝓝 γ) := by
      simpa using (tendsto_const_nhds (x := γ)).sub hT
    have hT2 : Tendsto (fun x : ℝ => γ + C / Real.log x) atTop (𝓝 γ) := by
      simpa using (tendsto_const_nhds (x := γ)).add hT
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hT1 hT2
    · filter_upwards [eventually_ge_atTop 2] with x hx
      have := (abs_le.1 (hLC x hx)).1
      linarith
    · filter_upwards [eventually_ge_atTop 2] with x hx
      have := (abs_le.1 (hLC x hx)).2
      linarith
  have h2 := (Real.continuous_exp.tendsto γ).comp h1
  apply h2.congr'
  filter_upwards [eventually_gt_atTop 1] with x hx
  simp only [Function.comp]
  rw [Real.exp_sub, Real.exp_log (Classical.PiP_pos x), Real.exp_log (Real.log_pos hx)]
  rfl

/-! ## Unconditional corollaries (discharging `H_Mertens` in `Classical.lean`) -/

/-- `eq:prelim-mertens`: `∏_{p≤x} p/(p−1) = e^γ log x + O(1)` for `x ≥ 2`, unconditionally. -/
theorem mertens3_bigO : Interface.Mertens3BigO := Classical.mertens3_bigO mertensThird

/-- `lem:prelim-landau`, first claim, unconditionally. -/
theorem landau_ratio : Interface.LandauRatio := Classical.landau_ratio mertensThird

/-- `lem:prelim-landau`, second claim, unconditionally. -/
theorem landau_bound : Interface.LandauBound := Classical.landau_bound mertensThird

/-- `∏_{p≤x} (1 − 1/p) · log x → e^{−γ}`, unconditionally. -/
theorem mertens3_inv :
    Tendsto (fun x : ℝ => (∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - 1 / (p : ℝ))) * Real.log x) atTop
      (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) :=
  Classical.mertens3_inv mertensThird

end PaperA.Mertens3

#print axioms PaperA.Mertens3.abel
#print axioms PaperA.Mertens3.log_zeta_eq
#print axioms PaperA.Mertens3.const_eq_gamma
#print axioms PaperA.Mertens3.mertensThird
#print axioms PaperA.Mertens3.mertens3_bigO
#print axioms PaperA.Mertens3.landau_ratio
#print axioms PaperA.Mertens3.landau_bound
#print axioms PaperA.Mertens3.mertens3_inv
