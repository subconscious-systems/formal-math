import PaperA.Hypotheses

/-!
# Paper A — Selberg's majorant of an interval (`lem:const-majorant`), proved

This module **proves** the literature hypothesis `PaperA.Hyp.SelbergMajorant` (the paper's
`lem:const-majorant`, [Ra26, Lemma 6.1], [Ra24, Lemma 3.3], [Va85]) from Mathlib, in exactly the
form stated in `Hypotheses.lean`: for all `N, δ > 0` there is a continuous `ψ ≥ 0` with
`ψ ≥ 1` on `[0, N]`, `ψ(t) ≤ C/(1 + t²)`, `ψ` integrable, `∫ ψ = N + δ⁻¹` (constant exactly `1`
in front of `δ⁻¹`, for every real `N` and `δ`, not only for `Nδ ∈ ℤ`), and
`𝓕 ψ (α) = 0` for `|α| > δ`.

## Main results

| Lean name | statement | paper label | hypotheses |
|---|---|---|---|
| `selbergMajorant` | `Hyp.SelbergMajorant` | `lem:const-majorant` ([Ra26, Lemma 6.1]) | none |
| `fourier_K` | `𝓕 K = Λ`, `K(x) = (sin πx/πx)²`, `Λ(t) = max(0, 1 − |t|)` | (Fejér kernel) | none |
| `integral_K` | `∫ K = 1` | — | none |
| `tsum_int_K` | `∑_{n∈ℤ} K(x + n) = 1`, i.e. `∑_n (x − n)⁻² = π²/sin²(πx)` | — | none |
| `E_nonneg`, `E_le_K` | `0 ≤ (B − sgn)/2 ≤ K` (Beurling's inequality `B ≥ sgn`) | [Va85] | none |
| `integral_E` | `∫ (B − sgn)/2 = 1/2` | [Va85] | none |
| `fourier_E` | `𝓕((B − sgn)/2)(α) = 1/(−2πiα)` for `|α| > 1`, `α ∉ ℤ` (i.e. `B̂ = 0` off `[−1, 1]`) | [Va85] | none |
| `SL_ge_one`, `SL_nonneg`, `SL_le`, `integral_SL`, `fourier_SL` | the properties of `S_L(x) = (B(x) + B(L − x))/2` (case `δ = 1`) | [Va85] | none |

## Construction (all steps proved here)
1. `K(x) = sinc(πx)²`.  `𝓕 Λ = K` by explicit integration (`fourier_Lam`), hence `𝓕 K = Λ` by
   Mathlib's Fourier inversion (`MeasureTheory.Integrable.fourierInv_fourier_eq`).
2. Poisson summation (`Real.tsum_eq_tsum_fourier_of_rpow_decay`) applied to `K` gives
   `∑_{n∈ℤ} K(x + n) = 𝓕K(0) = 1` (`tsum_int_K`, `poisson_K`).
3. Beurling's function `B(x) = 1 + 2xK(x) − 2∑_{n≥1} K(x + n)`, which equals Vaaler's
   `(sin πx/π)² (∑_{n≥0} (x−n)⁻² − ∑_{n≥1} (x+n)⁻² + 2/x)`; it is continuous (`continuous_B`).
   `E = (B − sgn)/2` (with `sgn 0 = −1`).  Telescoping (`Tp_le`, `Tp_ge`) and step 2 give
   `0 ≤ E ≤ K` and `E(x) + E(−x) = K(x)` for `x ≠ 0`, hence `∫ E = 1/2`.
4. The exact identity `E(x) − E(x − 1) + 1_{(0,1]}(x) = K(x) + W(x)`, with
   `W(x) = xK(x) − (x−1)K(x−1)` (`E_shift`); `𝓕 W = 0` off `[−1, 1]` because
   `W = (−2πi)⁻¹ 𝓕 Ψ_W` for `Ψ_W(t) = sgn(t)(1 − e(t)) 1_{[−1,1]}(t)` (`fourier_PsiW`,
   `fourier_W_eq_zero`).  Taking Fourier transforms at `|α| > 1`, `α ∉ ℤ` gives `fourier_E`.
5. For `L > 0`, `S_L(x) = (B(x) + B(L − x))/2 = E(x) + E(L − x) + 1_{(0,L)}(x)` (`SL_eq`).  It is
   continuous, `≥ 0`, `≥ 1` on `[0, L]`, `≤ (2 + 5(1 + L²))/(1 + x²)`, `∫ S_L = L + 1`, and
   `𝓕 S_L(α) = 0` for `|α| > 1` (non-integer `α` from step 4, integer `α` by continuity of
   `𝓕 S_L`).
6. `ψ(t) = S_{Nδ}(δt)`.

## Deviations
None from `Hyp.SelbergMajorant`.  As in that `Prop`, the lemma is for the interval `[0, N]`
(`M = 0`) and only continuity of `ψ` is proved (the function constructed is in fact the
restriction of an entire function, which is not needed and not proved).

## Consequence for the library
`Hyp.SelbergMajorant` no longer needs to be a hypothesis: every theorem of `ConstantMain`
(`kernel` via `SelbergProps`, `dual_large_sieve`, `large_sieve`, `prop_const_explicit`,
`prop_const_asymp`, `thm_constant_R`, `thm_constant_s`, `thm_constant_dual`, `cor_cuspconst`,
`cor_cuspconst_one_over_N`, `rem_const_range`, `best_constant_le`) can be applied to
`PaperA.SelbergMajorant.selbergMajorant`, with the constant `N + δ⁻¹` unchanged.  (This module
only imports `PaperA.Hypotheses`; wiring it into `ConstantMain`/`Final` and the root module
`PaperA.lean` is left to the integrator.)

## References
* [Va85] J. D. Vaaler, *Some extremal functions in Fourier analysis*, Bull. AMS 12 (1985).
* [Ra24], [Ra26]: see `Hypotheses.lean`.
-/

namespace PaperA
namespace SelbergMajorant

open Filter Topology MeasureTheory Real
open scoped FourierTransform

noncomputable section

/-- The Fejér kernel `K(x) = (sin πx / πx)²`. -/
def K (x : ℝ) : ℝ := Real.sinc (π * x) ^ 2

lemma K_nonneg (x : ℝ) : 0 ≤ K x := sq_nonneg _

lemma K_le_one (x : ℝ) : K x ≤ 1 := by
  unfold K
  rw [sq_le_one_iff_abs_le_one]
  exact Real.abs_sinc_le_one _

@[simp] lemma K_zero : K 0 = 1 := by simp [K]

lemma K_neg (x : ℝ) : K (-x) = K x := by
  unfold K; rw [mul_neg, Real.sinc_neg]

lemma continuous_K : Continuous K := by
  unfold K
  exact (Real.continuous_sinc.comp (continuous_const.mul continuous_id)).pow 2

lemma K_of_ne {x : ℝ} (hx : x ≠ 0) : K x = sin (π * x) ^ 2 / (π * x) ^ 2 := by
  unfold K; rw [Real.sinc_of_ne_zero (mul_ne_zero pi_ne_zero hx), div_pow]

lemma K_add_nat (x : ℝ) (m : ℕ) (h : x + m ≠ 0) :
    K (x + m) = sin (π * x) ^ 2 / (π * (x + m)) ^ 2 := by
  have hs : sin (π * (x + m)) ^ 2 = sin (π * x) ^ 2 := by
    rw [mul_add, mul_comm π (m : ℝ), Real.sin_add_nat_mul_pi, mul_pow]
    have : ((-1 : ℝ) ^ m) ^ 2 = 1 := by
      rw [← pow_mul, pow_mul', neg_one_sq, one_pow]
    rw [this, one_mul]
  rw [K_of_ne h, hs]

lemma K_le_inv_sq {x : ℝ} (hx : x ≠ 0) : K x ≤ 1 / x ^ 2 := by
  rw [K_of_ne hx]
  have hx2 : 0 < x ^ 2 := by positivity
  have hpi : 1 ≤ π ^ 2 := by nlinarith [Real.pi_gt_three]
  rw [div_le_div_iff₀ (by positivity) hx2, one_mul, mul_pow]
  have := Real.sin_sq_le_one (π * x)
  nlinarith

lemma K_le_bound (x : ℝ) : K x ≤ 2 / (1 + x ^ 2) := by
  rcases le_or_gt (x ^ 2) 1 with h | h
  · calc K x ≤ 1 := K_le_one x
      _ ≤ 2 / (1 + x ^ 2) := by rw [le_div_iff₀ (by positivity)]; linarith
  · have hx : x ≠ 0 := by rintro rfl; norm_num at h
    calc K x ≤ 1 / x ^ 2 := K_le_inv_sq hx
      _ ≤ 2 / (1 + x ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith

lemma integrable_K : Integrable K := by
  refine Integrable.mono' ((integrable_inv_one_add_sq).const_mul 2)
    continuous_K.aestronglyMeasurable (ae_of_all _ (fun x => ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (K_nonneg x)]
  exact (K_le_bound x).trans (le_of_eq (by ring))

/-- Uniform bound for the shifted kernel. -/
lemma K_shift_le {x R : ℝ} (hR : 0 ≤ R) (hx : -R ≤ x) {m : ℝ} (hm : 0 < m) :
    K (x + m) ≤ (4 + 4 * R ^ 2) / m ^ 2 := by
  rcases le_or_gt (2 * R) m with h | h
  · have hxm : m / 2 ≤ x + m := by linarith
    have hxm0 : 0 < x + m := by linarith
    calc K (x + m) ≤ 1 / (x + m) ^ 2 := K_le_inv_sq hxm0.ne'
      _ ≤ 4 / m ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      _ ≤ (4 + 4 * R ^ 2) / m ^ 2 := by
        apply div_le_div_of_nonneg_right _ (by positivity); nlinarith
  · calc K (x + m) ≤ 1 := K_le_one _
      _ ≤ (4 + 4 * R ^ 2) / m ^ 2 := by
        rw [le_div_iff₀ (by positivity)]; nlinarith

lemma summable_inv_succ_sq : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
  have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  simpa using this

/-- `T₊(x) = ∑_{n ≥ 1} K(x + n)`. -/
def Tp (x : ℝ) : ℝ := ∑' n : ℕ, K (x + ((n : ℝ) + 1))

lemma summable_Tp_of {x R : ℝ} (hR : 0 ≤ R) (hx : -R ≤ x) :
    Summable (fun n : ℕ => K (x + ((n : ℝ) + 1))) := by
  refine Summable.of_nonneg_of_le (fun n => K_nonneg _) (fun _ => K_shift_le hR hx (by positivity))
    ?_
  exact (summable_inv_succ_sq.mul_left (4 + 4 * R ^ 2)).congr (fun n => by rw [mul_one_div])

lemma summable_Tp (x : ℝ) : Summable (fun n : ℕ => K (x + ((n : ℝ) + 1))) :=
  summable_Tp_of (abs_nonneg x) (neg_abs_le x)

lemma Tp_nonneg (x : ℝ) : 0 ≤ Tp x := tsum_nonneg (fun _ => K_nonneg _)

lemma continuous_Tp : Continuous Tp := by
  rw [continuous_iff_continuousAt]
  intro x₀
  set R := |x₀| + 1
  have hR : 0 ≤ R := by positivity
  have hon : ContinuousOn Tp (Set.Ioi (-R)) := by
    unfold Tp
    refine continuousOn_tsum (u := fun n : ℕ => (4 + 4 * R ^ 2) / ((n : ℝ) + 1) ^ 2)
      (fun n => (continuous_K.comp (continuous_id.add continuous_const)).continuousOn) ?_ ?_
    · exact (summable_inv_succ_sq.mul_left (4 + 4 * R ^ 2)).congr (fun n => by rw [mul_one_div])
    · intro n x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (K_nonneg _)]
      exact K_shift_le hR (le_of_lt hx) (by positivity)
  apply hon.continuousAt
  apply Ioi_mem_nhds
  have := neg_abs_le x₀
  linarith

lemma Tp_sub_one (x : ℝ) : Tp (x - 1) = K x + Tp x := by
  unfold Tp
  rw [(summable_Tp (x - 1)).tsum_eq_zero_add]
  congr 1
  · congr 1; push_cast; ring
  · congr 1; ext n; congr 1; push_cast; ring

/-! ### Fourier transform: explicit form -/

/-- The character `v ↦ e(-vα)` used by Mathlib's Fourier transform. -/
def ec (α v : ℝ) : ℂ := Complex.exp (↑(-2 * π * v * α) * Complex.I)

lemma ec_eq (α v : ℝ) : ec α v = Complex.exp ((↑(-2 * π * α) * Complex.I) * v) := by
  unfold ec; congr 1; push_cast; ring

lemma norm_ec (α v : ℝ) : ‖ec α v‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma continuous_ec (α : ℝ) : Continuous (ec α) := by unfold ec; fun_prop

lemma integrable_ec_mul {f : ℝ → ℂ} (hf : Integrable f) (α : ℝ) :
    Integrable (fun v => ec α v * f v) :=
  hf.bdd_mul (continuous_ec α).aestronglyMeasurable (ae_of_all _ (fun v => (norm_ec α v).le))

lemma fourier_eq_ec (f : ℝ → ℂ) (α : ℝ) : 𝓕 f α = ∫ v, ec α v * f v := by
  rw [Real.fourier_real_eq_integral_exp_smul]; rfl

/-- `e^c + e^{-c} - 2 = c² K(y)` for `c = -2πiy`. -/
lemma key_trig (y : ℝ) :
    Complex.exp (↑(-2 * π * y) * Complex.I) + Complex.exp (-(↑(-2 * π * y) * Complex.I)) - 2
      = (↑(-2 * π * y) * Complex.I) ^ 2 * (K y : ℂ) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp; norm_num
  set z : ℂ := ((π * y : ℝ) : ℂ) with hz
  have hz0 : z ≠ 0 := by simp [hz, pi_ne_zero, hy]
  have hc : (↑(-2 * π * y) * Complex.I : ℂ) = -2 * (z * Complex.I) := by
    rw [hz]; push_cast; ring
  set u := Complex.exp (z * Complex.I) with hu
  have hu0 : u ≠ 0 := Complex.exp_ne_zero _
  have e1 : Complex.exp (-2 * (z * Complex.I)) = (u⁻¹) ^ 2 := by
    rw [hu, ← Complex.exp_neg, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have e2 : Complex.exp (-(-2 * (z * Complex.I))) = u ^ 2 := by
    rw [hu, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hsin : u⁻¹ - u = -2 * Complex.I * Complex.sin z := by
    have h2 := Complex.two_sin z
    have h3 : Complex.exp (-z * Complex.I) = u⁻¹ := by
      rw [hu, ← Complex.exp_neg]; congr 1; ring
    rw [h3, ← hu] at h2
    have h4 : (u⁻¹ - u) = (u⁻¹ - u) * Complex.I * (-Complex.I) := by
      rw [mul_assoc, show Complex.I * -Complex.I = 1 by rw [mul_neg, Complex.I_mul_I, neg_neg],
        mul_one]
    rw [h4, ← h2]; ring
  have hK : (K y : ℂ) = Complex.sin z ^ 2 / z ^ 2 := by
    rw [K_of_ne hy, hz]; push_cast; ring
  rw [hc, e1, e2, hK]
  have h5 : (u⁻¹) ^ 2 + u ^ 2 - 2 = (u⁻¹ - u) ^ 2 := by field_simp; ring
  rw [h5, hsin]
  field_simp

/-- Integral of `e^{cv}(p + qv)`. -/
lemma integral_exp_mul_linear {c : ℂ} (hc : c ≠ 0) (p q : ℂ) (a b : ℝ) :
    ∫ v in a..b, Complex.exp (c * v) * (p + q * v) =
      Complex.exp (c * b) * ((p + q * b) / c - q / c ^ 2) -
      Complex.exp (c * a) * ((p + q * a) / c - q / c ^ 2) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun v : ℝ => Complex.exp (c * v) * ((p + q * v) / c - q / c ^ 2))
      (Complex.exp (c * x) * (p + q * x)) x := by
    intro x
    have h1 : HasDerivAt (fun v : ℝ => Complex.exp (c * v)) (Complex.exp (c * x) * c) x := by
      have := ((Complex.hasDerivAt_exp (c * x)).comp (x : ℂ)
        ((hasDerivAt_id (x : ℂ)).const_mul c)).comp_ofReal
      simpa using this
    have h2 : HasDerivAt (fun v : ℝ => (p + q * (v : ℂ)) / c - q / c ^ 2) (q / c) x := by
      have := ((((hasDerivAt_id (x : ℂ)).const_mul q).const_add p).div_const c).sub_const
        (q / c ^ 2)
      simpa using this.comp_ofReal
    convert h1.mul h2 using 1
    field_simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (by apply Continuous.intervalIntegrable; fun_prop)]

/-! ### Fourier inversion, the triangle function, and `𝓕 K` -/

lemma ae_ne_pt (a : ℝ) : ∀ᵐ y : ℝ ∂volume, y ≠ a := by
  rw [ae_iff]; simp

/-- If `𝓕 Φ = g` a.e., then `𝓕 g α = Φ(-α)` at continuity points (Fourier inversion). -/
lemma fourier_of_fourier {Φ g : ℝ → ℂ} (hΦ : Integrable Φ) (hg : Integrable g)
    (h : 𝓕 Φ =ᵐ[volume] g) (α : ℝ) (hc : ContinuousAt Φ (-α)) : 𝓕 g α = Φ (-α) := by
  have h1 : Integrable (𝓕 Φ) := hg.congr h.symm
  rw [← fourier_congr_ae h α]
  have := hΦ.fourierInv_fourier_eq h1 hc
  rw [fourierInv_eq_fourier_neg, neg_neg] at this
  exact this

lemma integral_ec_indicator {f : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (y : ℝ) :
    ∫ v, ec y v * Set.indicator (Set.Ioc a b) f v =
      ∫ v in a..b, Complex.exp ((↑(-2 * π * y) * Complex.I) * v) * f v := by
  have : (fun v => ec y v * Set.indicator (Set.Ioc a b) f v) =
      Set.indicator (Set.Ioc a b) (fun v => ec y v * f v) := by
    ext v; by_cases h : v ∈ Set.Ioc a b <;> simp [h]
  rw [this, integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le hab]
  simp_rw [ec_eq]

lemma integrable_indicator_Ioc {F : Type*} [NormedAddCommGroup F] {f : ℝ → F} (hf : Continuous f)
    (a b : ℝ) :
    Integrable (Set.indicator (Set.Ioc a b) f) :=
  ((hf.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc

/-- The triangle function `Λ(t) = max(0, 1 - |t|)`. -/
def Lam (t : ℝ) : ℂ := ((max 0 (1 - |t|) : ℝ) : ℂ)

lemma continuous_Lam : Continuous Lam := by
  unfold Lam; fun_prop

lemma Lam_eq (t : ℝ) : Lam t = Set.indicator (Set.Ioc 0 1) (fun v : ℝ => (1 : ℂ) + (-1) * v) t
    + Set.indicator (Set.Ioc (-1) 0) (fun v : ℝ => (1 : ℂ) + 1 * v) t := by
  unfold Lam
  by_cases h1 : t ∈ Set.Ioc 0 1
  · have h2 : t ∉ Set.Ioc (-1) 0 := fun h => by
      simp only [Set.mem_Ioc] at h1 h; linarith [h1.1, h.2]
    rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2]
    simp only [Set.mem_Ioc] at h1
    rw [abs_of_pos h1.1, max_eq_right (by linarith)]; push_cast; ring
  · by_cases h2 : t ∈ Set.Ioc (-1) 0
    · rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2]
      simp only [Set.mem_Ioc] at h2
      rw [abs_of_nonpos h2.2, max_eq_right (by linarith)]; push_cast; ring
    · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
      simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at h1 h2
      have : 1 ≤ |t| := by
        rcases h1 with h | h <;> rcases h2 with h' | h'
        · rw [abs_of_nonpos h]; linarith
        · linarith
        · rw [abs_of_pos (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      rw [max_eq_left (by linarith)]; simp

lemma integrable_Lam : Integrable Lam := by
  have : Lam = fun t => Set.indicator (Set.Ioc 0 1) (fun v : ℝ => (1 : ℂ) + (-1) * v) t
      + Set.indicator (Set.Ioc (-1) 0) (fun v : ℝ => (1 : ℂ) + 1 * v) t := funext Lam_eq
  rw [this]
  exact (integrable_indicator_Ioc (by fun_prop) _ _).add (integrable_indicator_Ioc (by fun_prop) _ _)

lemma fourier_Lam {y : ℝ} (hy : y ≠ 0) : 𝓕 Lam y = (K y : ℂ) := by
  set c : ℂ := ↑(-2 * π * y) * Complex.I with hcdef
  have hc : c ≠ 0 := by
    rw [hcdef]; apply mul_ne_zero _ Complex.I_ne_zero
    exact_mod_cast (by
      have : (-2 * π * y) ≠ 0 := by
        apply mul_ne_zero (mul_ne_zero (by norm_num) pi_ne_zero) hy
      exact this)
  rw [fourier_eq_ec]
  simp_rw [Lam_eq, mul_add]
  rw [integral_add (integrable_ec_mul (integrable_indicator_Ioc (by fun_prop) _ _) y)
    (integrable_ec_mul (integrable_indicator_Ioc (by fun_prop) _ _) y)]
  rw [integral_ec_indicator zero_le_one, integral_ec_indicator (by norm_num : (-1 : ℝ) ≤ 0)]
  rw [← hcdef, integral_exp_mul_linear hc, integral_exp_mul_linear hc]
  have hk := key_trig y
  rw [← hcdef] at hk
  have hK : (K y : ℂ) = (Complex.exp c + Complex.exp (-c) - 2) / c ^ 2 := by
    rw [hk]; field_simp
  rw [hK]
  push_cast
  simp only [mul_one, mul_zero, Complex.exp_zero, mul_neg]
  field_simp
  ring

lemma integrable_Kc : Integrable (fun x => (K x : ℂ)) := integrable_K.ofReal

/-- `𝓕 K = Λ`. -/
lemma fourier_K (α : ℝ) : 𝓕 (fun x => (K x : ℂ)) α = Lam α := by
  have h : 𝓕 Lam =ᵐ[volume] (fun x => (K x : ℂ)) := by
    filter_upwards [ae_ne_pt 0] with y hy
    exact fourier_Lam hy
  rw [fourier_of_fourier integrable_Lam integrable_Kc h α continuous_Lam.continuousAt]
  unfold Lam; rw [abs_neg]

lemma fourier_K_eq_zero {α : ℝ} (hα : 1 ≤ |α|) : 𝓕 (fun x => (K x : ℂ)) α = 0 := by
  rw [fourier_K]; unfold Lam; rw [max_eq_left (by linarith)]; simp

lemma integral_K : ∫ x, K x = 1 := by
  have h := fourier_K 0
  rw [fourier_eq_ec] at h
  simp only [ec, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, Lam,
    abs_zero, sub_zero] at h
  rw [integral_complex_ofReal] at h
  have : max (0 : ℝ) 1 = 1 := max_eq_right zero_le_one
  rw [this] at h
  exact_mod_cast h

/-! ### Poisson summation: `∑_{n ∈ ℤ} K(x + n) = 1` -/

lemma isBigO_of_bound {g : ℝ → ℂ} (C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ t, ‖g t‖ ≤ C / (1 + t ^ 2)) :
    g =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2 : ℝ))) := by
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
  refine (hC x).trans ?_
  rw [Real.rpow_neg (abs_nonneg _), Real.rpow_two, sq_abs, ← div_eq_mul_inv]
  have hx2 : 0 < x ^ 2 := by
    have : 0 < |x| := lt_of_lt_of_le one_pos hx
    rw [← sq_abs]; positivity
  exact div_le_div_of_nonneg_left hC0 hx2 (by linarith)

lemma isBigO_of_eventually_zero {g : ℝ → ℂ} {r : ℝ} (h : ∀ w, r < |w| → g w = 0) :
    g =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2 : ℝ))) := by
  apply Asymptotics.IsBigO.of_bound 1
  have hmem : {w : ℝ | r < |w|} ∈ cocompact ℝ := by
    rw [mem_cocompact]
    refine ⟨Set.Icc (-r) r, isCompact_Icc, fun x hx => ?_⟩
    simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hx
    show r < |x|
    rcases hx with h | h
    · exact lt_abs.mpr (Or.inr (by linarith))
    · exact lt_abs.mpr (Or.inl (by linarith))
  filter_upwards [hmem] with x hx
  rw [h x hx, norm_zero]; exact mul_nonneg zero_le_one (norm_nonneg _)

lemma tsum_int_K (x : ℝ) : ∑' n : ℤ, K (x + n) = 1 := by
  have hc : Continuous (fun x => (K x : ℂ)) := Complex.continuous_ofReal.comp continuous_K
  have hO : (fun x => (K x : ℂ)) =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2 : ℝ))) :=
    isBigO_of_bound 2 (by norm_num) (fun t => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (K_nonneg t)]; exact K_le_bound t)
  have hFO : 𝓕 (fun x => (K x : ℂ)) =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2 : ℝ))) :=
    isBigO_of_eventually_zero (r := 1) (fun w hw => fourier_K_eq_zero hw.le)
  have key := Real.tsum_eq_tsum_fourier_of_rpow_decay hc (b := 2) (by norm_num) hO hFO x
  have hR : ∑' n : ℤ, 𝓕 (fun x => (K x : ℂ)) n * fourier n (x : UnitAddCircle) = 1 := by
    rw [tsum_eq_single 0]
    · rw [fourier_K, fourier_zero, mul_one]; simp [Lam]
    · intro n hn
      rw [fourier_K_eq_zero, zero_mul]
      have : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
      rw [← Int.cast_abs]
      exact_mod_cast this
  rw [hR, ← Complex.ofReal_tsum] at key
  exact_mod_cast key

/-- Poisson summation for the Fejér kernel: `K(x) + T₊(x) + T₊(-x) = 1`. -/
lemma poisson_K (x : ℝ) : K x + Tp x + Tp (-x) = 1 := by
  have h := tsum_int_K x
  have e1 : (fun n : ℕ => K (x + (((n : ℤ) + 1 : ℤ) : ℝ))) =
      fun n : ℕ => K (x + ((n : ℝ) + 1)) := by
    ext n; push_cast; rfl
  have e2 : (fun n : ℕ => K (x + ((-((n : ℤ) + 1) : ℤ) : ℝ))) =
      fun n : ℕ => K (-x + ((n : ℝ) + 1)) := by
    ext n; rw [← K_neg]; push_cast; ring_nf
  rw [tsum_of_add_one_of_neg_add_one (f := fun n : ℤ => K (x + n))
    (by rw [e1]; exact summable_Tp x)
    (by rw [e2]; exact summable_Tp (-x))] at h
  rw [e1, e2] at h
  unfold Tp
  simpa [add_comm, add_left_comm, add_assoc] using h

lemma Tp_zero : Tp 0 = 0 := by
  have := poisson_K 0
  rw [neg_zero, K_zero] at this
  linarith

/-! ### Telescoping bounds -/

lemma tel_upper {a : ℝ} (ha : 0 < a) : 1 / (a + 1) ^ 2 ≤ 1 / a - 1 / (a + 1) := by
  rw [div_sub_div _ _ ha.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

lemma tel_lower {a : ℝ} (ha : 0 < a) : 1 / a - 1 / (a + 1) ≤ 1 / a ^ 2 := by
  rw [div_sub_div _ _ ha.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- For `x > 0`: `T₊(x) ≤ x K(x)`, i.e. `∑_{n≥1} (x+n)⁻² ≤ x⁻¹`. -/
lemma Tp_le {x : ℝ} (hx : 0 < x) : Tp x ≤ x * K x := by
  unfold Tp
  apply tsum_le_of_sum_range_le (fun n => K_nonneg _)
  intro n
  set s := sin (π * x) ^ 2 / π ^ 2 with hs
  have hs0 : 0 ≤ s := by positivity
  have hterm : ∀ i : ℕ, K (x + ((i : ℝ) + 1)) = s * (1 / (x + ((i : ℝ) + 1)) ^ 2) := by
    intro i
    have := K_add_nat x (i + 1) (by positivity)
    push_cast at this
    rw [this, hs]; field_simp
  have htel : ∀ n : ℕ, ∑ i ∈ Finset.range n, 1 / (x + ((i : ℝ) + 1)) ^ 2 ≤ 1 / x - 1 / (x + n) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hk := tel_upper (a := x + k) (by positivity)
      push_cast
      rw [← add_assoc]
      linarith
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  calc s * ∑ i ∈ Finset.range n, 1 / (x + ((i : ℝ) + 1)) ^ 2
      ≤ s * (1 / x) := by
        apply mul_le_mul_of_nonneg_left _ hs0
        have := htel n
        have : 0 ≤ 1 / (x + n) := by positivity
        linarith
    _ = x * K x := by rw [K_of_ne hx.ne', hs]; field_simp

/-- For `y > 0`: `y K(y) ≤ ∑_{n ≥ 0} K(y + n)`, i.e. `y⁻¹ ≤ ∑_{n≥0} (y+n)⁻²`. -/
lemma Tp_ge {y : ℝ} (hy : 0 < y) : y * K y ≤ K y + Tp y := by
  have hsum : Summable (fun n : ℕ => K (y + n)) := by
    rw [← summable_nat_add_iff 1]
    convert summable_Tp y using 2 with n
    push_cast; ring_nf
  have hsplit : K y + Tp y = ∑' n : ℕ, K (y + n) := by
    rw [hsum.tsum_eq_zero_add]; unfold Tp
    congr 1
    · simp
    · congr 1; ext n; push_cast; ring_nf
  rw [hsplit]
  set s := sin (π * y) ^ 2 / π ^ 2 with hs
  have hs0 : 0 ≤ s := by positivity
  have hterm : ∀ i : ℕ, K (y + i) = s * (1 / (y + i) ^ 2) := by
    intro i
    rw [K_add_nat y i (by positivity), hs]; field_simp
  have htel : ∀ n : ℕ, 1 / y - 1 / (y + n) ≤ ∑ i ∈ Finset.range n, 1 / (y + i) ^ 2 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hk := tel_lower (a := y + k) (by positivity)
      push_cast
      rw [← add_assoc]
      linarith
  have hpart : ∀ n : ℕ, s * (1 / y - 1 / (y + n)) ≤ ∑' n : ℕ, K (y + n) := by
    intro n
    calc s * (1 / y - 1 / (y + n)) ≤ s * ∑ i ∈ Finset.range n, 1 / (y + i) ^ 2 :=
          mul_le_mul_of_nonneg_left (htel n) hs0
      _ = ∑ i ∈ Finset.range n, K (y + i) := by rw [Finset.mul_sum]; simp [hterm]
      _ ≤ ∑' n : ℕ, K (y + n) := Summable.sum_le_tsum _ (fun i _ => K_nonneg _) hsum
  have hlim : Tendsto (fun n : ℕ => s * (1 / y - 1 / (y + n))) atTop (𝓝 (s * (1 / y - 0))) := by
    have h1 : Tendsto (fun n : ℕ => 1 / (y + (n : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
    exact (tendsto_const_nhds.sub h1).const_mul s
  have := le_of_tendsto' hlim hpart
  calc y * K y = s * (1 / y - 0) := by rw [sub_zero, K_of_ne hy.ne', hs]; field_simp
    _ ≤ _ := this

/-! ### Beurling's function `B` and `E = (B − sgn)/2` -/

/-- Beurling's function `B(x) = 1 + 2xK(x) − 2∑_{n≥1} K(x+n)`. -/
def B (x : ℝ) : ℝ := 1 + 2 * (x * K x) - 2 * Tp x

lemma continuous_B : Continuous B := by
  unfold B
  exact (continuous_const.add (continuous_const.mul (continuous_id.mul continuous_K))).sub
    (continuous_const.mul continuous_Tp)

/-- `E(x) = (B(x) − sgn x)/2`, with the convention `sgn 0 = −1`. -/
def E (x : ℝ) : ℝ := x * K x - Tp x + Set.indicator (Set.Iic 0) 1 x

lemma E_pos {x : ℝ} (hx : 0 < x) : E x = x * K x - Tp x := by
  unfold E
  rw [Set.indicator_of_notMem (by simp only [Set.mem_Iic, not_le]; exact hx), add_zero]

lemma E_nonpos {x : ℝ} (hx : x ≤ 0) : E x = x * K x - Tp x + 1 := by
  unfold E
  rw [Set.indicator_of_mem (by simpa using hx)]; rfl

lemma B_eq (x : ℝ) : B x = 1 + 2 * E x - 2 * Set.indicator (Set.Iic 0) 1 x := by
  unfold B E; ring

lemma E_neg_add {x : ℝ} (hx : 0 < x) : E x + E (-x) = K x := by
  rw [E_pos hx, E_nonpos (by linarith), K_neg]
  have := poisson_K x
  linarith

lemma E_add_neg {x : ℝ} (hx : x ≠ 0) : E x + E (-x) = K x := by
  rcases lt_or_gt_of_ne hx with h | h
  · have := E_neg_add (x := -x) (by linarith)
    rw [neg_neg, K_neg] at this
    linarith
  · exact E_neg_add h

lemma E_zero : E 0 = 1 := by
  rw [E_nonpos le_rfl, Tp_zero]; simp

lemma E_nonneg (x : ℝ) : 0 ≤ E x := by
  rcases lt_or_ge 0 x with h | h
  · rw [E_pos h]; linarith [Tp_le h]
  · rcases eq_or_lt_of_le h with h0 | h0
    · rw [h0, E_zero]; norm_num
    · rw [E_nonpos h]
      have hp := poisson_K x
      have hg := Tp_ge (y := -x) (by linarith)
      rw [K_neg] at hg
      have : -x * K x = -(x * K x) := by ring
      linarith

lemma E_le_K (x : ℝ) : E x ≤ K x := by
  rcases eq_or_ne x 0 with h | h
  · rw [h, E_zero, K_zero]
  · have := E_add_neg h
    have := E_nonneg (-x)
    linarith

lemma measurable_E : Measurable E := by
  unfold E
  exact ((continuous_id.mul continuous_K).sub continuous_Tp).measurable.add
    (measurable_one.indicator measurableSet_Iic)

lemma integrable_E : Integrable E :=
  Integrable.mono' integrable_K measurable_E.aestronglyMeasurable (ae_of_all _ (fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (E_nonneg x)]; exact E_le_K x))

lemma integral_E : ∫ x, E x = 1 / 2 := by
  have h1 : ∫ x, (E x + E (-x)) = ∫ x, K x :=
    integral_congr_ae (by filter_upwards [ae_ne_pt 0] with x hx; exact E_add_neg hx)
  rw [integral_add integrable_E integrable_E.comp_neg, integral_neg_eq_self, integral_K] at h1
  linarith

/-- `W(x) = xK(x) − (x−1)K(x−1) = sin²(πx)/π² · (1/x − 1/(x−1))`. -/
def W (x : ℝ) : ℝ := x * K x - (x - 1) * K (x - 1)

lemma E_shift (x : ℝ) :
    E x - E (x - 1) + Set.indicator (Set.Ioc 0 1) 1 x = K x + W x := by
  unfold E W
  rw [Tp_sub_one]
  by_cases h0 : x ≤ 0
  · have m1 : x ∈ Set.Iic (0 : ℝ) := h0
    have m2 : x - 1 ∈ Set.Iic (0 : ℝ) := by simp only [Set.mem_Iic]; linarith
    have m3 : x ∉ Set.Ioc (0 : ℝ) 1 := by
      simp only [Set.mem_Ioc, not_and, not_le]; intro h; linarith
    rw [Set.indicator_of_mem m1, Set.indicator_of_mem m2, Set.indicator_of_notMem m3]
    simp only [Pi.one_apply]; ring
  · rw [not_le] at h0
    have m1 : x ∉ Set.Iic (0 : ℝ) := by simp only [Set.mem_Iic, not_le]; exact h0
    by_cases h1 : x ≤ 1
    · have m2 : x - 1 ∈ Set.Iic (0 : ℝ) := by simp only [Set.mem_Iic]; linarith
      have m3 : x ∈ Set.Ioc (0 : ℝ) 1 := ⟨h0, h1⟩
      rw [Set.indicator_of_notMem m1, Set.indicator_of_mem m2, Set.indicator_of_mem m3]
      simp only [Pi.one_apply]; ring
    · rw [not_le] at h1
      have m2 : x - 1 ∉ Set.Iic (0 : ℝ) := by simp only [Set.mem_Iic, not_le]; linarith
      have m3 : x ∉ Set.Ioc (0 : ℝ) 1 := by
        simp only [Set.mem_Ioc, not_and, not_le]; intro _; exact h1
      rw [Set.indicator_of_notMem m1, Set.indicator_of_notMem m2, Set.indicator_of_notMem m3]
      ring

lemma integrable_ind (s : Set ℝ) (a b : ℝ) (hs : s = Set.Ioc a b) :
    Integrable (Set.indicator s (1 : ℝ → ℝ)) := by
  subst hs; exact integrable_indicator_Ioc continuous_const a b

lemma integrable_W : Integrable W := by
  have : W = fun x => E x - E (x - 1) + Set.indicator (Set.Ioc 0 1) 1 x - K x := by
    ext x; have := E_shift x; linarith
  rw [this]
  exact ((integrable_E.sub (integrable_E.comp_sub_right 1)).add
    (integrable_ind _ 0 1 rfl)).sub integrable_K

/-! ### `𝓕 W` vanishes off `[-1, 1]` -/

lemma ec_add (α a b : ℝ) : ec α (a + b) = ec α a * ec α b := by
  unfold ec; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma ec_neg (α y : ℝ) : ec α (-y) = ec (-α) y := by
  unfold ec; congr 2; push_cast; ring

lemma ec_one (α : ℝ) : ec α 1 = Complex.exp (↑(-2 * π * α) * Complex.I) := by
  unfold ec; congr 2; push_cast; ring

lemma ec_mul_real (α L : ℝ) : ec α L = Complex.exp ((↑(-2 * π * α) * Complex.I) * L) := ec_eq α L

lemma c_ne_zero {y : ℝ} (hy : y ≠ 0) : (↑(-2 * π * y) * Complex.I : ℂ) ≠ 0 := by
  apply mul_ne_zero _ Complex.I_ne_zero
  have : (-2 * π * y) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) pi_ne_zero) hy
  exact_mod_cast this

/-- `g_W(t) = 1 − e(t)`. -/
def gW (t : ℝ) : ℂ := 1 - Complex.exp (↑(2 * π * t) * Complex.I)

lemma continuous_gW : Continuous gW := by unfold gW; fun_prop

/-- `Ψ_W(t) = sgn(t) (1 − e(t)) 1_{[−1,1]}(t)`; its Fourier transform is `−2πi W`. -/
def PsiW (t : ℝ) : ℂ := Set.indicator (Set.Ioc 0 1) gW t - Set.indicator (Set.Ioc (-1) 0) gW t

lemma integrable_PsiW : Integrable PsiW :=
  (integrable_indicator_Ioc continuous_gW _ _).sub (integrable_indicator_Ioc continuous_gW _ _)

lemma PsiW_eq_zero {t : ℝ} (ht : 1 < |t|) : PsiW t = 0 := by
  unfold PsiW
  have h1 : t ∉ Set.Ioc (0 : ℝ) 1 := by
    rintro ⟨a, b⟩; rw [abs_of_pos a] at ht; linarith
  have h2 : t ∉ Set.Ioc (-1 : ℝ) 0 := by
    rintro ⟨a, b⟩; rw [abs_of_nonpos b] at ht; linarith
  rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, sub_zero]

lemma continuousAt_PsiW {t : ℝ} (ht : 1 < |t|) : ContinuousAt PsiW t := by
  apply (continuousAt_const (y := (0 : ℂ))).congr
  have : {s : ℝ | 1 < |s|} ∈ 𝓝 t := (isOpen_lt continuous_const continuous_abs).mem_nhds ht
  filter_upwards [this] with s hs
  exact (PsiW_eq_zero hs).symm

lemma fourier_PsiW {y : ℝ} (hy0 : y ≠ 0) (hy1 : y ≠ 1) :
    𝓕 PsiW y = (↑(-2 * π) * Complex.I) * (W y : ℂ) := by
  set c : ℂ := ↑(-2 * π * y) * Complex.I with hcdef
  set c' : ℂ := ↑(-2 * π * (y - 1)) * Complex.I with hc'def
  have hc : c ≠ 0 := c_ne_zero hy0
  have hc' : c' ≠ 0 := c_ne_zero (sub_ne_zero.mpr hy1)
  have hmul : ∀ v : ℝ, Complex.exp (c * v) * gW v = Complex.exp (c * v) - Complex.exp (c' * v) := by
    intro v; unfold gW; rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2
    rw [hcdef, hc'def]; push_cast; ring
  rw [fourier_eq_ec]
  unfold PsiW
  simp_rw [mul_sub]
  rw [integral_sub (integrable_ec_mul (integrable_indicator_Ioc continuous_gW _ _) y)
    (integrable_ec_mul (integrable_indicator_Ioc continuous_gW _ _) y)]
  rw [integral_ec_indicator zero_le_one, integral_ec_indicator (by norm_num : (-1 : ℝ) ≤ 0)]
  rw [← hcdef]
  simp_rw [hmul]
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)]
  rw [integral_exp_mul_complex hc, integral_exp_mul_complex hc', integral_exp_mul_complex hc,
    integral_exp_mul_complex hc']
  have hk := key_trig y
  have hk' := key_trig (y - 1)
  rw [← hcdef] at hk
  rw [← hc'def] at hk'
  have eK : (K y : ℂ) = (Complex.exp c + Complex.exp (-c) - 2) / c ^ 2 := by
    rw [hk]; field_simp
  have eK' : (K (y - 1) : ℂ) = (Complex.exp c' + Complex.exp (-c') - 2) / c' ^ 2 := by
    rw [hk']; field_simp
  have hW : (W y : ℂ) = (y : ℂ) * (K y : ℂ) - ((y : ℂ) - 1) * (K (y - 1) : ℂ) := by
    unfold W; push_cast; ring
  have hcy : c = ↑(-2 * π) * Complex.I * y := by rw [hcdef]; push_cast; ring
  have hcy' : c' = ↑(-2 * π) * Complex.I * (y - 1) := by rw [hc'def]; push_cast; ring
  have hy0' : (y : ℂ) ≠ 0 := by exact_mod_cast hy0
  have hy1' : (y : ℂ) - 1 ≠ 0 := by
    intro h; apply hy1; have : (y : ℂ) = 1 := by linear_combination h
    exact_mod_cast this
  have hpi : (↑(-2 * π) : ℂ) ≠ 0 := by
    have : (-2 * π) ≠ 0 := mul_ne_zero (by norm_num) pi_ne_zero
    exact_mod_cast this
  simp only [Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_neg, mul_one, mul_zero,
    mul_neg, Complex.exp_zero]
  rw [hW, eK, eK']
  generalize Complex.exp c = A
  generalize Complex.exp (-c) = A'
  generalize Complex.exp c' = Bc
  generalize Complex.exp (-c') = Bc'
  rw [hcy, hcy']
  field_simp
  ring

lemma fourier_W_eq_zero {α : ℝ} (hα : 1 < |α|) : 𝓕 (fun x => (W x : ℂ)) α = 0 := by
  set κ : ℂ := ↑(-2 * π) * Complex.I with hκdef
  have hκ : κ ≠ 0 := by
    apply mul_ne_zero _ Complex.I_ne_zero
    have : (-2 * π) ≠ 0 := mul_ne_zero (by norm_num) pi_ne_zero
    exact_mod_cast this
  have h : 𝓕 PsiW =ᵐ[volume] (fun x => κ * (W x : ℂ)) := by
    filter_upwards [ae_ne_pt 0, ae_ne_pt 1] with y h0 h1
    exact fourier_PsiW h0 h1
  have hg : Integrable (fun x => κ * (W x : ℂ)) := integrable_W.ofReal.const_mul κ
  have hα' : 1 < |-α| := by rwa [abs_neg]
  have := fourier_of_fourier integrable_PsiW hg h α (continuousAt_PsiW hα')
  rw [PsiW_eq_zero hα'] at this
  rw [fourier_eq_ec] at this ⊢
  have e : ∫ v, ec α v * (κ * (W v : ℂ)) = κ * ∫ v, ec α v * (W v : ℂ) := by
    rw [← integral_const_mul]; congr 1; ext v; ring
  rw [e] at this
  exact (mul_eq_zero.mp this).resolve_left hκ

/-! ### The Fourier transform of `E` off `[-1, 1]` -/

lemma integral_ec_ind_Ioc (α L : ℝ) (hL : 0 ≤ L) (hα : α ≠ 0) :
    ∫ x, ec α x * ((Set.indicator (Set.Ioc 0 L) (1 : ℝ → ℝ) x : ℝ) : ℂ) =
      (Complex.exp ((↑(-2 * π * α) * Complex.I) * L) - 1) / (↑(-2 * π * α) * Complex.I) := by
  have h : ∀ x, ((Set.indicator (Set.Ioc 0 L) (1 : ℝ → ℝ) x : ℝ) : ℂ) =
      Set.indicator (Set.Ioc 0 L) (fun _ => (1 : ℂ)) x := by
    intro x; by_cases hx : x ∈ Set.Ioc 0 L <;> simp [hx]
  simp_rw [h]
  rw [integral_ec_indicator hL]
  simp_rw [mul_one]
  rw [integral_exp_mul_complex (c_ne_zero hα)]
  simp

lemma integral_ec_shift (α : ℝ) (f : ℝ → ℂ) :
    ∫ x, ec α x * f (x - 1) = ec α 1 * ∫ x, ec α x * f x := by
  have h := integral_sub_right_eq_self (μ := volume) (fun y => ec α (y + 1) * f y) 1
  simp only [sub_add_cancel] at h
  rw [h, ← integral_const_mul]
  congr 1; ext y; rw [ec_add]; ring

lemma integral_ec_reflect (α L : ℝ) (f : ℝ → ℂ) :
    ∫ x, ec α x * f (L - x) = ec α L * ∫ x, ec (-α) x * f x := by
  have h := integral_sub_left_eq_self (fun y => ec α (L - y) * f y) (volume : Measure ℝ) L
  simp only [sub_sub_cancel] at h
  rw [h, ← integral_const_mul]
  congr 1; ext y; rw [sub_eq_add_neg, ec_add, ec_neg]; ring

/-- **Key step.** For `|α| > 1` with `α ∉ ℤ`: `Ê(α) = 1/(−2πiα)`, i.e. `𝓕 B = 0` off `[−1, 1]`. -/
lemma fourier_E {α : ℝ} (hα : 1 < |α|) (hint : ∀ m : ℤ, α ≠ m) :
    𝓕 (fun x => (E x : ℂ)) α = 1 / (↑(-2 * π * α) * Complex.I) := by
  have hα0 : α ≠ 0 := by rintro rfl; norm_num at hα
  set c : ℂ := ↑(-2 * π * α) * Complex.I with hcdef
  have hc : c ≠ 0 := c_ne_zero hα0
  have hec : ec α 1 ≠ 1 := by
    rw [ec_one, ← hcdef]
    intro h
    rw [Complex.exp_eq_one_iff] at h
    obtain ⟨n, hn⟩ := h
    apply hint (-n)
    have h2 : ((-2 * π * α : ℝ) : ℂ) = ((2 * π * n : ℝ) : ℂ) := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      rw [← hcdef, hn]; push_cast; ring
    have h3 : (-2 * π * α : ℝ) = 2 * π * n := by exact_mod_cast h2
    have h4 : π * (α + n) = 0 := by linarith
    have h5 : α + n = 0 := (mul_eq_zero.mp h4).resolve_left pi_ne_zero
    push_cast; linarith
  have hI1 : Integrable (fun x => ec α x * (E x : ℂ)) := integrable_ec_mul integrable_E.ofReal α
  have hI2 : Integrable (fun x => ec α x * (E (x - 1) : ℂ)) :=
    integrable_ec_mul (integrable_E.comp_sub_right 1).ofReal α
  have hI3 : Integrable (fun x => ec α x * ((Set.indicator (Set.Ioc 0 1) (1 : ℝ → ℝ) x : ℝ) : ℂ)) :=
    integrable_ec_mul (integrable_ind _ 0 1 rfl).ofReal α
  have hI4 : Integrable (fun x => ec α x * (K x : ℂ)) := integrable_ec_mul integrable_Kc α
  have hI5 : Integrable (fun x => ec α x * (W x : ℂ)) := integrable_ec_mul integrable_W.ofReal α
  have hI12 : Integrable (fun x => ec α x * (E x : ℂ) - ec α x * (E (x - 1) : ℂ)) := hI1.sub hI2
  have key : ∫ x, (ec α x * (E x : ℂ) - ec α x * (E (x - 1) : ℂ) +
      ec α x * ((Set.indicator (Set.Ioc 0 1) (1 : ℝ → ℝ) x : ℝ) : ℂ)) =
      ∫ x, (ec α x * (K x : ℂ) + ec α x * (W x : ℂ)) := by
    congr 1; ext x
    have := E_shift x
    have h' : (E x : ℂ) - (E (x - 1) : ℂ) + ((Set.indicator (Set.Ioc 0 1) (1 : ℝ → ℝ) x : ℝ) : ℂ)
        = (K x : ℂ) + (W x : ℂ) := by exact_mod_cast this
    rw [← mul_sub, ← mul_add, h', mul_add]
  rw [integral_add hI12 hI3, integral_sub hI1 hI2, integral_add hI4 hI5] at key
  rw [integral_ec_shift α (fun x => (E x : ℂ))] at key
  rw [integral_ec_ind_Ioc α 1 zero_le_one hα0] at key
  have hK0 : ∫ x, ec α x * (K x : ℂ) = 0 := by
    rw [← fourier_K_eq_zero (α := α) hα.le, fourier_eq_ec]
  have hW0 : ∫ x, ec α x * (W x : ℂ) = 0 := by
    rw [← fourier_W_eq_zero hα, fourier_eq_ec]
  rw [hK0, hW0, ec_one, ← hcdef] at key
  rw [fourier_eq_ec]
  set F := ∫ x, ec α x * (E x : ℂ)
  have hec' : Complex.exp c ≠ 1 := by rwa [ec_one, ← hcdef] at hec
  simp only [Complex.ofReal_one, mul_one] at key
  have h1 : (1 - Complex.exp c) * (F - 1 / c) = 0 := by
    rw [show (1 - Complex.exp c) * (F - 1 / c) = F - Complex.exp c * F + (Complex.exp c - 1) / c
      by ring, key]
    ring
  have h2 : 1 - Complex.exp c ≠ 0 := sub_ne_zero.mpr (Ne.symm hec')
  exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left h2)

/-! ### Selberg's majorant of `[0, L]` with `δ = 1` -/

/-- Selberg's majorant `S_L(x) = (B(x) + B(L − x))/2` of `1_{[0,L]}`. -/
def SL (L x : ℝ) : ℝ := (B x + B (L - x)) / 2

lemma continuous_SL (L : ℝ) : Continuous (SL L) := by
  unfold SL
  exact (continuous_B.add (continuous_B.comp (continuous_const.sub continuous_id))).div_const 2

lemma SL_eq {L : ℝ} (hL : 0 < L) (x : ℝ) :
    SL L x = E x + E (L - x) + Set.indicator (Set.Ioo 0 L) 1 x := by
  unfold SL; rw [B_eq, B_eq]
  by_cases h0 : x ≤ 0
  · have m1 : x ∈ Set.Iic (0 : ℝ) := h0
    have m2 : L - x ∉ Set.Iic (0 : ℝ) := by simp only [Set.mem_Iic, not_le]; linarith
    have m3 : x ∉ Set.Ioo (0 : ℝ) L := by
      simp only [Set.mem_Ioo, not_and, not_lt]; intro h; linarith
    rw [Set.indicator_of_mem m1, Set.indicator_of_notMem m2, Set.indicator_of_notMem m3]
    simp only [Pi.one_apply]; ring
  · rw [not_le] at h0
    have m1 : x ∉ Set.Iic (0 : ℝ) := by simp only [Set.mem_Iic, not_le]; exact h0
    by_cases h1 : x < L
    · have m2 : L - x ∉ Set.Iic (0 : ℝ) := by simp only [Set.mem_Iic, not_le]; linarith
      have m3 : x ∈ Set.Ioo (0 : ℝ) L := ⟨h0, h1⟩
      rw [Set.indicator_of_notMem m1, Set.indicator_of_notMem m2, Set.indicator_of_mem m3]
      simp only [Pi.one_apply]; ring
    · rw [not_lt] at h1
      have m2 : L - x ∈ Set.Iic (0 : ℝ) := by simp only [Set.mem_Iic]; linarith
      have m3 : x ∉ Set.Ioo (0 : ℝ) L := by
        simp only [Set.mem_Ioo, not_and, not_lt]; intro _; exact h1
      rw [Set.indicator_of_notMem m1, Set.indicator_of_mem m2, Set.indicator_of_notMem m3]
      simp only [Pi.one_apply]; ring

lemma ind_Ioo_nonneg (L x : ℝ) : 0 ≤ Set.indicator (Set.Ioo 0 L) (1 : ℝ → ℝ) x :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) x

lemma SL_nonneg {L : ℝ} (hL : 0 < L) (x : ℝ) : 0 ≤ SL L x := by
  rw [SL_eq hL]
  have := E_nonneg x
  have := E_nonneg (L - x)
  have := ind_Ioo_nonneg L x
  linarith

lemma SL_ge_one {L : ℝ} (hL : 0 < L) {x : ℝ} (hx : x ∈ Set.Icc 0 L) : 1 ≤ SL L x := by
  rw [SL_eq hL]
  have h1 := E_nonneg x
  have h2 := E_nonneg (L - x)
  have h3 := ind_Ioo_nonneg L x
  rcases eq_or_lt_of_le hx.1 with h | h
  · have : E x = 1 := by rw [← h, E_zero]
    linarith
  · rcases eq_or_lt_of_le hx.2 with h' | h'
    · have : E (L - x) = 1 := by rw [h', sub_self, E_zero]
      linarith
    · rw [Set.indicator_of_mem (show x ∈ Set.Ioo 0 L from ⟨h, h'⟩), Pi.one_apply]; linarith

lemma SL_le {L : ℝ} (hL : 0 < L) (x : ℝ) : SL L x ≤ (2 + 5 * (1 + L ^ 2)) / (1 + x ^ 2) := by
  rw [SL_eq hL]
  have hx2 : 0 < 1 + x ^ 2 := by positivity
  have h1 : E x ≤ 2 / (1 + x ^ 2) := (E_le_K x).trans (K_le_bound x)
  have h2 : E (L - x) ≤ 4 * (1 + L ^ 2) / (1 + x ^ 2) := by
    refine (E_le_K _).trans ((K_le_bound _).trans ?_)
    rw [div_le_div_iff₀ (by positivity) hx2]
    nlinarith [sq_nonneg (L - x), sq_nonneg L, sq_nonneg (L + (L - x)), sq_nonneg (L - (L - x)),
      mul_nonneg (sq_nonneg L) (sq_nonneg (L - x))]
  have h3 : Set.indicator (Set.Ioo 0 L) (1 : ℝ → ℝ) x ≤ (1 + L ^ 2) / (1 + x ^ 2) := by
    by_cases hx : x ∈ Set.Ioo 0 L
    · rw [Set.indicator_of_mem hx, Pi.one_apply, le_div_iff₀ hx2]
      have := hx.1; have := hx.2; nlinarith
    · rw [Set.indicator_of_notMem hx]; positivity
  have : (2 + 5 * (1 + L ^ 2)) / (1 + x ^ 2) =
      2 / (1 + x ^ 2) + 4 * (1 + L ^ 2) / (1 + x ^ 2) + (1 + L ^ 2) / (1 + x ^ 2) := by
    field_simp; ring
  rw [this]; linarith

lemma integrable_ind_Ioo (L : ℝ) : Integrable (Set.indicator (Set.Ioo 0 L) (1 : ℝ → ℝ)) :=
  ((continuous_const.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self).integrable_indicator
    measurableSet_Ioo

lemma integrable_SL {L : ℝ} (hL : 0 < L) : Integrable (SL L) := by
  have : SL L = fun x => E x + E (L - x) + Set.indicator (Set.Ioo 0 L) 1 x := funext (SL_eq hL)
  rw [this]
  exact (integrable_E.add (integrable_E.comp_sub_left L)).add (integrable_ind_Ioo L)

lemma integral_SL {L : ℝ} (hL : 0 < L) : ∫ x, SL L x = L + 1 := by
  simp_rw [SL_eq hL]
  have hA : Integrable (fun x => E x + E (L - x)) := integrable_E.add (integrable_E.comp_sub_left L)
  rw [integral_add hA (integrable_ind_Ioo L), integral_add integrable_E (integrable_E.comp_sub_left L),
    integral_sub_left_eq_self (fun x => E x) volume L, integral_E,
    integral_indicator_one measurableSet_Ioo, Real.volume_real_Ioo_of_le hL.le]
  ring

lemma fourier_SL_of_not_int {L : ℝ} (hL : 0 < L) {α : ℝ} (hα : 1 < |α|) (hint : ∀ m : ℤ, α ≠ m) :
    𝓕 (fun x => (SL L x : ℂ)) α = 0 := by
  have hα0 : α ≠ 0 := by rintro rfl; norm_num at hα
  have hI1 : Integrable (fun x => ec α x * (E x : ℂ)) := integrable_ec_mul integrable_E.ofReal α
  have hI2 : Integrable (fun x => ec α x * (E (L - x) : ℂ)) :=
    integrable_ec_mul (integrable_E.comp_sub_left L).ofReal α
  have hI3 : Integrable (fun x => ec α x * ((Set.indicator (Set.Ioo 0 L) (1 : ℝ → ℝ) x : ℝ) : ℂ)) :=
    integrable_ec_mul (integrable_ind_Ioo L).ofReal α
  have hI12 : Integrable (fun x => ec α x * (E x : ℂ) + ec α x * (E (L - x) : ℂ)) := hI1.add hI2
  rw [fourier_eq_ec]
  have hid : ∀ x, ec α x * (SL L x : ℂ) = ec α x * (E x : ℂ) + ec α x * (E (L - x) : ℂ) +
      ec α x * ((Set.indicator (Set.Ioo 0 L) (1 : ℝ → ℝ) x : ℝ) : ℂ) := by
    intro x; rw [SL_eq hL]; push_cast; ring
  simp_rw [hid]
  rw [integral_add hI12 hI3, integral_add hI1 hI2]
  rw [integral_ec_reflect α L (fun x => (E x : ℂ))]
  have hIoo : ∫ x, ec α x * ((Set.indicator (Set.Ioo 0 L) (1 : ℝ → ℝ) x : ℝ) : ℂ) =
      ∫ x, ec α x * ((Set.indicator (Set.Ioc 0 L) (1 : ℝ → ℝ) x : ℝ) : ℂ) := by
    apply integral_congr_ae
    filter_upwards [ae_ne_pt L] with x hx
    by_cases h : x ∈ Set.Ioo 0 L
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (Set.Ioo_subset_Ioc_self h)]
    · have h' : x ∉ Set.Ioc 0 L := by
        rintro ⟨a, b⟩; exact h ⟨a, lt_of_le_of_ne b hx⟩
      rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h']
  rw [hIoo, integral_ec_ind_Ioc α L hL.le hα0]
  have hF1 : ∫ x, ec α x * (E x : ℂ) = 1 / (↑(-2 * π * α) * Complex.I) := by
    rw [← fourier_eq_ec (fun x => (E x : ℂ)), fourier_E hα hint]
  have hint' : ∀ m : ℤ, -α ≠ m := by
    intro m h; apply hint (-m); push_cast; linarith
  have hF2 : ∫ x, ec (-α) x * (E x : ℂ) = 1 / (↑(-2 * π * -α) * Complex.I) := by
    rw [← fourier_eq_ec (fun x => (E x : ℂ)), fourier_E (by rwa [abs_neg]) hint']
  rw [hF1, hF2, ec_mul_real]
  set c : ℂ := ↑(-2 * π * α) * Complex.I with hcdef
  have hc : c ≠ 0 := c_ne_zero hα0
  have hneg : (↑(-2 * π * -α) * Complex.I : ℂ) = -c := by rw [hcdef]; push_cast; ring
  rw [hneg]
  field_simp
  ring

lemma fourier_SL {L : ℝ} (hL : 0 < L) {α : ℝ} (hα : 1 < |α|) :
    𝓕 (fun x => (SL L x : ℂ)) α = 0 := by
  by_cases hα' : ∃ m : ℤ, α = m
  · obtain ⟨m, rfl⟩ := hα'
    have hG : Continuous (𝓕 (fun x => (SL L x : ℂ))) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ (integrable_SL hL).ofReal
    have hclosed : IsClosed {x | 𝓕 (fun x => (SL L x : ℂ)) x = 0} :=
      isClosed_eq hG continuous_const
    have ht : Tendsto (fun n : ℕ => (m : ℝ) + 1 / ((n : ℝ) + 2)) atTop (𝓝 (m : ℝ)) := by
      have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
      simpa using h0.const_add (m : ℝ)
    apply hclosed.mem_of_tendsto ht (Eventually.of_forall (fun n => ?_))
    have hm2 : (2 : ℤ) ≤ |m| := by
      have : (1 : ℤ) < |m| := by
        have h := hα; rw [← Int.cast_abs] at h; exact_mod_cast h
      linarith
    have ht0 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have ht1 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by
      apply one_div_le_one_div_of_le (by norm_num); have := n.cast_nonneg (α := ℝ); linarith
    apply fourier_SL_of_not_int hL
    · rcases le_abs'.mp hm2 with h | h
      · have : (m : ℝ) ≤ -2 := by exact_mod_cast h
        rw [abs_of_neg (by linarith)]; linarith
      · have : (2 : ℝ) ≤ m := by exact_mod_cast h
        rw [abs_of_pos (by linarith)]; linarith
    · intro k hk
      have h1 : ((k - m : ℤ) : ℝ) = 1 / ((n : ℝ) + 2) := by push_cast; linarith
      have h2 : (0 : ℝ) < ((k - m : ℤ) : ℝ) := h1 ▸ ht0
      have h3 : ((k - m : ℤ) : ℝ) < 1 := by rw [h1]; linarith
      have h4 : (0 : ℤ) < k - m := by exact_mod_cast h2
      have h5 : k - m < (1 : ℤ) := by exact_mod_cast h3
      omega
  · push Not at hα'
    exact fourier_SL_of_not_int hL hα hα'

/-! ### The main theorem -/

/-- **Selberg's majorant** (`Hyp.SelbergMajorant`), proved: for `N, δ > 0` the function
`ψ(t) = S_{Nδ}(δt) = (B(δt) + B(Nδ − δt))/2`, built from Beurling's function `B`, is continuous,
nonnegative, `≥ 1` on `[0, N]`, `O(1/(1+t²))`, integrable, has `∫ψ = N + δ⁻¹`, and
`ψ̂(α) = 0` for `|α| > δ`. -/
theorem selbergMajorant : Hyp.SelbergMajorant := by
  intro N δ hN hδ
  set L := N * δ with hLdef
  have hL : 0 < L := mul_pos hN hδ
  refine ⟨fun t => SL L (δ * t), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (continuous_SL L).comp (continuous_const.mul continuous_id)
  · intro t; exact SL_nonneg hL _
  · intro t ht
    apply SL_ge_one hL
    exact ⟨mul_nonneg hδ.le ht.1, by rw [hLdef, mul_comm N δ]; exact mul_le_mul_of_nonneg_left ht.2 hδ.le⟩
  · refine ⟨(2 + 5 * (1 + L ^ 2)) * (1 + δ⁻¹ ^ 2), fun t => ?_⟩
    refine (SL_le hL _).trans ?_
    have hC : 0 ≤ 2 + 5 * (1 + L ^ 2) := by positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hδ2 : δ⁻¹ ^ 2 * (δ * t) ^ 2 = t ^ 2 := by field_simp
    have : 1 + t ^ 2 ≤ (1 + δ⁻¹ ^ 2) * (1 + (δ * t) ^ 2) := by
      nlinarith [sq_nonneg (δ * t), sq_nonneg δ⁻¹]
    calc (2 + 5 * (1 + L ^ 2)) * (1 + t ^ 2)
        ≤ (2 + 5 * (1 + L ^ 2)) * ((1 + δ⁻¹ ^ 2) * (1 + (δ * t) ^ 2)) :=
          mul_le_mul_of_nonneg_left this hC
      _ = (2 + 5 * (1 + L ^ 2)) * (1 + δ⁻¹ ^ 2) * (1 + (δ * t) ^ 2) := by ring
  · exact (integrable_SL hL).comp_mul_left' hδ.ne'
  · rw [Measure.integral_comp_mul_left (fun x => SL L x) δ, integral_SL hL,
      abs_of_pos (inv_pos.mpr hδ), smul_eq_mul, hLdef]
    field_simp
  · intro α hα
    rw [fourier_eq_ec]
    have h : ∀ t, ec α t * (SL L (δ * t) : ℂ) =
        (fun y => ec (α / δ) y * (SL L y : ℂ)) (δ * t) := by
      intro t; simp only []; congr 1; unfold ec; congr 2; field_simp
    simp_rw [h]
    rw [Measure.integral_comp_mul_left (fun y => ec (α / δ) y * (SL L y : ℂ)) δ,
      ← fourier_eq_ec (fun y => (SL L y : ℂ)) (α / δ)]
    have : 1 < |α / δ| := by
      rw [abs_div, abs_of_pos hδ, lt_div_iff₀ hδ]; linarith
    rw [fourier_SL hL this, smul_zero]

end

end SelbergMajorant
end PaperA

#print axioms PaperA.SelbergMajorant.selbergMajorant
#print axioms PaperA.SelbergMajorant.fourier_K
#print axioms PaperA.SelbergMajorant.tsum_int_K
#print axioms PaperA.SelbergMajorant.fourier_E
#print axioms PaperA.SelbergMajorant.fourier_SL
