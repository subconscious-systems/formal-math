import PaperA.Hypotheses
import PaperA.Counterexample
import PaperA.OneCusp

/-!
# Paper A — Theorem 1.1, Proposition 1.2, Proposition 1.5(ii) (`Kdep2`)

This module completes the formalization of Section 3 of Paper A (`s3-Kdep.tex`; statements in
`s1-intro.tex` §1.2 and §1.4).  It builds on `Counterexample.lean` (namespace `PaperA.Kdep`) and
`OneCusp.lean`.  All declarations live in `PaperA.Kdep2`.  `eγ` is `Real.exp
Real.eulerMascheroniConstant`; `K = Kdep.Kpar P N = N/(|𝒫*| log N)`;
`A'² = A² K (1 + (Nδ)⁻¹)` is written out in full.

**Hypotheses.**  Literature hypotheses enter only as arguments named `H_…` whose types are
`Prop`s of `PaperA/Hypotheses.lean`: `H_SW : Hyp.SiegelWalfisz`, `H_Mertens : Hyp.MertensThird`,
`H_Ra24 : Hyp.RamareThm24Explicit`, `H_Ra24' : Hyp.RamareThm24Asymptotic`,
`H_BT : Hyp.BrunTitchmarshMV`.  One interface fact proved by `Classical.lean` enters as
`H_Classical_landau : Interface.LandauBound`.  The old hypothesis `H_PNT_AP` of
`Counterexample.lean` is **discharged** from Mathlib (`pnt_ap_Pstar`), so all of `thm:Kdep`
except the Mertens asymptotics is now unconditional.

## Main results

| Lean name | statement | paper label | hypotheses |
|---|---|---|---|
| `pnt_ap_Pstar` | `#𝒫*_N log N φ(M)/N → 1` for fixed `M ≥ 2` (`p ≡ 1 mod M`, `p ∈ [√N, N]`) | `lem:Kdep-coset`(i) | none (Mathlib PNT in APs) |
| `thm_Kdep_main` | for `y ≥ 2`: eventually `M ≤ N`, Ramaré setting, `M` one-cusps `1/N`-spaced; `K/φ(M) → 1`; `∀ ε, eventually ℛ/K ≥ (1−ε) M/φ(M)` | `thm:Kdep`, `lem:Kdep-coset`, `eq:intro-Kdep` (inequality) | none |
| `primorial_ratio_eq_prod` | `M_y/φ(M_y) = ∏_{p≤y} p/(p−1)` | `eq:intro-Kdep`, `lem:Kdep-numerics` | none |
| `primorial_ratio_mertens` | `(M_y/φ(M_y))/log y → e^γ` | `eq:intro-Kdep` (asymptotic) | `H_Mertens` |
| `ratio_primorial_mono` | `y ↦ M_y/φ(M_y)` monotone | `lem:Kdep-numerics` | none |
| `exists_unbounded` | `∀ B N₁, ∃ N ≥ N₁, 𝒫*, X` (1-cusps, `1/N`-spaced) with `#X > B K`, `#X > B` | core of `thm:Kdep`(a)–(c) | none |
| `thm_Kdep_a` | `∀ A ≥ 1, N₁, B, ∃ N ≥ N₁, 𝒫*, X` (`A`-cusps) with `#X/K > B` | `thm:Kdep`(a) | none |
| `no_uniform_bound` | `¬ UniformCuspBound F` for every `F` | `thm:Kdep`(a) | none |
| `not_ramareExplicit19`, `not_ramareExplicit20` | `19 A²K log(2A)` (`y = 1583`) and `20 A²K log(2A)` (`y = 2351`) fail | `thm:Kdep`(b) | none |
| `not_ramareExplicit_of_ratio` | constant `C ≥ 0` fails if `M_y/φ(M_y) > C log 2`, `y ≥ 2` | `thm:Kdep`(b) | none |
| `not_ramareAsymptoticAtOne`, `not_ramareAsymptoticAtOne_of_ratio` | `(4e^γ+o(1))A²K log(2A)`, `o(1) → 0` as `N → ∞`, fails at `A = 1` (`y = 13`; any `y` with `M_y/φ(M_y) > 4e^γ log 2`) | `thm:Kdep`(b), first reading | none |
| `RamareAsymptoticSecondReading`, `not_ramareAsymptoticSecondReading` | fails also if `o(1) = ε(N, A, #X)` → 0 only when all three → ∞ | `thm:Kdep`(b), second reading | none |
| `card_le_of_wellSpaced` | a `δ`-spaced subset of `ℝ/ℤ` has `≤ max(1, 1/δ)` points | `subsec:prelim-notation` | none |
| `Dmax`, `le_Dmax`, `exists_card_eq_Dmax`, `Dmax_le`, `Dmax_mono` | `D(𝒫*, A)` is a well-defined, attained maximum, `≤ N`, monotone in `A` | `thm:Kdep`(c) | none |
| `not_ramareThm17Upper`, `not_ramareThm17Integral` | both upper bounds of [Ra26, Thm 1.7] fail for every `C₂`, `N₀` | `thm:Kdep`(c) | none |
| `not_RaICTS_Thm92`, `not_RaICTS_ThmD` | [RaICTS] Thms 9.2 and D fail | `thm:Kdep`(c) | none |
| `not_Ra24AttributedBound` | `O(A²K log A)` (`A ≥ 2`) fails for every `C`, `N₀` | `thm:Kdep`(c) | none |
| `ra24_corrected` | an LS inequality with constant `280` gives `R ≤ 280A'² log(2R)`, `R < 443 A'² log(560A'²)` | `thm:Kdep`(c), last paragraph | the LS inequality for the data (`hLS`) |
| `ratio_primorial_11`, `ratio_11_lt`, `ratio_13_gt`, `ratio_primorial_13_bounds` | `M₁₁/φ = 4.8125 < 4e^γ log 2 < M₁₃/φ ∈ (5.21354, 5.21355)` | `lem:Kdep-numerics`(i) | none |
| `four_exp_gamma_log_two_bounds`, `four_exp_gamma_log_two_sharp` | `4.928 < 4e^γ log 2 < 4.95` (Mathlib's γ-bounds); `4.93818 < 4e^γ log 2 < 4.93819` (sharper sequences) | `lem:Kdep-numerics`(i) | none |
| `log_two_mul_bounds` | `19 log 2 ∈ (13.16979, 13.16980)`, `20 log 2 ∈ (13.86294, 13.86295)` | `lem:Kdep-numerics`(ii),(iii) | none |
| `ratio_primorial_1583_bounds`, `…_1579_bounds`, `…_2351_bounds`, `…_2347_bounds` | five-decimal enclosures `13.17603…`, `13.16770…`, `13.86402…`, `13.85813…` | `lem:Kdep-numerics`(ii),(iii) | none |
| `ratio_primorial_1579_lt`, `ratio_primorial_2347_lt` | `M₁₅₇₉/φ < 19 log 2`, `M₂₃₄₇/φ < 20 log 2` | `lem:Kdep-numerics`(ii),(iii) | none |
| `least_y_13`, `least_y_1583`, `least_y_2351` | minimality of `y = 13, 1583, 2351` | `lem:Kdep-numerics`, last sentence | none |
| `prop_corrected` | `R ≤ 19 A'² log(2R)` and `R < 30.07 A'² log(38A'²)` (`N ≥ 10⁴`, incl. `X = ∅`) | `prop:corrected`, `eq:intro-corrected` | `H_Ra24` |
| `prop_corrected_one_over_N` | `δ = 1/N`: `R < 60.14 A²K log(76A²K)` | `rem:Kdep-lemma81` | `H_Ra24` |
| `prop_corrected_asymp` | `R ≤ (4e^γ+ε) A'² log(A'²)` for `N ≥ N₁(ε)`, `A'² ≥ T(ε)` | `prop:corrected`, asymptotic part | `H_Ra24`, `H_Ra24'` |
| `gcdDiff_modEq`, `gcdDiff_coprime`, `gcdDiff_lt`, `gcdDiff_lt_K` | `p ≡ p₀ (mod g)`, `(p₀, g) = 1`, `g < 2N/#𝒫*`, `g < 2K log N` | `lem:Kdep-gcd` | none |
| `prop_Aone_ii_upper` | `ℛ(𝒫*,1) ≤ (e^γ+ε) K log log K` for `K₀(ε) ≤ K ≤ (log N)^C`, `#𝒫* ≥ N/(K log N)` | `prop:Aone`(ii), upper bound | `H_SW`, `H_Mertens`, `H_Classical_landau` |
| `prop_Aone_ii_lower` | some `𝒫*` with `#𝒫* ≥ N/(K log N)` has `ℛ(𝒫*,1) ≥ (e^γ−ε) K log log K` | `prop:Aone`(ii), lower bound | `H_SW`, `H_Mertens` |
| `rem_Kdep_BT` | `ℛ(𝒫*,1) ≤ (2/η+ε) e^γ K log log K` for `K₀ ≤ K ≤ N^{1−η}` | `rem:Kdep-BT` (stretch) | `H_BT`, `H_Classical_landau` |
| `rem_Kdep_measure`, `rem_Kdep_measure_family` | `meas 𝒞(𝒫*, 2) ≥ M/(2πN)` (measure on the fundamental domain `(0, 1]`) | `rem:Kdep-measure` (stretch) | none |
| `rem_Kdep_pigeonhole` | most populous reduced class mod `M`: Ramaré setting, `K ≤ (1+ε)φ(M)`, `M` one-cusps (PNT only) | `rem:Kdep-pigeonhole` (stretch) | none |
| `gammaLow_lt_gamma_lt_gammaUp` | `H_n − log n − 1/(2n) < γ < H_n − log n − 1/(2n) + 1/(12n²)` (`n ≥ 1`) | used for `lem:Kdep-numerics`(i) | none |

## Deviations from the paper (all deliberate, none weakens a main claim)

* `ℛ(𝒫*, A)` is not a Lean object except as `Dmax` (used in `thm:Kdep`(c), where the integral
  needs it).  Elsewhere "`ℛ ≥ M`" is "there is a `1/N`-well spaced `X` of `A`-cusps with
  `|X| = M`", and "`ℛ ≤ g`" is "every such `X` has `|X| ≤ g`" (PLAN.md §1).  `liminf ℛ/K ≥ M/φ(M)`
  is encoded as `∀ ε > 0, eventually ℛ/K ≥ (1 − ε) M/φ(M)`.
* `thm:Kdep`(c), integrated bound: refuted at `A = 2` with `D(𝒫*, a)/a³ ≥ M/8` on `[1, 2]`
  (the paper uses `∫₁² a⁻³ da = 3/8`); the conclusion (failure for every `C₂`) is the same.
* `prop:corrected`: the strict inequality for `X = ∅` needs `38 A'² > 1`; this is proved from
  `K ≥ 1/(2 log 4)` (Chebyshev, Mathlib's `theta_le_log4_mul_x`), with no extra hypothesis.
* `prop:Aone`(ii) is stated with explicit quantifiers: "for every `ε > 0` there is `K₀` such that
  for all `N`, `K` with `K₀ ≤ K ≤ (log N)^C` …".  `ℛ₁^max(N, K)` is not defined; the upper bound
  holds for every admissible `𝒫*` and `X`, the lower bound exhibits `𝒫*` and `X`.
  - Upper bound: the paper's `li(N) log N/N = 1 + O(1/log N)` is replaced by the `li`-free
    `Hyp.SiegelWalfisz.uniform_pi` plus Mathlib's PNT `π(N) log N/N → 1`.  `H_Mertens` is not used
    except through `H_Classical_landau` (which `Classical.lean` derives from it); it is kept in the
    signature for the interface of `PLAN.md`.
  - Lower bound: the construction `W = M_y`, `j = ⌊(1 − 1/log K')K'/φ(W)⌋`, `M₁ = jW` is run with
    `K' = K · π(N) log N/N` instead of `K`, so that only Mathlib's PNT (no rate, no `li`) is
    needed; `K'/K → 1` uniformly since `N ≥ exp(K^{1/C})`.  The lower bound on `y` uses
    `M_{y+1} ≤ 4^{y+1}` (Mathlib) instead of `θ(t) < 1.01624 t`, and the polylogarithmic bound
    `M₁ ≤ 4K'²` (from `M_y/φ(M_y) ≤ y` and Bertrand) replaces `M₁ ≪ K log log K`.
* `rem:Kdep-BT` is stated with explicit quantifiers (`K₀(η, ε) ≤ K ≤ N^{1−η}`).
* `N` is a natural number throughout (project convention, `Kdep.RamareSetting`); the paper takes
  real `N ≥ 2`.  For the refutations and constructions this is harmless; the *upper bounds*
  (`prop_corrected`, `prop_corrected_one_over_N`, `prop_corrected_asymp`, `prop_Aone_ii_upper`,
  `rem_Kdep_BT`) are proved only for integer `N`.
* `rem:Kdep-measure`: the measure of `𝒞(𝒫*, 2) ⊂ ℝ/ℤ` is the Lebesgue measure of
  `{α ∈ (0, 1] : α is a 2-cusp}` (the cusp set is `1`-periodic); the arc around `0` is split as
  `(0, r] ∪ (1 − r, 1]`.
* `4e^γ log 2` to five decimals (`four_exp_gamma_log_two_sharp`) is proved with the sequences
  `a_n = H_n − log n − 1/(2n)` (increasing, `n = 1024`) and `a_n + 1/(12n²)` (decreasing,
  `n = 16`), derived here from `Real.hasSum_log_one_add_inv`; Mathlib's own bounds give only
  `4.928 < 4e^γ log 2 < 4.95` (`four_exp_gamma_log_two_bounds`).

## Not formalized

* `rem:Kdep-numerical` (the table for `N = 10⁸`): a finite computation of `|𝒫*|` over the primes
  up to `10⁸`, out of reach of kernel evaluation.
* `rem:Kdep-fixedK` and `subsec:Kdep-downstream` (Ramaré's Theorem 1.5, Corollary 1.6 and the
  structure theorem): discussion only, no statement to formalize.
* [Ra26, Thm 2.4] itself (hypotheses `H_Ra24`, `H_Ra24'`), Siegel–Walfisz (`H_SW`) and
  Brun–Titchmarsh (`H_BT`) are not proved; `lem:prelim-landau` is taken from `Classical.lean` as
  `H_Classical_landau`.  Mertens' third theorem (`H_Mertens`) is proved in `Mertens3.lean` and
  discharged in `Final.lean`.
* `ra24_corrected` takes the [Ra24, Thm 1.1] inequality for the given data as a premise `hLS`;
  `Final.thm_Kdep_c_Ra24` derives it from `Hyp.Ramare24Thm11`.

Numerical facts are checked by `decide +kernel` (kernel reduction, no extra axioms; primes listed
with `Kdep.trialPrime`, valid below `2500`) and `norm_num`.  Every main theorem is followed by
`#print axioms`; all report only `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace PaperA

namespace Kdep2

open Filter Topology Finset

local notation "eγ" => Real.exp Real.eulerMascheroniConstant

noncomputable section

/-! ## Small helpers -/

/-- Cusps are monotone in `A` (for `A > 0`): `𝒞(𝒫*, A) ⊂ 𝒞(𝒫*, A')` for `A ≤ A'`. -/
lemma isCusp_mono {P : Finset ℕ} {A A' x : ℝ} (hA : 0 < A) (hAA' : A ≤ A')
    (h : IsCusp P A x) : IsCusp P A' x := by
  unfold IsCusp at *
  have : (P.card : ℝ) / A' ≤ (P.card : ℝ) / A :=
    div_le_div_of_nonneg_left (by positivity) hA hAA'
  linarith

lemma Kpar_pos {P : Finset ℕ} {N : ℕ} (hN : 2 ≤ N) (hP : 1 ≤ P.card) : 0 < Kdep.Kpar P N := by
  unfold Kdep.Kpar
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : 0 < Real.log N := Real.log_pos (by linarith)
  have hc : (1 : ℝ) ≤ P.card := by exact_mod_cast hP
  positivity

lemma Kpar_nonneg (P : Finset ℕ) (N : ℕ) : 0 ≤ Kdep.Kpar P N := by
  unfold Kdep.Kpar
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  positivity

lemma two_le_primorial {y : ℕ} (hy : 2 ≤ y) : 2 ≤ primorial y := by
  have h2 : 2 ∈ Nat.primesLE y := Nat.mem_primesLE.2 ⟨hy, Nat.prime_two⟩
  have hd : 2 ∣ primorial y := by
    rw [primorial_eq_prod_primesLE]
    exact Finset.dvd_prod_of_mem _ h2
  exact Nat.le_of_dvd (primorial_pos y) hd

lemma totient_pos_real {n : ℕ} (hn : 0 < n) : (0 : ℝ) < Nat.totient n := by
  exact_mod_cast Nat.totient_pos.2 hn

/-- For `M ≥ 2`, `p % M = 1 ↔ p ≡ 1 [MOD M]`. -/
lemma mod_eq_one_iff_modEq {M p : ℕ} (hM : 2 ≤ M) : p % M = 1 ↔ p ≡ 1 [MOD M] := by
  unfold Nat.ModEq
  rw [Nat.mod_eq_of_lt (by omega : 1 < M)]

/-! ## `lem:Kdep-coset`(i): PNT in the progression `1 mod M`, from Mathlib -/

/-- Primes `p ≤ N` with `p² < N` number at most `⌊√N⌋`. -/
lemma card_small_le (N : ℕ) (Q : ℕ → Prop) [DecidablePred Q] :
    ((Finset.Icc 1 N).filter (fun p => Q p ∧ ¬ N ≤ p * p)).card ≤ Nat.sqrt N := by
  calc ((Finset.Icc 1 N).filter (fun p => Q p ∧ ¬ N ≤ p * p)).card
      ≤ (Finset.Icc 1 (Nat.sqrt N)).card := by
        apply Finset.card_le_card
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
        refine ⟨hp.1.1, Nat.le_sqrt.2 ?_⟩
        have := hp.2.2
        omega
    _ = Nat.sqrt N := by simp

/-- `|𝒫*_{N}| ≤ π(N; M, 1)` and `π(N; M, 1) ≤ |𝒫*_{N}| + ⌊√N⌋` (for `M ≥ 2`). -/
lemma Pstar_card_bounds {M : ℕ} (hM : 2 ≤ M) (N : ℕ) :
    (Kdep.Pstar M N).card ≤ Hyp.primeCountAP N M 1 ∧
      Hyp.primeCountAP N M 1 ≤ (Kdep.Pstar M N).card + Nat.sqrt N := by
  have hIoc : Finset.Ioc 0 N = Finset.Icc 1 N := by
    ext p; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
  have hAP : Hyp.primeCountAP N M 1 =
      ((Finset.Icc 1 N).filter (fun p => p.Prime ∧ p % M = 1)).card := by
    unfold Hyp.primeCountAP
    rw [Nat.floor_natCast, hIoc]
    congr 1
    apply Finset.filter_congr
    intro p _
    rw [mod_eq_one_iff_modEq hM]
  rw [hAP]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.Icc 1 N).filter (fun p => p.Prime ∧ p % M = 1)) (fun p => N ≤ p * p)
  have h1 : ((Finset.Icc 1 N).filter (fun p => p.Prime ∧ p % M = 1)).filter
      (fun p => N ≤ p * p) = Kdep.Pstar M N := by
    unfold Kdep.Pstar
    rw [Finset.filter_filter]
    apply Finset.filter_congr
    intro p _
    tauto
  have h2 : (((Finset.Icc 1 N).filter (fun p => p.Prime ∧ p % M = 1)).filter
      (fun p => ¬ N ≤ p * p)).card ≤ Nat.sqrt N := by
    rw [Finset.filter_filter]
    exact card_small_le N (fun p => p.Prime ∧ p % M = 1)
  rw [h1] at hsplit
  omega

/-- `log N / √N → 0` along the integers. -/
lemma tendsto_log_div_sqrt_nat :
    Tendsto (fun N : ℕ => Real.log N / Real.sqrt N) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).tendsto_div_nhds_zero
  have h' := h.comp tendsto_natCast_atTop_atTop
  refine h'.congr (fun N => ?_)
  simp [Function.comp, Real.sqrt_eq_rpow]

/-- **`lem:Kdep-coset`(i), unconditional** (discharges `H_PNT_AP` of `Counterexample.lean`):
for every fixed `M ≥ 2`, `|𝒫*_{N}| · log N · φ(M) / N → 1`, where
`𝒫*_N = {p ∈ [√N, N] prime : p ≡ 1 (mod M)}`.  From Mathlib's PNT in arithmetic progressions
(`Nat.tendsto_card_prime_modEq_mul_log_div_atTop`); the primes below `√N` are negligible. -/
theorem pnt_ap_Pstar (M : ℕ) (hM : 2 ≤ M) :
    Tendsto (fun N : ℕ => ((Kdep.Pstar M N).card : ℝ) * Real.log N * Nat.totient M / N)
      atTop (𝓝 1) := by
  have : NeZero M := ⟨by omega⟩
  have hφ : (0 : ℝ) < Nat.totient M := totient_pos_real (by omega)
  -- Mathlib's PNT in APs, along the integers
  have hAP := (Nat.tendsto_card_prime_modEq_mul_log_div_atTop
    (q := M) (a := 1) (Nat.coprime_one_left M)).comp tendsto_natCast_atTop_atTop
  have hAP' : Tendsto (fun N : ℕ => (Hyp.primeCountAP N M 1 : ℝ) * Real.log N *
      Nat.totient M / N) atTop (𝓝 1) := by
    have := hAP.mul_const (Nat.totient M : ℝ)
    rw [inv_mul_cancel₀ hφ.ne'] at this
    refine this.congr (fun N => ?_)
    simp only [Function.comp, Hyp.primeCountAP]
    ring
  -- the error term `⌊√N⌋ log N φ(M) / N → 0`
  have herr : Tendsto (fun N : ℕ => (Nat.sqrt N : ℝ) * Real.log N * Nat.totient M / N)
      atTop (𝓝 0) := by
    have h0 := tendsto_log_div_sqrt_nat.mul_const (Nat.totient M : ℝ)
    rw [zero_mul] at h0
    refine squeeze_zero' ?_ ?_ h0
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have : (0 : ℝ) ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
      positivity
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
      have hlog : (0 : ℝ) ≤ Real.log N := Real.log_nonneg hN'
      have hs : (Nat.sqrt N : ℝ) ≤ Real.sqrt N := Real.nat_sqrt_le_real_sqrt
      have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (by linarith)
      have hspos : 0 < Real.sqrt N := Real.sqrt_pos.2 (by linarith)
      rw [div_le_iff₀ (by linarith)]
      calc (Nat.sqrt N : ℝ) * Real.log N * Nat.totient M
          ≤ Real.sqrt N * Real.log N * Nat.totient M := by gcongr
        _ = Real.log N / Real.sqrt N * Nat.totient M * N := by
          rw [eq_comm, div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff hspos.ne']
          linear_combination (-(Real.log N * Nat.totient M)) * hsq
  have hsub := hAP'.sub herr
  rw [sub_zero] at hsub
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hsub hAP' (fun N => ?_) (fun N => ?_)
  · obtain ⟨_, h2⟩ := Pstar_card_bounds hM N
    have h2' : (Hyp.primeCountAP N M 1 : ℝ) ≤ (Kdep.Pstar M N).card + Nat.sqrt N := by
      exact_mod_cast h2
    have hlog : (0 : ℝ) ≤ Real.log N := by
      rcases Nat.eq_zero_or_pos N with h | h
      · simp [h]
      · exact Real.log_nonneg (by exact_mod_cast h)
    have hNn : (0 : ℝ) ≤ N := by positivity
    simp only
    rw [← sub_div]
    apply div_le_div_of_nonneg_right _ hNn
    have : (Hyp.primeCountAP N M 1 : ℝ) - Nat.sqrt N ≤ (Kdep.Pstar M N).card := by linarith
    have := mul_le_mul_of_nonneg_right this (mul_nonneg hlog hφ.le)
    nlinarith
  · obtain ⟨h1, _⟩ := Pstar_card_bounds hM N
    have h1' : ((Kdep.Pstar M N).card : ℝ) ≤ Hyp.primeCountAP N M 1 := by exact_mod_cast h1
    have hlog : (0 : ℝ) ≤ Real.log N := by
      rcases Nat.eq_zero_or_pos N with h | h
      · simp [h]
      · exact Real.log_nonneg (by exact_mod_cast h)
    have hNn : (0 : ℝ) ≤ N := by positivity
    simp only
    apply div_le_div_of_nonneg_right _ hNn
    have := mul_le_mul_of_nonneg_right h1' (mul_nonneg hlog hφ.le)
    nlinarith

/-! ## `thm:Kdep`: the conditional theorems of `Counterexample.lean`, now unconditional -/

/-- `thm:Kdep`(b): the explicit form `19 A²K log(2A)` of [Ra26, Thm 1.2] (for `N ≥ 10⁴`) is false
(`y = 1583`).  Unconditional. -/
theorem not_ramareExplicit19 : ¬ Kdep.RamareExplicitBound 19 :=
  Kdep.not_ramareExplicit19_of_PNT_AP (pnt_ap_Pstar _ (two_le_primorial (by norm_num)))

/-- The bound `20 A²K log(2A)` of the abstract of [Ra26] is false (`y = 2351`).  Unconditional. -/
theorem not_ramareExplicit20 : ¬ Kdep.RamareExplicitBound 20 :=
  Kdep.not_ramareExplicit20_of_PNT_AP (pnt_ap_Pstar _ (two_le_primorial (by norm_num)))

/-- `thm:Kdep`(b): the asymptotic form `(4e^γ + o(1)) A²K log(2A)` with `o(1) → 0` as `N → ∞`
fails at `A = 1` (`y = 13`, `M = 30030`).  Unconditional. -/
theorem not_ramareAsymptoticAtOne : ¬ Kdep.RamareAsymptoticBoundAtOne :=
  (Kdep.not_ramareAsymptoticAtOne_of_PNT_AP (pnt_ap_Pstar 30030 (by norm_num))).2

/-- `thm:Kdep`(a), second sentence: no bound `ℛ(𝒫*, A) ≤ F(A) K` holds uniformly in `K`.
Unconditional. -/
theorem no_uniform_bound (F : ℝ → ℝ) : ¬ Kdep.UniformCuspBound F :=
  Kdep.no_uniform_bound_of_PNT_AP (fun _ hy => pnt_ap_Pstar _ (two_le_primorial hy)) F

/-- `thm:Kdep`(b), general form: the explicit bound with constant `C` fails as soon as
`M_y/φ(M_y) > C log 2` for some `y ≥ 2`. -/
theorem not_ramareExplicit_of_ratio (C : ℝ) (hC : 0 ≤ C) (y : ℕ) (hy : 2 ≤ y)
    (h : C * Real.log 2 < (primorial y : ℝ) / Nat.totient (primorial y)) :
    ¬ Kdep.RamareExplicitBound C := by
  intro hR
  have hφ := totient_pos_real (primorial_pos y)
  have hnum : C * Real.log 2 * Nat.totient (primorial y) < primorial y := by
    rw [lt_div_iff₀ hφ] at h; exact h
  obtain ⟨N, hN, hset, X, -, hws, hcusp, hlt⟩ :=
    (Kdep.eventually_counterexample C (primorial_pos y) hC hnum
      (pnt_ap_Pstar _ (two_le_primorial hy))).exists
  have := hR N hN _ hset 1 le_rfl X hws hcusp
  linarith

/-- `thm:Kdep`(b), general form: the asymptotic form at `A = 1` fails as soon as
`M_y/φ(M_y) > 4e^γ log 2` for some `y ≥ 2`. -/
theorem not_ramareAsymptoticAtOne_of_ratio (y : ℕ) (hy : 2 ≤ y)
    (h : 4 * eγ * Real.log 2 < (primorial y : ℝ) / Nat.totient (primorial y)) :
    ¬ Kdep.RamareAsymptoticBoundAtOne := by
  intro hR
  have hφ := totient_pos_real (primorial_pos y)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set r := (primorial y : ℝ) / Nat.totient (primorial y) with hr
  set ε := (r - 4 * eγ * Real.log 2) / (2 * Real.log 2) with hε
  have hε0 : 0 < ε := by rw [hε]; apply div_pos <;> linarith
  have hC : 0 ≤ 4 * eγ + ε := by positivity
  have hrφ : r * Nat.totient (primorial y) = primorial y := by rw [hr]; field_simp
  have hnum : (4 * eγ + ε) * Real.log 2 * Nat.totient (primorial y) < primorial y := by
    have e1 : (4 * eγ + ε) * Real.log 2 = (4 * eγ * Real.log 2 + r) / 2 := by
      rw [hε]; field_simp; ring
    rw [e1]
    nlinarith [mul_pos (sub_pos.2 h) hφ]
  obtain ⟨N0, hN0⟩ := hR ε hε0
  obtain ⟨N, ⟨-, hset, X, -, hws, hcusp, hlt⟩, hNN0⟩ :=
    ((Kdep.eventually_counterexample (4 * eγ + ε) (primorial_pos y) hC hnum
      (pnt_ap_Pstar _ (two_le_primorial hy))).and (eventually_ge_atTop N0)).exists
  have := hN0 N hNN0 _ hset X hws hcusp
  linarith

/-- **Core of `thm:Kdep`(a)–(c).**  The family `𝒫*_{N,y}` makes `ℛ(𝒫*, 1)/K` unbounded: for every
`B` and `N₁` there are `N ≥ max(N₁, 10⁴)`, a set `𝒫*` in Ramaré's setting with `K > 0`, and a
`1/N`-well spaced set of `1`-cusps with more than `B·K` points.  Unconditional. -/
theorem exists_unbounded (B : ℝ) (N₁ : ℕ) :
    ∃ N : ℕ, N₁ ≤ N ∧ 10 ^ 4 ≤ N ∧ ∃ P : Finset ℕ, Kdep.RamareSetting N P ∧
      0 < Kdep.Kpar P N ∧ ∃ X : Finset ℝ, WellSpaced (1 / N) X ∧ (∀ x ∈ X, IsCusp P 1 x) ∧
        B * Kdep.Kpar P N < X.card ∧ B < X.card := by
  obtain ⟨y, hy⟩ := Kdep.exists_primorial_ratio_gt (max B 1)
  have hB1 : 1 ≤ max B 1 := le_max_right _ _
  have hy2 : 2 ≤ y := by
    by_contra h
    have hp : primorial y = 1 := by interval_cases y <;> decide
    rw [hp] at hy
    simp only [Nat.totient_one, Nat.cast_one, div_one] at hy
    linarith
  have hM2 : 2 ≤ primorial y := two_le_primorial hy2
  have hφ := totient_pos_real (primorial_pos y)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC : 0 ≤ max B 1 / Real.log 2 := by positivity
  have hnum : max B 1 / Real.log 2 * Real.log 2 * Nat.totient (primorial y) < primorial y := by
    rw [div_mul_cancel₀ _ hlog2.ne', ← lt_div_iff₀ hφ]; exact hy
  obtain ⟨N, ⟨hN4, hset, X, hXc, hws, hcusp, hlt⟩, hN1⟩ :=
    ((Kdep.eventually_counterexample (max B 1 / Real.log 2) (primorial_pos y) hC hnum
      (pnt_ap_Pstar _ hM2)).and (eventually_ge_atTop N₁)).exists
  have hKpos : 0 < Kdep.Kpar (Kdep.Pstar (primorial y) N) N :=
    Kpar_pos (by omega) (by have := hset.1; omega)
  refine ⟨N, hN1, hN4, _, hset, hKpos, X, hws, hcusp, ?_, ?_⟩
  swap
  · rw [hXc]
    have h1 : (primorial y : ℝ) / Nat.totient (primorial y) ≤ primorial y := by
      apply div_le_self (by positivity)
      exact_mod_cast Nat.totient_pos.2 (primorial_pos y)
    linarith [le_max_left B 1]
  have e : max B 1 / Real.log 2 * 1 ^ 2 * Kdep.Kpar (Kdep.Pstar (primorial y) N) N *
      Real.log (2 * 1) = max B 1 * Kdep.Kpar (Kdep.Pstar (primorial y) N) N := by
    field_simp
  rw [e] at hlt
  have : B * Kdep.Kpar (Kdep.Pstar (primorial y) N) N ≤
      max B 1 * Kdep.Kpar (Kdep.Pstar (primorial y) N) N :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hKpos.le
  linarith

/-- **`thm:Kdep`(a), first sentence.**  For every `A ≥ 1`, every `N₁` and every `B`, there are
`N ≥ N₁`, `𝒫*` in Ramaré's setting and a `1/N`-well spaced set `X` of `A`-cusps with
`|X|/K > B`.  Unconditional. -/
theorem thm_Kdep_a (A : ℝ) (hA : 1 ≤ A) (N₁ : ℕ) (B : ℝ) :
    ∃ N : ℕ, N₁ ≤ N ∧ ∃ P : Finset ℕ, Kdep.RamareSetting N P ∧ ∃ X : Finset ℝ,
      WellSpaced (1 / N) X ∧ (∀ x ∈ X, IsCusp P A x) ∧ B < (X.card : ℝ) / Kdep.Kpar P N := by
  obtain ⟨N, hN1, -, P, hset, hK, X, hws, hcusp, hlt, -⟩ := exists_unbounded B N₁
  exact ⟨N, hN1, P, hset, X, hws, fun x hx => isCusp_mono one_pos hA (hcusp x hx),
    by rw [lt_div_iff₀ hK]; exact hlt⟩

/-- **`thm:Kdep`, main statement** (`lem:Kdep-coset` and `eq:intro-Kdep`, first inequality),
unconditional.  For `y ≥ 2` and `M = ∏_{p ≤ y} p`: for all large `N`, `𝒫*_{N,y}` is in Ramaré's
setting and has a `1/N`-well spaced set of `M` one-cusps (`M ≤ N`); `K/φ(M) → 1`; and for every
`ε > 0`, eventually `ℛ(𝒫*, 1)/K ≥ (1 − ε) M/φ(M)` (i.e. `liminf ℛ/K ≥ M/φ(M)`). -/
theorem thm_Kdep_main (y : ℕ) (hy : 2 ≤ y) :
    (∀ᶠ N : ℕ in atTop, primorial y ≤ N ∧ Kdep.RamareSetting N (Kdep.Pstar (primorial y) N) ∧
        ∃ X : Finset ℝ, X.card = primorial y ∧ WellSpaced (1 / N) X ∧
          ∀ x ∈ X, IsCusp (Kdep.Pstar (primorial y) N) 1 x) ∧
    Tendsto (fun N : ℕ => Kdep.Kpar (Kdep.Pstar (primorial y) N) N / Nat.totient (primorial y))
        atTop (𝓝 1) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∃ X : Finset ℝ, WellSpaced (1 / N) X ∧
        (∀ x ∈ X, IsCusp (Kdep.Pstar (primorial y) N) 1 x) ∧
        (1 - ε) * ((primorial y : ℝ) / Nat.totient (primorial y)) ≤
          X.card / Kdep.Kpar (Kdep.Pstar (primorial y) N) N) := by
  set M := primorial y with hMdef
  have hM2 : 2 ≤ M := two_le_primorial hy
  have hM0 : 0 < M := by omega
  have hφ := totient_pos_real hM0
  have hPNT := pnt_ap_Pstar M hM2
  have hev := Kdep.eventually_count hM0 (c := 1 / 2) (by norm_num) (by norm_num) hPNT
  have hP1 : ∀ N, ∀ p ∈ Kdep.Pstar M N, p % M = 1 := fun N p hp => by
    simp only [Kdep.Pstar, Finset.mem_filter] at hp; exact hp.2.2.2
  have hK : Tendsto (fun N : ℕ => Kdep.Kpar (Kdep.Pstar M N) N / Nat.totient M)
      atTop (𝓝 1) := by
    have := hPNT.inv₀ one_ne_zero
    rw [inv_one] at this
    refine this.congr (fun N => ?_)
    unfold Kdep.Kpar
    rw [inv_div, div_div]
  refine ⟨?_, hK, ?_⟩
  · filter_upwards [hev] with N ⟨_, hMN, hset, _⟩
    exact ⟨hMN, hset, Kdep.ratPoints M, Kdep.card_ratPoints hM0,
      Kdep.wellSpaced_ratPoints_of_le hM0 hMN, Kdep.isCusp_ratPoints _ hM0 (hP1 N)⟩
  · intro ε hε
    filter_upwards [hev, hK.eventually (ge_mem_nhds (show (1 : ℝ) < 1 + ε by linarith))]
      with N ⟨_, hMN, hset, _⟩ hKN
    refine ⟨Kdep.ratPoints M, Kdep.wellSpaced_ratPoints_of_le hM0 hMN,
      Kdep.isCusp_ratPoints _ hM0 (hP1 N), ?_⟩
    rw [Kdep.card_ratPoints hM0]
    have hKpos : 0 < Kdep.Kpar (Kdep.Pstar M N) N :=
      Kpar_pos (by omega) (by have := hset.1; omega)
    set K := Kdep.Kpar (Kdep.Pstar M N) N
    rw [div_le_iff₀ hφ] at hKN
    rw [le_div_iff₀ hKpos]
    have hMφ : (M : ℝ) / Nat.totient M * Nat.totient M = M := by field_simp
    have hr0 : 0 ≤ (M : ℝ) / Nat.totient M := by positivity
    rcases le_or_gt (1 - ε) 0 with h1 | h1
    · have : (1 - ε) * ((M : ℝ) / Nat.totient M) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h1 hr0
      have hM' : (0 : ℝ) ≤ M := by positivity
      nlinarith
    · calc (1 - ε) * ((M : ℝ) / Nat.totient M) * K
          ≤ (1 - ε) * ((M : ℝ) / Nat.totient M) * ((1 + ε) * Nat.totient M) := by gcongr
        _ = (1 - ε * ε) * ((M : ℝ) / Nat.totient M * Nat.totient M) := by ring
        _ ≤ M := by
          rw [hMφ]
          have hM' : (0 : ℝ) ≤ M := by positivity
          nlinarith [mul_self_nonneg ε]

/-- `M_y/φ(M_y) = ∏_{p ≤ y} p/(p − 1)` (`lem:Kdep-numerics`, first line). -/
theorem primorial_ratio_eq_prod (y : ℕ) :
    (primorial y : ℝ) / Nat.totient (primorial y) =
      ∏ p ∈ Nat.primesLE y, ((p : ℝ) / ((p : ℝ) - 1)) := by
  rw [Kdep.totient_primorial, primorial_eq_prod_primesLE, Nat.cast_prod, Nat.cast_prod,
    ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl (fun p hp => ?_)
  have h2 := Nat.two_le_of_mem_primesLE hp
  rw [Nat.cast_sub (by omega)]
  simp

/-- `eq:intro-Kdep` (conditional on Mertens' third theorem):
`M_y/φ(M_y) = (e^γ + o(1)) log y` as `y → ∞`. -/
theorem primorial_ratio_mertens (H_Mertens : Hyp.MertensThird) :
    Tendsto (fun y : ℕ => ((primorial y : ℝ) / Nat.totient (primorial y)) / Real.log y)
      atTop (𝓝 eγ) := by
  have := H_Mertens.comp tendsto_natCast_atTop_atTop
  refine this.congr (fun y => ?_)
  simp only [Function.comp, Nat.floor_natCast, primorial_ratio_eq_prod]

/-- `y ↦ M_y/φ(M_y)` is non-decreasing (`lem:Kdep-numerics`, last sentence). -/
theorem ratio_primorial_mono :
    Monotone (fun y : ℕ => (primorial y : ℝ) / Nat.totient (primorial y)) := by
  intro a b hab
  simp only [primorial_ratio_eq_prod]
  apply Finset.prod_le_prod_of_subset_of_one_le₀ (Nat.primesLE_mono hab)
  · intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast Nat.two_le_of_mem_primesLE hp
    apply div_nonneg <;> linarith
  · intro p hp _
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast Nat.two_le_of_mem_primesLE hp
    rw [le_div_iff₀ (by linarith)]; linarith

lemma one_le_ratio_primorial (y : ℕ) : 1 ≤ (primorial y : ℝ) / Nat.totient (primorial y) := by
  have h := ratio_primorial_mono (Nat.zero_le y)
  simp only at h
  have h0 : (primorial 0 : ℝ) / Nat.totient (primorial 0) = 1 := by
    simp [primorial_eq_prod_primesLE, Nat.primesLE_zero]
  linarith

/-! ## `thm:Kdep`(b), second reading -/

/-- [Ra26, Thm 1.2], asymptotic form, **second reading**: the `o(1)` is a function
`ε(N, A, |X|)` that is only required to tend to `0` when `N`, `A` and `|X|` all tend to infinity
(for every `η > 0` there is `T` with `|ε(N, A, R)| ≤ η` whenever `N, A, R ≥ T`), uniformly in
`𝒫*`. -/
def RamareAsymptoticSecondReading : Prop :=
  ∃ ε : ℝ → ℝ → ℝ → ℝ,
    (∀ η : ℝ, 0 < η → ∃ T : ℝ, ∀ N A R : ℝ, T ≤ N → T ≤ A → T ≤ R → |ε N A R| ≤ η) ∧
    ∀ N : ℕ, ∀ P : Finset ℕ, Kdep.RamareSetting N P → ∀ A : ℝ, 1 ≤ A →
      ∀ X : Finset ℝ, WellSpaced (1 / N) X → (∀ x ∈ X, IsCusp P A x) →
        (X.card : ℝ) ≤ (4 * eγ + ε N A X.card) * A ^ 2 * Kdep.Kpar P N * Real.log (2 * A)

/-- **`thm:Kdep`(b), last sentence**: the asymptotic form also fails under the second reading.
Unconditional.  (With `η = 1` and its threshold `T`, take `A = max(T, 1)`; the family gives `N ≥ T`
and a `1/N`-well spaced set of `A`-cusps with `|X| ≥ T` and `|X| > 8e^γ A²K log(2A)`.) -/
theorem not_ramareAsymptoticSecondReading : ¬ RamareAsymptoticSecondReading := by
  rintro ⟨ε, hε, hbound⟩
  have hE : 1 ≤ eγ := Real.one_le_exp (by linarith [Real.one_half_lt_eulerMascheroniConstant])
  obtain ⟨T, hT⟩ := hε 1 one_pos
  set A : ℝ := max T 1 with hA
  have hA1 : 1 ≤ A := le_max_right _ _
  have hlog2A : 0 < Real.log (2 * A) := Real.log_pos (by linarith)
  set c : ℝ := 8 * eγ * A ^ 2 * Real.log (2 * A) with hc
  obtain ⟨N, hN1, -, P, hset, hK, X, hws, hcusp, hlt, hXB⟩ :=
    exists_unbounded (max c T) ⌈T⌉₊
  have hXc : c * Kdep.Kpar P N < X.card :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _) hK.le) hlt
  have hXT : T ≤ (X.card : ℝ) := (le_max_right _ _).trans hXB.le
  have hcuspA : ∀ x ∈ X, IsCusp P A x := fun x hx => isCusp_mono one_pos hA1 (hcusp x hx)
  have hle := hbound N P hset A hA1 X hws hcuspA
  have hNT : T ≤ (N : ℝ) := (Nat.le_ceil T).trans (by exact_mod_cast hN1)
  have hεle : ε N A X.card ≤ 1 := (abs_le.1 (hT N A X.card hNT (le_max_left _ _) hXT)).2
  have hpos : 0 < A ^ 2 * Kdep.Kpar P N * Real.log (2 * A) := by positivity
  have h5 : (4 * eγ + ε N A X.card) * A ^ 2 * Kdep.Kpar P N * Real.log (2 * A) ≤
      5 * eγ * (A ^ 2 * Kdep.Kpar P N * Real.log (2 * A)) := by
    have : 4 * eγ + ε N A X.card ≤ 5 * eγ := by linarith
    nlinarith
  have h8 : c * Kdep.Kpar P N = 8 * eγ * (A ^ 2 * Kdep.Kpar P N * Real.log (2 * A)) := by
    rw [hc]; ring
  nlinarith

/-! ## `thm:Kdep`(c): Ramaré's Theorem 1.7, ICTS notes, the attribution to [Ra24] -/

/-- `distZ t ≤ |t − n|` for every integer `n`. -/
lemma distZ_le_abs_sub_int (t : ℝ) (n : ℤ) : distZ t ≤ |t - n| := round_le t n

/-- A finite set `S ⊂ [lo, hi]` with gaps `≥ δ` between distinct elements has
`(|S| − 1) δ ≤ hi − lo`. -/
lemma sep_span (δ : ℝ) (S : Finset ℝ) :
    (∀ x ∈ S, ∀ x' ∈ S, x < x' → δ ≤ x' - x) →
      ∀ lo hi : ℝ, (∀ x ∈ S, lo ≤ x ∧ x ≤ hi) → S.Nonempty →
        ((S.card : ℝ) - 1) * δ ≤ hi - lo := by
  induction S using Finset.induction_on_max with
  | empty => intro _ _ _ _ h; exact absurd h Finset.not_nonempty_empty
  | insert a s ha ih =>
    intro hsep lo hi hb _
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    rw [Finset.card_insert_of_notMem has]
    have hlo : lo ≤ a := (hb a (Finset.mem_insert_self a s)).1
    have hhi : a ≤ hi := (hb a (Finset.mem_insert_self a s)).2
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp; linarith
    · have hbs : s.max' hs ∈ s := Finset.max'_mem s hs
      have hba : s.max' hs < a := ha _ hbs
      have h1 := ih (fun x hx x' hx' h => hsep x (Finset.mem_insert_of_mem hx) x'
          (Finset.mem_insert_of_mem hx') h) lo (s.max' hs)
        (fun x hx => ⟨(hb x (Finset.mem_insert_of_mem hx)).1, Finset.le_max' s x hx⟩) hs
      have h2 := hsep _ (Finset.mem_insert_of_mem hbs) a (Finset.mem_insert_self a s) hba
      push_cast
      linarith

/-- A `δ`-well spaced subset of `ℝ/ℤ` (`δ > 0`) has at most `max(1, 1/δ)` points
(`subsec:prelim-notation`). -/
theorem card_le_of_wellSpaced {δ : ℝ} (hδ : 0 < δ) {X : Finset ℝ} (h : WellSpaced δ X) :
    (X.card : ℝ) ≤ max 1 (1 / δ) := by
  by_cases hX : X.card ≤ 1
  · exact le_trans (by exact_mod_cast hX) (le_max_left _ _)
  replace hX := not_le.1 hX
  refine le_trans ?_ (le_max_right _ _)
  set S := X.image Int.fract with hS
  have hinj : Set.InjOn Int.fract (X : Set ℝ) := by
    intro x hx x' hx' hxx
    by_contra hne
    have h1 := h x hx x' hx' hne
    have e : x - x' = ((⌊x⌋ - ⌊x'⌋ : ℤ) : ℝ) := by
      have h1 := Int.fract_add_floor x
      have h2 := Int.fract_add_floor x'
      have h3 : Int.fract x = Int.fract x' := hxx
      push_cast
      linarith
    rw [e, distZ_intCast] at h1
    linarith
  have hcard : S.card = X.card := Finset.card_image_of_injOn hinj
  have hSne : S.Nonempty := Finset.image_nonempty.2 (Finset.card_pos.1 (by omega))
  have hsep : ∀ f ∈ S, ∀ f' ∈ S, f < f' → δ ≤ f' - f := by
    intro f hf f' hf' hlt
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hf
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hf'
    have hne : x' ≠ x := by rintro rfl; exact lt_irrefl _ hlt
    have h1 := h x' hx' x hx hne
    have h2 := distZ_le_abs_sub_int (x' - x) (⌊x'⌋ - ⌊x⌋)
    have e : x' - x - ((⌊x'⌋ - ⌊x⌋ : ℤ) : ℝ) = Int.fract x' - Int.fract x := by
      unfold Int.fract; push_cast; ring
    rw [e, abs_of_pos (by linarith)] at h2
    linarith
  have hspan := sep_span δ S hsep (S.min' hSne) (S.max' hSne)
    (fun f hf => ⟨Finset.min'_le S f hf, Finset.le_max' S f hf⟩) hSne
  have hlohi : S.min' hSne < S.max' hSne := Finset.min'_lt_max'_of_card S (by omega)
  obtain ⟨xl, hxl, hxl'⟩ := Finset.mem_image.1 (Finset.min'_mem S hSne)
  obtain ⟨xh, hxh, hxh'⟩ := Finset.mem_image.1 (Finset.max'_mem S hSne)
  have hne : xh ≠ xl := by
    rintro rfl
    rw [hxl'] at hxh'
    rw [hxh'] at hlohi
    exact lt_irrefl _ hlohi
  have h1 := h xh hxh xl hxl hne
  have h2 := distZ_le_abs_sub_int (xh - xl) (⌊xh⌋ - ⌊xl⌋ + 1)
  have e : xh - xl - ((⌊xh⌋ - ⌊xl⌋ + 1 : ℤ) : ℝ) = Int.fract xh - Int.fract xl - 1 := by
    unfold Int.fract; push_cast; ring
  have hf1 : Int.fract xh < 1 := Int.fract_lt_one xh
  have hf0 : 0 ≤ Int.fract xl := Int.fract_nonneg xl
  rw [e, abs_of_neg (by linarith)] at h2
  rw [hxh', hxl'] at h2
  rw [le_div_iff₀ hδ, ← hcard]
  nlinarith

/-- `D(𝒫*, A)` ([Ra26, Thm 1.7]): the maximal cardinality of a `1/N`-well spaced set of
`A`-cusps (`= ℛ(𝒫*, A)`).  Defined as `sSup` in `ℕ`; for `N ≥ 1` the set is non-empty (`∅`) and
bounded by `N` (`card_le_of_wellSpaced`), so the supremum is attained (`exists_card_eq_Dmax`). -/
noncomputable def Dmax (P : Finset ℕ) (N : ℕ) (A : ℝ) : ℕ :=
  sSup {n | ∃ X : Finset ℝ, X.card = n ∧ WellSpaced (1 / N) X ∧ ∀ x ∈ X, IsCusp P A x}

lemma card_le_N_of_wellSpaced {N : ℕ} (hN : 0 < N) {X : Finset ℝ}
    (hX : WellSpaced (1 / N) X) : X.card ≤ N := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h := card_le_of_wellSpaced (δ := 1 / N) (by positivity) hX
  rw [one_div_one_div, max_eq_right hN1] at h
  exact_mod_cast h

lemma Dmax_bddAbove (P : Finset ℕ) {N : ℕ} (hN : 0 < N) (A : ℝ) :
    BddAbove {n | ∃ X : Finset ℝ, X.card = n ∧ WellSpaced (1 / N) X ∧ ∀ x ∈ X, IsCusp P A x} :=
  ⟨N, by rintro n ⟨X, rfl, hX, -⟩; exact card_le_N_of_wellSpaced hN hX⟩

lemma Dmax_nonempty (P : Finset ℕ) (N : ℕ) (A : ℝ) :
    {n | ∃ X : Finset ℝ, X.card = n ∧ WellSpaced (1 / N) X ∧ ∀ x ∈ X, IsCusp P A x}.Nonempty :=
  ⟨0, ∅, rfl, by simp [WellSpaced], by simp⟩

/-- Every `1/N`-well spaced set of `A`-cusps has at most `D(𝒫*, A)` points. -/
theorem le_Dmax (P : Finset ℕ) {N : ℕ} (hN : 0 < N) (A : ℝ) {X : Finset ℝ}
    (hX : WellSpaced (1 / N) X) (hc : ∀ x ∈ X, IsCusp P A x) : X.card ≤ Dmax P N A :=
  le_csSup (Dmax_bddAbove P hN A) ⟨X, rfl, hX, hc⟩

/-- The maximum `D(𝒫*, A)` is attained. -/
theorem exists_card_eq_Dmax (P : Finset ℕ) {N : ℕ} (hN : 0 < N) (A : ℝ) :
    ∃ X : Finset ℝ, X.card = Dmax P N A ∧ WellSpaced (1 / N) X ∧ ∀ x ∈ X, IsCusp P A x :=
  Nat.sSup_mem (Dmax_nonempty P N A) (Dmax_bddAbove P hN A)

theorem Dmax_le (P : Finset ℕ) {N : ℕ} (hN : 0 < N) (A : ℝ) : Dmax P N A ≤ N := by
  obtain ⟨X, hX, hws, -⟩ := exists_card_eq_Dmax P hN A
  rw [← hX]; exact card_le_N_of_wellSpaced hN hws

/-- `D(𝒫*, A)` is non-decreasing in `A > 0`. -/
theorem Dmax_mono (P : Finset ℕ) {N : ℕ} (hN : 0 < N) {A A' : ℝ} (hA : 0 < A) (hAA' : A ≤ A') :
    Dmax P N A ≤ Dmax P N A' :=
  csSup_le_csSup (Dmax_bddAbove P hN A') (Dmax_nonempty P N A)
    (fun _ ⟨X, hc, hX, hcu⟩ => ⟨X, hc, hX, fun x hx => isCusp_mono hA hAA' (hcu x hx)⟩)

/-- [Ra26, Thm 1.7], pointwise upper bound `D(𝒫*, A) ≤ C₂ A²K log(2A)`, read uniformly in `K`, for
`N ≥ N₀` (the restriction `A ≤ √N` is not needed for the upper bound, as stated there). -/
def RamareThm17Upper (C₂ : ℝ) (N₀ : ℕ) : Prop :=
  ∀ N : ℕ, N₀ ≤ N → ∀ P, Kdep.RamareSetting N P → ∀ A : ℝ, 1 ≤ A →
    ∀ X : Finset ℝ, WellSpaced (1 / N) X → (∀ x ∈ X, IsCusp P A x) →
      (X.card : ℝ) ≤ C₂ * A ^ 2 * Kdep.Kpar P N * Real.log (2 * A)

/-- [Ra26, Thm 1.7], integrated upper bound `∫₁^A D(𝒫*, a) a⁻³ da ≤ C₂ K log(2A)`, read uniformly
in `K`, for `N ≥ N₀`. -/
def RamareThm17Integral (C₂ : ℝ) (N₀ : ℕ) : Prop :=
  ∀ N : ℕ, N₀ ≤ N → ∀ P, Kdep.RamareSetting N P → ∀ A : ℝ, 1 ≤ A →
    ∫ a in (1 : ℝ)..A, (Dmax P N a : ℝ) / a ^ 3 ≤ C₂ * Kdep.Kpar P N * Real.log (2 * A)

/-- **`thm:Kdep`(c)**: the pointwise upper bound of [Ra26, Thm 1.7] fails for every `C₂` and
every threshold `N₀`.  Unconditional. -/
theorem not_ramareThm17Upper (C₂ : ℝ) (N₀ : ℕ) : ¬ RamareThm17Upper C₂ N₀ := by
  intro h
  obtain ⟨N, hN, -, P, hset, hK, X, hws, hcusp, hlt, -⟩ :=
    exists_unbounded (C₂ * Real.log 2) N₀
  have := h N hN P hset 1 le_rfl X hws hcusp
  have e : C₂ * 1 ^ 2 * Kdep.Kpar P N * Real.log (2 * 1) = C₂ * Real.log 2 * Kdep.Kpar P N := by
    rw [show (2 : ℝ) * 1 = 2 by norm_num]; ring
  linarith

/-- **`thm:Kdep`(c)**: the integrated upper bound of [Ra26, Thm 1.7] fails for every `C₂` and every
threshold `N₀` (at `A = 2`, using `D(𝒫*, a) ≥ D(𝒫*, 1) ≥ M` and `a⁻³ ≥ 1/8` on `[1, 2]`).
Unconditional. -/
theorem not_ramareThm17Integral (C₂ : ℝ) (N₀ : ℕ) : ¬ RamareThm17Integral C₂ N₀ := by
  intro h
  obtain ⟨N, hN, hN4, P, hset, hK, X, hws, hcusp, hlt, -⟩ :=
    exists_unbounded (8 * (C₂ * Real.log 4)) N₀
  have hNpos : 0 < N := by omega
  have hX1 : (X.card : ℝ) ≤ Dmax P N 1 := by exact_mod_cast le_Dmax P hNpos 1 hws hcusp
  have hint := h N hN P hset 2 (by norm_num)
  have hmono : MonotoneOn (fun a : ℝ => (Dmax P N a : ℝ)) (Set.uIcc 1 2) := by
    intro a ha b _ hab
    rw [Set.uIcc_of_le (by norm_num)] at ha
    show (Dmax P N a : ℝ) ≤ Dmax P N b
    exact_mod_cast Dmax_mono P hNpos (by linarith [ha.1]) hab
  have hii : IntervalIntegrable (fun a : ℝ => (Dmax P N a : ℝ) / a ^ 3)
      MeasureTheory.volume 1 2 := by
    have hc : ContinuousOn (fun a : ℝ => (a ^ 3)⁻¹) (Set.uIcc 1 2) := by
      apply ContinuousOn.inv₀ (continuousOn_pow 3)
      intro a ha
      rw [Set.uIcc_of_le (by norm_num)] at ha
      have : (0 : ℝ) < a := by linarith [ha.1]
      positivity
    simpa [div_eq_mul_inv] using hmono.intervalIntegrable.mul_continuousOn hc
  have hlow : ∫ _ in (1 : ℝ)..2, ((X.card : ℝ) / 8) ≤
      ∫ a in (1 : ℝ)..2, (Dmax P N a : ℝ) / a ^ 3 := by
    apply intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const hii
    intro a ha
    have ha1 : 1 ≤ a := ha.1
    have hD : (X.card : ℝ) ≤ Dmax P N a :=
      hX1.trans (by exact_mod_cast Dmax_mono P hNpos one_pos ha1)
    have ha3 : a ^ 3 ≤ 8 := by
      have := pow_le_pow_left₀ (by linarith) ha.2 3
      norm_num at this; linarith
    have ha3pos : 0 < a ^ 3 := by positivity
    rw [div_le_div_iff₀ (by norm_num) ha3pos]
    have hc0 : (0 : ℝ) ≤ X.card := by positivity
    nlinarith [mul_le_mul_of_nonneg_left ha3 hc0]
  rw [intervalIntegral.integral_const] at hlow
  have e : Real.log (2 * 2) = Real.log 4 := by norm_num
  rw [e] at hint
  norm_num at hlow
  nlinarith

/-- The statement of [RaICTS, Theorem 9.2], as transcribed in the paper: the same two bounds as
[Ra26, Thm 1.2] (explicit `19` for `N ≥ 10⁴`, and `4e^γ + o(1)`). -/
def RaICTS_Thm92 : Prop := Kdep.RamareExplicitBound 19 ∧ Kdep.RamareAsymptoticBoundAtOne

/-- The statement of [RaICTS, Theorem D], as transcribed in the paper: the same two upper bounds
as [Ra26, Thm 1.7]. -/
def RaICTS_ThmD (C₂ : ℝ) (N₀ : ℕ) : Prop := RamareThm17Upper C₂ N₀ ∧ RamareThm17Integral C₂ N₀

/-- **`thm:Kdep`(c)**: [RaICTS, Thm 9.2] fails (read uniformly in `K`). -/
theorem not_RaICTS_Thm92 : ¬ RaICTS_Thm92 := fun h => not_ramareExplicit19 h.1

/-- **`thm:Kdep`(c)**: [RaICTS, Thm D] fails for every `C₂`, `N₀` (read uniformly in `K`). -/
theorem not_RaICTS_ThmD (C₂ : ℝ) (N₀ : ℕ) : ¬ RaICTS_ThmD C₂ N₀ :=
  fun h => not_ramareThm17Upper C₂ N₀ h.1

/-- The bound `O(A²K log A)` attributed to [Ra24] in the introduction of [Ra26], read uniformly
in `K`, for `A ≥ 2` (at `A = 1` the right-hand side vanishes). -/
def Ra24AttributedBound (C : ℝ) (N₀ : ℕ) : Prop :=
  ∀ N : ℕ, N₀ ≤ N → ∀ P, Kdep.RamareSetting N P → ∀ A : ℝ, 2 ≤ A →
    ∀ X : Finset ℝ, WellSpaced (1 / N) X → (∀ x ∈ X, IsCusp P A x) →
      (X.card : ℝ) ≤ C * A ^ 2 * Kdep.Kpar P N * Real.log A

/-- **`thm:Kdep`(c)**: the bound attributed to [Ra24] fails for every `C`, `N₀` (at `A = 2`). -/
theorem not_Ra24AttributedBound (C : ℝ) (N₀ : ℕ) : ¬ Ra24AttributedBound C N₀ := by
  intro h
  obtain ⟨N, hN, -, P, hset, hK, X, hws, hcusp, hlt, -⟩ :=
    exists_unbounded (4 * C * Real.log 2) N₀
  have := h N hN P hset 2 le_rfl X hws
    (fun x hx => isCusp_mono one_pos (by norm_num) (hcusp x hx))
  nlinarith

/-! ## `lem:Kdep-numerics`: comparison values and minimality -/

/-- Rational enclosure of `M/t` from natural-number inequalities. -/
lemma ratio_bounds_of_nat {M t a b c : ℕ} (ht : 0 < t) (hc : 0 < c)
    (h1 : a * t < M * c) (h2 : M * c < b * t) :
    (a : ℝ) / c < (M : ℝ) / t ∧ (M : ℝ) / t < (b : ℝ) / c := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  constructor
  · rw [div_lt_div_iff₀ hc' ht']; exact_mod_cast h1
  · rw [div_lt_div_iff₀ ht' hc']; exact_mod_cast h2

/-- Certificate for upper bounds: `M·10¹⁰ < t·(C·6931471803)` gives `M/t < C log 2`. -/
lemma log2_certificate_upper {M t C : ℕ} (ht : 0 < t)
    (h : M * 10 ^ 10 < t * (C * 6931471803)) : (M : ℝ) / t < C * Real.log 2 := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have h' : (M : ℝ) * 10 ^ 10 < t * (C * 6931471803) := by exact_mod_cast h
  have hlog := Real.log_two_gt_d9
  rw [div_lt_iff₀ ht']
  have hC : (0 : ℝ) ≤ C := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hlog.le (mul_nonneg hC ht'.le)]

lemma primorial_11 : primorial 11 = 2310 := by
  rw [primorial_eq_prod_primesLE, Kdep.primesLE_eq_trial (by norm_num)]; decide +kernel

lemma primorial_12 : primorial 12 = 2310 := by
  rw [primorial_eq_prod_primesLE, Kdep.primesLE_eq_trial (by norm_num)]; decide +kernel

lemma totient_2310 : Nat.totient 2310 = 480 := by
  rw [← primorial_11, Kdep.totient_primorial, Kdep.primesLE_eq_trial (by norm_num)]
  decide +kernel

/-- `lem:Kdep-numerics`(i): `M₁₁/φ(M₁₁) = 2310/480 = 4.8125`. -/
theorem ratio_primorial_11 : (primorial 11 : ℝ) / Nat.totient (primorial 11) = 4.8125 := by
  rw [primorial_11, totient_2310]; norm_num

theorem ratio_primorial_12 : (primorial 12 : ℝ) / Nat.totient (primorial 12) = 4.8125 := by
  rw [primorial_12, totient_2310]; norm_num

/-- `lem:Kdep-numerics`(i): `5.21354 < M₁₃/φ(M₁₃) < 5.21355` (`30030/5760 = 5.213541…`). -/
theorem ratio_primorial_13_bounds :
    (5.21354 : ℝ) < (primorial 13 : ℝ) / Nat.totient (primorial 13) ∧
      (primorial 13 : ℝ) / Nat.totient (primorial 13) < 5.21355 := by
  rw [Kdep.primorial_13, Kdep.totient_30030]; norm_num

/-- `γ > 0.57526`, from Mathlib's `H₂₅₅ − log 256 < γ` with `H₂₅₅` computed exactly. -/
theorem gamma_gt : 0.57526 < Real.eulerMascheroniConstant := by
  have h1 := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 255
  simp only [Real.eulerMascheroniSeq] at h1
  have hH : (61204387 / 10000000 : ℚ) < harmonic 255 := by decide +kernel
  have hH' : (61204387 / 10000000 : ℝ) < ((harmonic 255 : ℚ) : ℝ) := by
    have := (Rat.cast_lt (K := ℝ)).2 hH
    generalize harmonic 255 = H at this ⊢
    have e : ((61204387 / 10000000 : ℚ) : ℝ) = 61204387 / 10000000 := by push_cast; ring
    rwa [e] at this
  have hlog : Real.log (((255 : ℕ) : ℝ) + 1) = 8 * Real.log 2 := by
    rw [show ((255 : ℕ) : ℝ) + 1 = 2 ^ 8 by norm_num, Real.log_pow]; norm_num
  rw [hlog] at h1
  have := Real.log_two_lt_d9
  linarith

theorem exp_gamma_gt : 1.7775 < eγ := by
  have h := Real.sum_le_exp_of_nonneg (x := 0.57526) (by norm_num) 8
  have h2 : Real.exp 0.57526 < eγ := Real.exp_lt_exp.2 gamma_gt
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  linarith

/-- Enclosure `4.928 < 4e^γ log 2 < 4.95` (true value `4.9381813…`), from Mathlib's bounds
`H_n − log(n+1) < γ < H_n − log n` at `n = 255, 256`. -/
theorem four_exp_gamma_log_two_bounds :
    4.928 < 4 * eγ * Real.log 2 ∧ 4 * eγ * Real.log 2 < 4.95 := by
  refine ⟨?_, Kdep.four_exp_gamma_log_two_lt⟩
  have h1 := exp_gamma_gt
  have h2 := Real.log_two_gt_d9
  have := mul_lt_mul'' h1 h2 (by norm_num) (by norm_num)
  linarith

/-- `lem:Kdep-numerics`(i): `M₁₁/φ(M₁₁) = 4.8125 < 4e^γ log 2`. -/
theorem ratio_11_lt :
    (primorial 11 : ℝ) / Nat.totient (primorial 11) < 4 * eγ * Real.log 2 := by
  rw [ratio_primorial_11]; linarith [four_exp_gamma_log_two_bounds.1]

/-- `lem:Kdep-numerics`(i): `M₁₃/φ(M₁₃) > 4e^γ log 2`. -/
theorem ratio_13_gt :
    4 * eγ * Real.log 2 < (primorial 13 : ℝ) / Nat.totient (primorial 13) := by
  rw [Kdep.primorial_13]; exact Kdep.four_exp_gamma_log_two_lt_ratio_30030

/-- `19 log 2 = 13.16979…` and `20 log 2 = 13.86294…`. -/
theorem log_two_mul_bounds :
    (13.16979 : ℝ) < 19 * Real.log 2 ∧ 19 * Real.log 2 < 13.16980 ∧
      (13.86294 : ℝ) < 20 * Real.log 2 ∧ 20 * Real.log 2 < 13.86295 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num at h1 h2 ⊢ <;> linarith

/-- `lem:Kdep-numerics`(ii): `13.17603 < M₁₅₈₃/φ(M₁₅₈₃) < 13.17604`. -/
theorem ratio_primorial_1583_bounds :
    (13.17603 : ℝ) < (primorial 1583 : ℝ) / Nat.totient (primorial 1583) ∧
      (primorial 1583 : ℝ) / Nat.totient (primorial 1583) < 13.17604 := by
  have h := ratio_bounds_of_nat (M := primorial 1583) (t := Nat.totient (primorial 1583))
    (a := 1317603) (b := 1317604) (c := 100000) (Nat.totient_pos.2 (primorial_pos _))
    (by norm_num)
    (by rw [Kdep.totient_primorial, primorial_eq_prod_primesLE,
          Kdep.primesLE_eq_trial (by norm_num)]; decide +kernel)
    (by rw [Kdep.totient_primorial, primorial_eq_prod_primesLE,
          Kdep.primesLE_eq_trial (by norm_num)]; decide +kernel)
  generalize (primorial 1583 : ℝ) = M at h ⊢
  generalize (Nat.totient (primorial 1583) : ℝ) = t at h ⊢
  norm_num at h ⊢; exact h

/-- `lem:Kdep-numerics`(ii): `13.16770 < M₁₅₇₉/φ(M₁₅₇₉) < 13.16771`. -/
theorem ratio_primorial_1579_bounds :
    (13.16770 : ℝ) < (primorial 1579 : ℝ) / Nat.totient (primorial 1579) ∧
      (primorial 1579 : ℝ) / Nat.totient (primorial 1579) < 13.16771 := by
  have h := ratio_bounds_of_nat (M := primorial 1579) (t := Nat.totient (primorial 1579))
    (a := 1316770) (b := 1316771) (c := 100000) (Nat.totient_pos.2 (primorial_pos _))
    (by norm_num)
    (by rw [Kdep.totient_primorial, primorial_eq_prod_primesLE,
          Kdep.primesLE_eq_trial (by norm_num)]; decide +kernel)
    (by rw [Kdep.totient_primorial, primorial_eq_prod_primesLE,
          Kdep.primesLE_eq_trial (by norm_num)]; decide +kernel)
  generalize (primorial 1579 : ℝ) = M at h ⊢
  generalize (Nat.totient (primorial 1579) : ℝ) = t at h ⊢
  norm_num at h ⊢; exact h

/-- `lem:Kdep-numerics`(iii): `13.86402 < M₂₃₅₁/φ(M₂₃₅₁) < 13.86403`. -/
theorem ratio_primorial_2351_bounds :
    (13.86402 : ℝ) < (primorial 2351 : ℝ) / Nat.totient (primorial 2351) ∧
      (primorial 2351 : ℝ) / Nat.totient (primorial 2351) < 13.86403 := by
  have h := ratio_bounds_of_nat (M := primorial 2351) (t := Nat.totient (primorial 2351))
    (a := 1386402) (b := 1386403) (c := 100000) (Nat.totient_pos.2 (primorial_pos _))
    (by norm_num)
    (by rw [Kdep.totient_primorial, primorial_eq_prod_primesLE,
          Kdep.primesLE_eq_trial (by norm_num)]; decide +kernel)
    (by rw [Kdep.totient_primorial, primorial_eq_prod_primesLE,
          Kdep.primesLE_eq_trial (by norm_num)]; decide +kernel)
  generalize (primorial 2351 : ℝ) = M at h ⊢
  generalize (Nat.totient (primorial 2351) : ℝ) = t at h ⊢
  norm_num at h ⊢; exact h

/-- `lem:Kdep-numerics`(iii): `13.85813 < M₂₃₄₇/φ(M₂₃₄₇) < 13.85814`. -/
theorem ratio_primorial_2347_bounds :
    (13.85813 : ℝ) < (primorial 2347 : ℝ) / Nat.totient (primorial 2347) ∧
      (primorial 2347 : ℝ) / Nat.totient (primorial 2347) < 13.85814 := by
  have h := ratio_bounds_of_nat (M := primorial 2347) (t := Nat.totient (primorial 2347))
    (a := 1385813) (b := 1385814) (c := 100000) (Nat.totient_pos.2 (primorial_pos _))
    (by norm_num)
    (by rw [Kdep.totient_primorial, primorial_eq_prod_primesLE,
          Kdep.primesLE_eq_trial (by norm_num)]; decide +kernel)
    (by rw [Kdep.totient_primorial, primorial_eq_prod_primesLE,
          Kdep.primesLE_eq_trial (by norm_num)]; decide +kernel)
  generalize (primorial 2347 : ℝ) = M at h ⊢
  generalize (Nat.totient (primorial 2347) : ℝ) = t at h ⊢
  norm_num at h ⊢; exact h

lemma ratio_primorial_1582_lt :
    (primorial 1582 : ℝ) / Nat.totient (primorial 1582) < 19 * Real.log 2 := by
  have h := log2_certificate_upper (M := primorial 1582) (t := Nat.totient (primorial 1582))
    (C := 19) (Nat.totient_pos.2 (primorial_pos _)) (by
      rw [Kdep.totient_primorial, primorial_eq_prod_primesLE,
        Kdep.primesLE_eq_trial (by norm_num)]
      decide +kernel)
  rwa [Nat.cast_ofNat] at h

lemma ratio_primorial_2350_lt :
    (primorial 2350 : ℝ) / Nat.totient (primorial 2350) < 20 * Real.log 2 := by
  have h := log2_certificate_upper (M := primorial 2350) (t := Nat.totient (primorial 2350))
    (C := 20) (Nat.totient_pos.2 (primorial_pos _)) (by
      rw [Kdep.totient_primorial, primorial_eq_prod_primesLE,
        Kdep.primesLE_eq_trial (by norm_num)]
      decide +kernel)
  rwa [Nat.cast_ofNat] at h

/-- `lem:Kdep-numerics`(ii): `M₁₅₇₉/φ(M₁₅₇₉) < 19 log 2`. -/
theorem ratio_primorial_1579_lt :
    (primorial 1579 : ℝ) / Nat.totient (primorial 1579) < 19 * Real.log 2 :=
  lt_of_le_of_lt (ratio_primorial_mono (by norm_num)) ratio_primorial_1582_lt

/-- `lem:Kdep-numerics`(iii): `M₂₃₄₇/φ(M₂₃₄₇) < 20 log 2`. -/
theorem ratio_primorial_2347_lt :
    (primorial 2347 : ℝ) / Nat.totient (primorial 2347) < 20 * Real.log 2 :=
  lt_of_le_of_lt (ratio_primorial_mono (by norm_num)) ratio_primorial_2350_lt

/-- `lem:Kdep-numerics`, last sentence: `y = 13` is the least `y` with `M_y/φ(M_y) > 4e^γ log 2`. -/
theorem least_y_13 :
    ∀ y < 13, (primorial y : ℝ) / Nat.totient (primorial y) < 4 * eγ * Real.log 2 := by
  intro y hy
  calc (primorial y : ℝ) / Nat.totient (primorial y)
      ≤ (primorial 12 : ℝ) / Nat.totient (primorial 12) := ratio_primorial_mono (by omega)
    _ = 4.8125 := ratio_primorial_12
    _ < 4 * eγ * Real.log 2 := by linarith [four_exp_gamma_log_two_bounds.1]

/-- `lem:Kdep-numerics`, last sentence: `y = 1583` is the least `y` with
`M_y/φ(M_y) > 19 log 2`. -/
theorem least_y_1583 :
    ∀ y < 1583, (primorial y : ℝ) / Nat.totient (primorial y) < 19 * Real.log 2 :=
  fun _ hy => lt_of_le_of_lt (ratio_primorial_mono (by omega)) ratio_primorial_1582_lt

/-- `lem:Kdep-numerics`, last sentence: `y = 2351` is the least `y` with
`M_y/φ(M_y) > 20 log 2`. -/
theorem least_y_2351 :
    ∀ y < 2351, (primorial y : ℝ) / Nat.totient (primorial y) < 20 * Real.log 2 :=
  fun _ hy => lt_of_le_of_lt (ratio_primorial_mono (by omega)) ratio_primorial_2350_lt

/-! ## `prop:corrected` and `rem:Kdep-lemma81` (conditional on [Ra26, Thm 2.4]) -/

/-- Chebyshev: for `𝒫* ⊂ [√N, N]`, `|𝒫*| log N ≤ 2 log 4 · N` (each `log p ≥ ½ log N`, and
`∑ log p ≤ θ(N) ≤ N log 4`, `Chebyshev.theta_le_log4_mul_x`). -/
lemma card_mul_log_le (N : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ N ≤ p * p ∧ p ≤ N) :
    (P.card : ℝ) * Real.log N ≤ 2 * Real.log 4 * N := by
  have hsub : P ⊆ (Finset.Ioc 0 ⌊(N : ℝ)⌋₊).filter Nat.Prime := by
    intro p hp
    obtain ⟨hpr, -, hpN⟩ := hP p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.floor_natCast]
    exact ⟨⟨hpr.pos, hpN⟩, hpr⟩
  have hθ : ∑ p ∈ P, Real.log p ≤ Chebyshev.theta N := by
    unfold Chebyshev.theta
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro p _ _; exact Real.log_natCast_nonneg p
  have hθ4 := Chebyshev.theta_le_log4_mul_x (x := (N : ℝ)) (by positivity)
  have hlog : ∀ p ∈ P, Real.log N ≤ 2 * Real.log p := by
    intro p hp
    obtain ⟨hpr, hNp, -⟩ := hP p hp
    rcases Nat.eq_zero_or_pos N with h0 | hNpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      have := Real.log_natCast_nonneg p
      linarith
    · have hle : (N : ℝ) ≤ (p : ℝ) ^ 2 := by
        have : N ≤ p ^ 2 := by rw [sq]; exact hNp
        exact_mod_cast this
      calc Real.log N ≤ Real.log ((p : ℝ) ^ 2) := Real.log_le_log (by positivity) hle
        _ = 2 * Real.log p := by rw [Real.log_pow]; norm_num
  calc (P.card : ℝ) * Real.log N = ∑ _p ∈ P, Real.log N := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ P, 2 * Real.log p := Finset.sum_le_sum hlog
    _ = 2 * ∑ p ∈ P, Real.log p := by rw [Finset.mul_sum]
    _ ≤ 2 * Real.log 4 * N := by linarith

/-- In Ramaré's setting, `K ≥ 1/(2 log 4) > 1/38`. -/
lemma Kpar_ge (N : ℕ) (hN : 2 ≤ N) (P : Finset ℕ) (hP : Kdep.RamareSetting N P) :
    1 / (2 * Real.log 4) ≤ Kdep.Kpar P N := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlogN : 0 < Real.log N := Real.log_pos (by linarith)
  have hc : (2 : ℝ) ≤ P.card := by exact_mod_cast hP.1
  have hpos : 0 < (P.card : ℝ) * Real.log N := by positivity
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have h := card_mul_log_le N P hP.2
  unfold Kdep.Kpar
  rw [div_le_div_iff₀ (by positivity) hpos]
  linarith

lemma log_four_lt : Real.log 4 < 1.3863 := by
  have h : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [h]; linarith [Real.log_two_lt_d9]

/-- The coefficients `u_p = 1_{𝒫*}(p)` turn Ramaré's sum into `T(x)`. -/
lemma sum_indicator_eq_T (N : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≤ N) (x : ℝ) :
    ∑ p ∈ Nat.primesLE ⌊(N : ℝ)⌋₊, (if p ∈ P then (1 : ℂ) else 0) * eC (x * p) = T P x := by
  have hsub : P ⊆ Nat.primesLE ⌊(N : ℝ)⌋₊ := by
    intro p hp
    rw [Nat.floor_natCast]
    exact Nat.mem_primesLE.2 ⟨(hP p hp).2, (hP p hp).1⟩
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hsub]
  rfl

lemma sum_indicator_norm_sq (N : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≤ N) :
    ∑ p ∈ Nat.primesLE ⌊(N : ℝ)⌋₊, ‖(if p ∈ P then (1 : ℂ) else 0)‖ ^ 2 = P.card := by
  have hsub : P ⊆ Nat.primesLE ⌊(N : ℝ)⌋₊ := by
    intro p hp
    rw [Nat.floor_natCast]
    exact Nat.mem_primesLE.2 ⟨(hP p hp).2, (hP p hp).1⟩
  have : ∀ p, ‖(if p ∈ P then (1 : ℂ) else 0)‖ ^ 2 = if p ∈ P then (1 : ℝ) else 0 := by
    intro p; split_ifs <;> simp
  simp only [this]
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hsub]
  simp

/-- **Markov step** of `prop:corrected`: if `∑_{x∈X} |T(x)|² ≤ c (N + δ⁻¹)/log N · log(2|X|) |𝒫*|`
and every `x ∈ X` is an `A`-cusp, then `|X| ≤ c A'² log(2|X|)`, `A'² = A²K(1 + (Nδ)⁻¹)`. -/
lemma cusp_markov (c : ℝ) {N : ℕ} (hN : 2 ≤ N) {P : Finset ℕ} (hP : 1 ≤ P.card) {δ A : ℝ}
    (hδ : 0 < δ) (hA : 1 ≤ A) {X : Finset ℝ} (hc : ∀ x ∈ X, IsCusp P A x)
    (hLS : ∑ x ∈ X, ‖T P x‖ ^ 2 ≤
      c * (((N : ℝ) + δ⁻¹) / Real.log N) * Real.log (2 * X.card) * P.card) :
    (X.card : ℝ) ≤ c * (A ^ 2 * Kdep.Kpar P N * (1 + 1 / (N * δ))) * Real.log (2 * X.card) := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : 0 < Real.log N := Real.log_pos (by linarith)
  have hPpos : (0 : ℝ) < P.card := by exact_mod_cast hP
  have hApos : 0 < A := by linarith
  have hu0 : 0 < (P.card : ℝ) / A := by positivity
  have hlow : (X.card : ℝ) * ((P.card : ℝ) / A) ^ 2 ≤ ∑ x ∈ X, ‖T P x‖ ^ 2 := by
    have : ∑ _x ∈ X, ((P.card : ℝ) / A) ^ 2 ≤ ∑ x ∈ X, ‖T P x‖ ^ 2 :=
      Finset.sum_le_sum (fun x hx => pow_le_pow_left₀ hu0.le (hc x hx) 2)
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  have hid : c * (((N : ℝ) + δ⁻¹) / Real.log N) * Real.log (2 * X.card) * P.card =
      (c * (A ^ 2 * Kdep.Kpar P N * (1 + 1 / (N * δ))) * Real.log (2 * X.card)) *
        ((P.card : ℝ) / A) ^ 2 := by
    unfold Kdep.Kpar
    field_simp
  rw [hid] at hLS
  exact le_of_mul_le_mul_right (hlow.trans hLS) (by positivity)

/-- Solving `R ≤ a log(2R)`: `R ≤ e/(e−1) · a log(2a)` (via `log L ≤ L/e`). -/
lemma solve_R_le (a R : ℝ) (ha : 0 < a) (hR : 0 < R) (h : R ≤ a * Real.log (2 * R)) :
    R ≤ Real.exp 1 / (Real.exp 1 - 1) * a * Real.log (2 * a) := by
  set L := R / a with hLdef
  have hL : 0 < L := div_pos hR ha
  have hRL : R = a * L := by rw [hLdef]; field_simp
  have h1 : Real.log (2 * R) = Real.log (2 * a) + Real.log L := by
    rw [hRL, ← mul_assoc, Real.log_mul (by positivity) hL.ne']
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have he1 : 1 < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
  have h2 : Real.log L ≤ L / Real.exp 1 := by
    have := Real.log_le_sub_one_of_pos (div_pos hL he0)
    rw [Real.log_div hL.ne' he0.ne', Real.log_exp] at this
    linarith
  have h3 : L ≤ Real.log (2 * a) + L / Real.exp 1 := by
    have h' : a * L ≤ a * (Real.log (2 * a) + Real.log L) := by rw [← hRL, ← h1]; exact h
    have := le_of_mul_le_mul_left h' ha
    linarith
  have h4 : L ≤ Real.exp 1 / (Real.exp 1 - 1) * Real.log (2 * a) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    have h5 := mul_le_mul_of_nonneg_left (show L - L / Real.exp 1 ≤ Real.log (2 * a) by linarith)
      he0.le
    have e : Real.exp 1 * (L - L / Real.exp 1) = L * (Real.exp 1 - 1) := by field_simp
    linarith
  rw [hRL]
  calc a * L ≤ a * (Real.exp 1 / (Real.exp 1 - 1) * Real.log (2 * a)) :=
        mul_le_mul_of_nonneg_left h4 ha.le
    _ = Real.exp 1 / (Real.exp 1 - 1) * a * Real.log (2 * a) := by ring

/-- `19e/(e − 1) = 30.0575… < 30.07`. -/
lemma nineteen_e_lt : 19 * (Real.exp 1 / (Real.exp 1 - 1)) < 30.07 := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  rw [div_eq_mul_inv, ← mul_assoc, ← div_eq_mul_inv, div_lt_iff₀ (by linarith)]
  linarith

/-- The `R`-bound from a large sieve inequality `∑_x |T(x)|² ≤ c (N + δ⁻¹)/log N · log(2|X|) |𝒫*|`
(used with `c = 19`, Ramaré's explicit constant, and with `c = 4e^γ + η`). -/
lemma ls_cusp_bound (c : ℝ) (N : ℕ) (hN : 2 ≤ N) (P : Finset ℕ) (hP : Kdep.RamareSetting N P)
    (δ A : ℝ) (hδ : 0 < δ) (hA : 1 ≤ A) (X : Finset ℝ) (hc : ∀ x ∈ X, IsCusp P A x)
    (hLS : ∑ x ∈ X, ‖∑ p ∈ Nat.primesLE ⌊(N : ℝ)⌋₊,
        (if p ∈ P then (1 : ℂ) else 0) * eC (x * p)‖ ^ 2 ≤
      c * (((N : ℝ) + δ⁻¹) / Real.log N) * Real.log (2 * X.card) *
        ∑ p ∈ Nat.primesLE ⌊(N : ℝ)⌋₊, ‖(if p ∈ P then (1 : ℂ) else 0)‖ ^ 2) :
    (X.card : ℝ) ≤ c * (A ^ 2 * Kdep.Kpar P N * (1 + 1 / (N * δ))) * Real.log (2 * X.card) := by
  have hP' : ∀ p ∈ P, p.Prime ∧ p ≤ N := fun p hp => ⟨(hP.2 p hp).1, (hP.2 p hp).2.2⟩
  simp only [sum_indicator_eq_T N P hP', sum_indicator_norm_sq N P hP'] at hLS
  exact cusp_markov c hN (by have := hP.1; omega) hδ hA hc hLS

/-- **`prop:corrected`** (conditional on [Ra26, Thm 2.4] with its explicit constant `19`):
for `N ≥ 10⁴`, `δ > 0`, `A ≥ 1` and a `δ`-well spaced set `X` of `A`-cusps with `R = |X|`,
`R ≤ 19 A'² log(2R)` and `R < 30.07 A'² log(38 A'²)`, `A'² = A²K(1 + (Nδ)⁻¹)`.
The case `X = ∅` of the strict inequality uses `38 A'² ≥ 38 K > 1` (Chebyshev, `Kpar_ge`). -/
theorem prop_corrected (H_Ra24 : Hyp.RamareThm24Explicit) (N : ℕ) (hN : 10 ^ 4 ≤ N)
    (P : Finset ℕ) (hP : Kdep.RamareSetting N P) (δ A : ℝ) (hδ : 0 < δ) (hA : 1 ≤ A)
    (X : Finset ℝ) (hX : WellSpaced δ X) (hc : ∀ x ∈ X, IsCusp P A x) :
    (X.card : ℝ) ≤ 19 * (A ^ 2 * Kdep.Kpar P N * (1 + 1 / (N * δ))) * Real.log (2 * X.card) ∧
    (X.card : ℝ) < 30.07 * (A ^ 2 * Kdep.Kpar P N * (1 + 1 / (N * δ))) *
        Real.log (38 * (A ^ 2 * Kdep.Kpar P N * (1 + 1 / (N * δ)))) := by
  have hN2 : 2 ≤ N := by omega
  have h1 := ls_cusp_bound 19 N hN2 P hP δ A hδ hA X hc
    (H_Ra24 N δ (by exact_mod_cast hN) hδ X hX _)
  refine ⟨h1, ?_⟩
  set S := A ^ 2 * Kdep.Kpar P N * (1 + 1 / (N * δ)) with hS
  have hK := Kpar_ge N hN2 P hP
  have hlog4 := log_four_lt
  have hlog4' : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hNpos : (0 : ℝ) < N := by positivity
  have hA2 : 1 ≤ A ^ 2 := one_le_pow₀ hA
  have hK0 : 0 < Kdep.Kpar P N := lt_of_lt_of_le (by positivity) hK
  have hfac : 1 ≤ 1 + 1 / (N * δ) := by
    have : 0 ≤ 1 / (N * δ) := by positivity
    linarith
  have hSK : Kdep.Kpar P N ≤ S := by
    rw [hS]
    calc Kdep.Kpar P N = 1 * Kdep.Kpar P N * 1 := by ring
      _ ≤ A ^ 2 * Kdep.Kpar P N * (1 + 1 / (N * δ)) := by gcongr
  have hS38 : 1 < 38 * S := by
    have h1' : (1 : ℝ) / (2 * 1.3863) < 1 / (2 * Real.log 4) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have e : (1 : ℝ) / (2 * 1.3863) = 10000 / 27726 := by norm_num
    linarith
  have hS0 : 0 < S := by linarith
  have hlogS : 0 < Real.log (38 * S) := Real.log_pos hS38
  rcases Nat.eq_zero_or_pos X.card with h0 | hpos
  · rw [h0, Nat.cast_zero]; positivity
  · have hR : (0 : ℝ) < X.card := by exact_mod_cast hpos
    have h2 := solve_R_le (19 * S) X.card (by positivity) hR h1
    rw [show 2 * (19 * S) = 38 * S by ring] at h2
    have h3 := nineteen_e_lt
    have hpos' : 0 < S * Real.log (38 * S) := by positivity
    calc (X.card : ℝ) ≤ Real.exp 1 / (Real.exp 1 - 1) * (19 * S) * Real.log (38 * S) := h2
      _ = 19 * (Real.exp 1 / (Real.exp 1 - 1)) * (S * Real.log (38 * S)) := by ring
      _ < 30.07 * (S * Real.log (38 * S)) := by gcongr
      _ = 30.07 * S * Real.log (38 * S) := by ring

/-- **`rem:Kdep-lemma81`** (`δ = 1/N`, conditional on [Ra26, Thm 2.4]):
`ℛ(𝒫*, A) < 60.14 A²K log(76 A²K)`. -/
theorem prop_corrected_one_over_N (H_Ra24 : Hyp.RamareThm24Explicit) (N : ℕ) (hN : 10 ^ 4 ≤ N)
    (P : Finset ℕ) (hP : Kdep.RamareSetting N P) (A : ℝ) (hA : 1 ≤ A)
    (X : Finset ℝ) (hX : WellSpaced (1 / N) X) (hc : ∀ x ∈ X, IsCusp P A x) :
    (X.card : ℝ) < 60.14 * A ^ 2 * Kdep.Kpar P N * Real.log (76 * A ^ 2 * Kdep.Kpar P N) := by
  have hNpos : (0 : ℝ) < N := by
    have : (10 : ℝ) ^ 4 ≤ N := by exact_mod_cast hN
    linarith
  have h := (prop_corrected H_Ra24 N hN P hP (1 / N) A (by positivity) hA X hX hc).2
  have e : (1 : ℝ) + 1 / (N * (1 / N)) = 2 := by field_simp; norm_num
  rw [e, show 38 * (A ^ 2 * Kdep.Kpar P N * 2) = 76 * A ^ 2 * Kdep.Kpar P N by ring] at h
  calc (X.card : ℝ) < 30.07 * (A ^ 2 * Kdep.Kpar P N * 2) *
        Real.log (76 * A ^ 2 * Kdep.Kpar P N) := h
    _ = 60.14 * A ^ 2 * Kdep.Kpar P N * Real.log (76 * A ^ 2 * Kdep.Kpar P N) := by ring

/-- `a + c log log S ≤ b log S` for all large `S` (`b > 0`, `c ≥ 0`). -/
lemma eventually_add_loglog_le (a b c : ℝ) (hb : 0 < b) (hc : 0 ≤ c) :
    ∀ᶠ S : ℝ in atTop, a + c * Real.log (Real.log S) ≤ b * Real.log S := by
  have hlo := (Real.isLittleO_log_id_atTop.comp_tendsto Real.tendsto_log_atTop).def
    (c := b / (2 * (c + 1))) (by positivity)
  have hlarge := Real.tendsto_log_atTop.eventually_ge_atTop (2 * |a| / b)
  have hpos := Real.tendsto_log_atTop.eventually_ge_atTop 0
  filter_upwards [hlo, hlarge, hpos] with S h1 h2 h3
  simp only [Function.comp, id, Real.norm_eq_abs, abs_of_nonneg h3] at h1
  have h4 : c * Real.log (Real.log S) ≤ c * (b / (2 * (c + 1)) * Real.log S) :=
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans h1) hc
  have h5 : c * (b / (2 * (c + 1)) * Real.log S) ≤ b / 2 * Real.log S := by
    have : c / (c + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have e : c * (b / (2 * (c + 1)) * Real.log S) = (c / (c + 1)) * (b / 2 * Real.log S) := by
      field_simp
    rw [e]
    have : 0 ≤ b / 2 * Real.log S := by positivity
    nlinarith
  have h6 : a ≤ b / 2 * Real.log S := by
    have := le_abs_self a
    have : 2 * |a| / b * b = 2 * |a| := by field_simp
    nlinarith
  linarith

/-- **`prop:corrected`, asymptotic part** (conditional on [Ra26, Thm 2.4], both parts):
`R ≤ (4e^γ + o(1)) A'² log(A'²)` as `N → ∞` and `A' → ∞`, uniformly in `𝒫*`, `δ`, `A`. -/
theorem prop_corrected_asymp (H_Ra24 : Hyp.RamareThm24Explicit)
    (H_Ra24' : Hyp.RamareThm24Asymptotic) :
    ∀ ε : ℝ, 0 < ε → ∃ N₁ : ℕ, ∃ T : ℝ, ∀ N : ℕ, N₁ ≤ N → ∀ P, Kdep.RamareSetting N P →
      ∀ δ A : ℝ, 0 < δ → 1 ≤ A → T ≤ A ^ 2 * Kdep.Kpar P N * (1 + 1 / (N * δ)) →
      ∀ X : Finset ℝ, WellSpaced δ X → (∀ x ∈ X, IsCusp P A x) →
        (X.card : ℝ) ≤ (4 * eγ + ε) * (A ^ 2 * Kdep.Kpar P N * (1 + 1 / (N * δ))) *
          Real.log (A ^ 2 * Kdep.Kpar P N * (1 + 1 / (N * δ))) := by
  intro ε hε
  have hE : 1 ≤ eγ := Real.one_le_exp (by linarith [Real.one_half_lt_eulerMascheroniConstant])
  obtain ⟨N₁', R₁, hasym⟩ := H_Ra24' (ε / 2) (by linarith)
  -- `(4e^γ + ε/2) log(60.14 log(38 S)) ≤ (ε/2) log S` for large `S`
  have hev : ∀ᶠ S : ℝ in atTop, (4 * eγ + ε / 2) * Real.log (60.14 * Real.log (38 * S)) ≤
      ε / 2 * Real.log S := by
    filter_upwards [eventually_add_loglog_le ((4 * eγ + ε / 2) * Real.log 120.28) (ε / 2)
      (4 * eγ + ε / 2) (by linarith) (by positivity), eventually_ge_atTop 38] with S h1 h2
    have hlogS : Real.log 38 ≤ Real.log S := Real.log_le_log (by norm_num) h2
    have hlog38 : 0 < Real.log 38 := Real.log_pos (by norm_num)
    have hS0 : 0 < Real.log S := by linarith
    have hl38S : Real.log (38 * S) = Real.log 38 + Real.log S :=
      Real.log_mul (by norm_num) (by linarith)
    have hlog38' : 1 < Real.log 38 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have := Real.exp_one_lt_d9; linarith
    have hA1 : 0 < 60.14 * Real.log (38 * S) := by rw [hl38S]; positivity
    have hA2 : 60.14 * Real.log (38 * S) ≤ 120.28 * Real.log S := by rw [hl38S]; linarith
    have hA3 : Real.log (60.14 * Real.log (38 * S)) ≤ Real.log 120.28 + Real.log (Real.log S) := by
      rw [← Real.log_mul (by norm_num) hS0.ne']
      exact Real.log_le_log hA1 hA2
    have : (4 * eγ + ε / 2) * Real.log (60.14 * Real.log (38 * S)) ≤
        (4 * eγ + ε / 2) * (Real.log 120.28 + Real.log (Real.log S)) :=
      mul_le_mul_of_nonneg_left hA3 (by positivity)
    linarith
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.1 hev
  refine ⟨max ⌈N₁'⌉₊ (10 ^ 4), max (max T₀ 38) (max R₁ 1), ?_⟩
  intro N hN P hP δ A hδ hA hT X hX hc
  have hN4 : 10 ^ 4 ≤ N := le_trans (le_max_right _ _) hN
  have hN1 : N₁' ≤ (N : ℝ) := (Nat.le_ceil N₁').trans (by exact_mod_cast le_trans (le_max_left _ _) hN)
  have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  set S := A ^ 2 * Kdep.Kpar P N * (1 + 1 / (N * δ)) with hS
  have hS38 : 38 ≤ S := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hST0 : T₀ ≤ S := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hSR : max R₁ 1 ≤ S := le_trans (le_max_right _ _) hT
  have hlogS1 : 1 ≤ Real.log S := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  have hS0 : 0 < S := by linarith
  have hRHS : S ≤ (4 * eγ + ε) * S * Real.log S := by
    have h1 : S ≤ S * Real.log S := by nlinarith
    have h2 : S * Real.log S ≤ (4 * eγ + ε) * (S * Real.log S) := by
      have : 1 ≤ 4 * eγ + ε := by linarith
      have : 0 ≤ S * Real.log S := by positivity
      nlinarith
    linarith [mul_assoc (4 * eγ + ε) S (Real.log S)]
  rcases Nat.eq_zero_or_pos X.card with h0 | hpos
  · rw [h0, Nat.cast_zero]; linarith
  by_cases hR : R₁ ≤ X.card
  · have hR1 : (1 : ℝ) ≤ X.card := by exact_mod_cast hpos
    have h1 := ls_cusp_bound (4 * eγ + ε / 2) N (by omega) P hP δ A hδ hA X hc
      (hasym N δ hN1 hNreal hδ X hX hR _)
    have h2 := (prop_corrected H_Ra24 N hN4 P hP δ A hδ hA X hX hc).2
    rw [← hS] at h1 h2
    have hl38 : 0 < Real.log (38 * S) := Real.log_pos (by linarith)
    have h3 : Real.log (2 * X.card) ≤ Real.log S + Real.log (60.14 * Real.log (38 * S)) := by
      rw [← Real.log_mul hS0.ne' (by positivity)]
      apply Real.log_le_log (by positivity)
      nlinarith
    have h4 := hT₀ S hST0
    have hc0 : 0 ≤ 4 * eγ + ε / 2 := by positivity
    calc (X.card : ℝ) ≤ (4 * eγ + ε / 2) * S * Real.log (2 * X.card) := h1
      _ ≤ (4 * eγ + ε / 2) * S * (Real.log S + Real.log (60.14 * Real.log (38 * S))) := by
          gcongr
      _ = S * ((4 * eγ + ε / 2) * Real.log S +
            (4 * eγ + ε / 2) * Real.log (60.14 * Real.log (38 * S))) := by ring
      _ ≤ S * ((4 * eγ + ε / 2) * Real.log S + ε / 2 * Real.log S) := by gcongr
      _ = (4 * eγ + ε) * S * Real.log S := by ring
  · have : (X.card : ℝ) < S := lt_of_lt_of_le (not_le.1 hR) (le_trans (le_max_left _ _) hSR)
    linarith

/-! ## `lem:Kdep-gcd` -/

/-- `lem:Kdep-gcd`: every `p ∈ 𝒫*` satisfies `p ≡ p₀ (mod g)`, `g = gcd(𝒫* − 𝒫*)`. -/
theorem gcdDiff_modEq (P : Finset ℕ) {p₀ : ℕ} (hp₀ : p₀ ∈ P) {p : ℕ} (hp : p ∈ P) :
    p ≡ p₀ [MOD gcdDiff P p₀] :=
  Nat.modEq_iff_dvd.2 (gcdDiff_dvd_sub P p₀ hp₀ hp)

/-- `lem:Kdep-gcd`: `(p₀, g) = 1` when `𝒫*` consists of primes and `|𝒫*| ≥ 2`. -/
theorem gcdDiff_coprime (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (h2 : 2 ≤ P.card)
    {p₀ : ℕ} (hp₀ : p₀ ∈ P) : Nat.Coprime p₀ (gcdDiff P p₀) := by
  rw [Nat.Prime.coprime_iff_not_dvd (hP p₀ hp₀)]
  intro hdvd
  obtain ⟨p₁, hp₁, hne⟩ := Finset.exists_mem_ne (by omega : 1 < P.card) p₀
  have h1 : ((gcdDiff P p₀ : ℕ) : ℤ) ∣ (p₁ : ℤ) - p₀ := gcdDiff_dvd_sub P p₀ hp₁ hp₀
  have h2 : (p₀ : ℤ) ∣ (p₁ : ℤ) - p₀ := (Int.natCast_dvd_natCast.2 hdvd).trans h1
  have h3 : (p₀ : ℤ) ∣ (p₁ : ℤ) := by
    have := dvd_add h2 (dvd_refl (p₀ : ℤ))
    simpa using this
  have h4 : p₀ ∣ p₁ := Int.natCast_dvd_natCast.1 h3
  exact hne ((Nat.prime_dvd_prime_iff_eq (hP p₀ hp₀) (hP p₁ hp₁)).1 h4).symm

/-- `lem:Kdep-gcd`: `|𝒫*| − 1` distinct integers of `[1, N]` in one class mod `g` give
`(|𝒫*| − 1) g ≤ N − 1`. -/
lemma card_sub_one_mul_gcdDiff_le (N : ℕ) (P : Finset ℕ) (hPN : ∀ p ∈ P, 1 ≤ p ∧ p ≤ N)
    (p₀ : ℕ) :
    (P.card - 1) * gcdDiff P p₀ ≤ N - 1 := by
  set g := gcdDiff P p₀ with hgdef
  have hmaps : Set.MapsTo (fun p => (p - 1) / g) (P : Set ℕ) (Finset.range ((N - 1) / g + 1)) := by
    intro p hp
    simp only [Finset.coe_range, Set.mem_Iio]
    have := (hPN p hp).2
    have : (p - 1) / g ≤ (N - 1) / g := Nat.div_le_div_right (by omega)
    omega
  have hinj : Set.InjOn (fun p => (p - 1) / g) (P : Set ℕ) := by
    intro p hp p' hp' hpp
    simp only at hpp
    have hmod : (p - 1) % g = (p' - 1) % g := by
      have h := Nat.modEq_iff_dvd.2 (gcdDiff_dvd_sub P p₀ hp' hp)
      -- `h : p ≡ p' [MOD g]`
      have h1 := (hPN p hp).1
      have h2 := (hPN p' hp').1
      have : p - 1 ≡ p' - 1 [MOD g] := by
        rw [Nat.modEq_iff_dvd] at h ⊢
        have e : ((p' - 1 : ℕ) : ℤ) - ((p - 1 : ℕ) : ℤ) = (p' : ℤ) - p := by
          rw [Nat.cast_sub h1, Nat.cast_sub h2]; push_cast; ring
        rw [e]; exact h
      exact this
    have e1 := Nat.div_add_mod (p - 1) g
    have e2 := Nat.div_add_mod (p' - 1) g
    have h1 := (hPN p hp).1
    have h2 := (hPN p' hp').1
    have : p - 1 = p' - 1 := by rw [← e1, ← e2, hpp, hmod]
    omega
  have hcard := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Finset.card_range] at hcard
  calc (P.card - 1) * g ≤ ((N - 1) / g) * g := Nat.mul_le_mul_right _ (Nat.sub_le_iff_le_add.2 hcard)
    _ ≤ N - 1 := Nat.div_mul_le_self _ _

/-- `lem:Kdep-gcd`: `g < 2N/|𝒫*|` (no primality needed: `𝒫* ⊂ [1, N]`, `|𝒫*| ≥ 2`). -/
theorem gcdDiff_lt (N : ℕ) (P : Finset ℕ) (hPN : ∀ p ∈ P, 1 ≤ p ∧ p ≤ N) (h2 : 2 ≤ P.card)
    {p₀ : ℕ} (hp₀ : p₀ ∈ P) : (gcdDiff P p₀ : ℝ) < 2 * N / P.card := by
  obtain ⟨p₁, hp₁, hne⟩ := Finset.exists_mem_ne (by omega : 1 < P.card) p₀
  have hg := (gcdDiff_pos_le P hp₁ hne).1
  have h := card_sub_one_mul_gcdDiff_le N P hPN p₀
  have hN1 : 1 ≤ N := le_trans (hPN p₀ hp₀).1 (hPN p₀ hp₀).2
  have hc : (2 : ℝ) ≤ P.card := by exact_mod_cast h2
  rw [lt_div_iff₀ (by linarith)]
  -- `|P| g ≤ 2 (|P| − 1) g ≤ 2 (N − 1) < 2N`
  have h' : ((P.card - 1 : ℕ) : ℝ) * gcdDiff P p₀ ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast h
  rw [Nat.cast_sub (by omega), Nat.cast_sub hN1] at h'
  have hg' : (0 : ℝ) < gcdDiff P p₀ := by exact_mod_cast hg
  push_cast at h'
  nlinarith

/-- `lem:Kdep-gcd`, last claim: if `|𝒫*| ≥ N/(K log N)` then `g < 2K log N`. -/
theorem gcdDiff_lt_K (N : ℕ) (hN : 2 ≤ N) (K : ℝ) (hK : 0 < K) (P : Finset ℕ)
    (hset : Kdep.RamareSetting N P) (hcard : (N : ℝ) / (K * Real.log N) ≤ P.card)
    {p₀ : ℕ} (hp₀ : p₀ ∈ P) : (gcdDiff P p₀ : ℝ) < 2 * K * Real.log N := by
  have hPN : ∀ p ∈ P, 1 ≤ p ∧ p ≤ N := fun p hp =>
    ⟨(hset.2 p hp).1.pos, (hset.2 p hp).2.2⟩
  have h := gcdDiff_lt N P hPN hset.1 hp₀
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : 0 < Real.log N := Real.log_pos (by linarith)
  have hpos : 0 < (N : ℝ) / (K * Real.log N) := by positivity
  calc (gcdDiff P p₀ : ℝ) < 2 * N / P.card := h
    _ ≤ 2 * N / ((N : ℝ) / (K * Real.log N)) := by
        apply div_le_div_of_nonneg_left (by positivity) hpos hcard
    _ = 2 * K * Real.log N := by field_simp

/-- `φ(ab) ≤ a φ(b)`. -/
lemma totient_mul_le_mul (a b : ℕ) : Nat.totient (a * b) ≤ a * Nat.totient b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  have h1 := Nat.totient_eq_mul_prod_factors (a * b)
  have h2 := Nat.totient_eq_mul_prod_factors b
  have hsub : b.primeFactors ⊆ (a * b).primeFactors :=
    Nat.primeFactors_mono (dvd_mul_left b a) (by positivity)
  have : (Nat.totient (a * b) : ℚ) ≤ a * Nat.totient b := by
    rw [h1, h2, Nat.cast_mul, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.prod_le_prod_of_subset_of_le_one₀ hsub
    · intro p hp
      have hp1 : (1 : ℚ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
      have : (p : ℚ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1
      linarith
    · intro p _ _
      have : (0 : ℚ) ≤ (p : ℚ)⁻¹ := by positivity
      linarith
  exact_mod_cast this

/-! ## `prop:Aone`(ii): analytic helpers -/

/-- The prime number theorem along the integers: `π(N) log N / N → 1` (Mathlib). -/
lemma tendsto_primeCounting_ratio :
    Tendsto (fun N : ℕ => (Nat.primeCounting N : ℝ) * Real.log N / N) atTop (𝓝 1) := by
  have hz : ∀ᶠ x : ℝ in atTop, x / Real.log x ≠ 0 := by
    filter_upwards [eventually_gt_atTop 1] with x hx
    have := Real.log_pos hx
    have : 0 < x := by linarith
    positivity
  have h := ((Asymptotics.isEquivalent_iff_tendsto_one hz).1
    Nat.isEquivalent_primeCounting).comp tendsto_natCast_atTop_atTop
  refine h.congr (fun N => ?_)
  simp only [Function.comp, Pi.div_apply, Nat.floor_natCast]
  rw [div_div_eq_mul_div]

lemma tendsto_log_nat : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- If `(log N₀)^C < (log N)^C` (`C > 0`) then `N₀ < N`. -/
lemma lt_of_log_rpow_lt {C : ℝ} (hC : 0 < C) {N₀ N : ℕ}
    (h : Real.log N₀ ^ C < Real.log N ^ C) : N₀ < N := by
  by_contra hle
  have hle' : N ≤ N₀ := not_lt.1 hle
  have h1 : Real.log N ≤ Real.log N₀ := by
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg _
    · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hle')
  have := Real.rpow_le_rpow (Real.log_natCast_nonneg N) h1 hC.le
  linarith

/-- Since `K ≤ (log N)^C`, a property that holds for all large `N` holds as soon as `K` is large:
`o_N(1)` is `o_K(1)` in `prop:Aone`(ii). -/
lemma exists_K_of_eventually {C : ℝ} (hC : 0 < C) {Q : ℕ → Prop}
    (h : ∀ᶠ N : ℕ in atTop, Q N) :
    ∃ K₁ : ℝ, ∀ (N : ℕ) (K : ℝ), K₁ ≤ K → K ≤ Real.log N ^ C → Q N := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 h
  exact ⟨Real.log N₀ ^ C + 1, fun N K hK hKN =>
    hN₀ N (lt_of_log_rpow_lt hC (by linarith)).le⟩

/-- A set of primes `≤ N` that are `≡ a (mod q)` has at most `π(N; q, a)` elements. -/
lemma card_le_primeCountAP (N q a : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ N ∧ p ≡ a [MOD q]) :
    P.card ≤ Hyp.primeCountAP N q a := by
  unfold Hyp.primeCountAP
  apply Finset.card_le_card
  intro p hp
  obtain ⟨h1, h2, h3⟩ := hP p hp
  simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.floor_natCast]
  exact ⟨⟨h1.pos, h2⟩, h1, h3⟩

/-- The Siegel–Walfisz error is `≤ θ · N/(K log N)` when `|C'|/log N ≤ θ` and `K ≤ (log N)^C`. -/
lemma sw_err_le {C C' θ K L n : ℝ} (hL : 0 < L) (hK : 0 < K) (hKL : K ≤ L ^ C) (hn : 0 ≤ n)
    (hθ : |C'| / L ≤ θ) : C' * n / L ^ (C + 2) ≤ θ * (n / (K * L)) := by
  have hLC : 0 < L ^ C := Real.rpow_pos_of_pos hL C
  have e : L ^ (C + 2) = L ^ C * L ^ 2 := by rw [Real.rpow_add hL, Real.rpow_two]
  rw [e]
  calc C' * n / (L ^ C * L ^ 2) ≤ |C'| * n / (L ^ C * L ^ 2) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right (le_abs_self _) hn
    _ ≤ |C'| * n / (K * L ^ 2) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right hKL (by positivity)
    _ = (|C'| / L) * (n / (K * L)) := by field_simp
    _ ≤ θ * (n / (K * L)) := mul_le_mul_of_nonneg_right hθ (by positivity)

/-- Real algebra of the upper bound: from `N/(K L) ≤ π/φ + c`, `c ≤ θ N/(K L)` and
`π L/N ≤ 1 + θ` we get `φ (1 − θ) ≤ (1 + θ) K`. -/
lemma phi_bound_alg {n L K a f c θ : ℝ} (hn : 0 < n) (hL : 0 < L) (hK : 0 < K) (hf : 0 < f)
    (h1 : n / (K * L) ≤ a / f + c) (hc : c ≤ θ * (n / (K * L))) (ha : a * L / n ≤ 1 + θ) :
    f * (1 - θ) ≤ (1 + θ) * K := by
  have hu : (1 - θ) * (n / (K * L)) ≤ a / f := by linarith
  have hu' : (1 - θ) * (n / (K * L)) * f ≤ a := by
    have := mul_le_mul_of_nonneg_right hu hf.le
    rwa [div_mul_cancel₀ _ hf.ne'] at this
  have e : (1 - θ) * (n / (K * L)) * f * (K * L) = (1 - θ) * n * f := by field_simp
  have hal : a * L ≤ (1 + θ) * n := by have := (div_le_iff₀ hn).1 ha; linarith
  have h2 : n * (f * (1 - θ)) ≤ n * ((1 + θ) * K) := by
    calc n * (f * (1 - θ)) = (1 - θ) * (n / (K * L)) * f * (K * L) := by rw [e]; ring
      _ ≤ a * (K * L) := mul_le_mul_of_nonneg_right hu' (by positivity)
      _ = (a * L) * K := by ring
      _ ≤ ((1 + θ) * n) * K := mul_le_mul_of_nonneg_right hal hK.le
      _ = n * ((1 + θ) * K) := by ring
  exact le_of_mul_le_mul_left h2 hn

/-- `log log(cK) ≤ log log K + log c / log K` for `c ≥ 1`, `K > 1`. -/
lemma loglog_mul_le (c : ℝ) (hc : 1 ≤ c) (K : ℝ) (hK : 1 < K) :
    Real.log (Real.log (c * K)) ≤ Real.log (Real.log K) + Real.log c / Real.log K := by
  have hlK : 0 < Real.log K := Real.log_pos hK
  have hc0 : 0 < c := by linarith
  have hlc : 0 ≤ Real.log c := Real.log_nonneg hc
  have e : Real.log (c * K) = Real.log K * (1 + Real.log c / Real.log K) := by
    rw [Real.log_mul hc0.ne' (by linarith)]; field_simp; ring
  have hpos : 0 < 1 + Real.log c / Real.log K := by positivity
  rw [e, Real.log_mul hlK.ne' hpos.ne']
  have := Real.log_le_sub_one_of_pos hpos
  linarith

/-! ## `prop:Aone`(ii), upper bound -/

/-- **`prop:Aone`(ii), upper bound** (conditional on Siegel–Walfisz and on `lem:prelim-landau`,
the interface `LandauBound` proved in `Classical.lean` from Mertens' third theorem).
Fix `C > 0`.  For every `ε > 0` there is `K₀` such that for all `N`, `K` with
`K₀ ≤ K ≤ (log N)^C`, every `𝒫* ⊂ [√N, N]` of primes with `|𝒫*| ≥ max(2, N/(K log N))` and every
`1/N`-well spaced set `X` of `1`-cusps: `|X| ≤ (e^γ + ε) K log log K`.

`H_Mertens` is not used beyond `H_Classical_landau` (which is derived from it); it is kept in the
signature for the interface of `PLAN.md`. -/
theorem prop_Aone_ii_upper (H_SW : Hyp.SiegelWalfisz) (H_Mertens : Hyp.MertensThird)
    (H_Classical_landau : Interface.LandauBound) (C : ℝ) (hC : 0 < C) :
    ∀ ε : ℝ, 0 < ε → ∃ K₀ : ℝ, ∀ (N : ℕ) (K : ℝ), K₀ ≤ K → K ≤ Real.log N ^ C →
      ∀ P : Finset ℕ, Kdep.RamareSetting N P → (N : ℝ) / (K * Real.log N) ≤ P.card →
      ∀ X : Finset ℝ, WellSpaced (1 / N) X → (∀ x ∈ X, IsCusp P 1 x) →
        (X.card : ℝ) ≤ (eγ + ε) * K * Real.log (Real.log K) := by
  have _hM := H_Mertens
  intro ε hε
  have hE1 : 1 ≤ eγ := Real.one_le_exp (by linarith [Real.one_half_lt_eulerMascheroniConstant])
  obtain ⟨C', hC'⟩ := Hyp.SiegelWalfisz.uniform_pi H_SW (C + 2) (C + 2) (by linarith)
  set μ : ℝ := min 1 (ε / (4 * (eγ + ε / 4))) with hμ
  have hμ0 : 0 < μ := lt_min one_pos (by positivity)
  have hμ1 : μ ≤ 1 := min_le_left _ _
  have hμε : (eγ + ε / 4) * μ ≤ ε / 4 := by
    have h' : μ ≤ ε / (4 * (eγ + ε / 4)) := min_le_right _ _
    have hpos : 0 < eγ + ε / 4 := by positivity
    calc (eγ + ε / 4) * μ ≤ (eγ + ε / 4) * (ε / (4 * (eγ + ε / 4))) :=
          mul_le_mul_of_nonneg_left h' hpos.le
      _ = ε / 4 := by field_simp
  set θ : ℝ := μ / 3 with hθ
  have hθ0 : 0 < θ := by positivity
  obtain ⟨x0, hx0⟩ := H_Classical_landau (ε / 4) (by linarith)
  -- conditions on `N`
  have hevN : ∀ᶠ N : ℕ in atTop, 3 ≤ N ∧ 2 ≤ Real.log N ∧
      (Nat.primeCounting N : ℝ) * Real.log N / N ≤ 1 + θ ∧ |C'| / Real.log N ≤ θ := by
    filter_upwards [eventually_ge_atTop 3, tendsto_log_nat.eventually_ge_atTop 2,
      tendsto_primeCounting_ratio.eventually (ge_mem_nhds (show (1 : ℝ) < 1 + θ by linarith)),
      tendsto_log_nat.eventually_ge_atTop (|C'| / θ)] with N h1 h2 h3 h4
    refine ⟨h1, h2, h3, ?_⟩
    rw [div_le_iff₀ (by linarith)]
    rw [div_le_iff₀ hθ0] at h4
    linarith
  obtain ⟨K₁, hK₁⟩ := exists_K_of_eventually hC hevN
  -- conditions on `K`
  set a := (eγ + ε / 4) * (1 + μ) with ha
  have ha0 : 0 ≤ a := by positivity
  have ha_le : a ≤ eγ + ε / 2 := by rw [ha]; nlinarith [hμε]
  have hlogμ : 0 ≤ Real.log (1 + μ) := Real.log_nonneg (by linarith)
  have hevK : ∀ᶠ K : ℝ in atTop, x0 ≤ (1 + μ) * K ∧ 1 < K ∧ 0 ≤ Real.log (Real.log K) ∧
      a * (Real.log (1 + μ) / Real.log K) ≤ ε / 2 * Real.log (Real.log K) := by
    have hloglog := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
    filter_upwards [eventually_ge_atTop (x0 / (1 + μ)), eventually_gt_atTop 1,
      hloglog.eventually_ge_atTop 1,
      Real.tendsto_log_atTop.eventually_ge_atTop (2 * a * Real.log (1 + μ) / ε + 1)]
      with K h1 h2 h4 h5
    simp only [Function.comp] at h4
    refine ⟨?_, h2, by linarith, ?_⟩
    · rwa [div_le_iff₀ (by linarith), mul_comm] at h1
    · have h6 : 0 ≤ 2 * a * Real.log (1 + μ) / ε := by positivity
      have hlK : 0 < Real.log K := by linarith
      have h7 : a * (Real.log (1 + μ) / Real.log K) ≤ ε / 2 := by
        rw [← mul_div_assoc, div_le_iff₀ hlK]
        have : 2 * a * Real.log (1 + μ) / ε * ε = 2 * a * Real.log (1 + μ) := by field_simp
        nlinarith
      nlinarith
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.1 hevK
  refine ⟨max K₁ K₂, ?_⟩
  intro N K hK hKN P hset hcard X hX hcusp
  obtain ⟨hN3, hlogN2, hρ, hC'θ⟩ := hK₁ N K (le_trans (le_max_left _ _) hK) hKN
  obtain ⟨hx0K, hK1, hll0, hll⟩ := hK₂ K (le_trans (le_max_right _ _) hK)
  have hKpos : 0 < K := by linarith
  -- the base point `p₀` and `g = gcd(𝒫* − 𝒫*)`
  obtain ⟨p₀, hp₀⟩ : P.Nonempty := Finset.card_pos.1 (by have := hset.1; omega)
  have hPN : ∀ p ∈ P, p ≤ N := fun p hp => (hset.2 p hp).2.2
  have hXg : X.card ≤ gcdDiff P p₀ := (rsp_one_eq_gcdDiff N P hPN hset.1 hp₀).1 X hcusp hX
  have hglt := gcdDiff_lt_K N (by omega) K hKpos P hset hcard hp₀
  have hcop := gcdDiff_coprime P (fun p hp => (hset.2 p hp).1) hset.1 hp₀
  obtain ⟨p₁, hp₁, hne⟩ := Finset.exists_mem_ne (by have := hset.1; omega : 1 < P.card) p₀
  have hgpos := (gcdDiff_pos_le P hp₁ hne).1
  have hL : 0 < Real.log N := by linarith
  have hLC : 0 ≤ Real.log N ^ C := by positivity
  -- `g ≤ (log N)^{C+2}`
  have hgB : (gcdDiff P p₀ : ℝ) ≤ Real.log N ^ (C + 2) := by
    rw [Real.rpow_add hL, Real.rpow_two]
    have h1 : 2 * K * Real.log N ≤ 2 * Real.log N ^ C * Real.log N := by
      have := mul_le_mul_of_nonneg_right hKN (show (0 : ℝ) ≤ 2 * Real.log N by positivity)
      linarith
    have h2 : 2 * Real.log N ^ C * Real.log N ≤ Real.log N ^ C * Real.log N ^ 2 := by
      have := mul_le_mul_of_nonneg_left hlogN2 (mul_nonneg hLC hL.le)
      nlinarith
    linarith
  -- `|𝒫*| ≤ π(N; g, p₀)`
  have hPcount : (P.card : ℝ) ≤ Hyp.primeCountAP N (gcdDiff P p₀) p₀ := by
    exact_mod_cast card_le_primeCountAP N _ p₀ P (fun p hp =>
      ⟨(hset.2 p hp).1, (hset.2 p hp).2.2, gcdDiff_modEq P hp₀ hp⟩)
  have hSW := hC' N (by exact_mod_cast hN3) (gcdDiff P p₀) p₀ hgpos hgB hcop
  rw [Nat.floor_natCast] at hSW
  have hSW' := (abs_le.1 hSW).2
  have hφg : (0 : ℝ) < Nat.totient (gcdDiff P p₀) := totient_pos_real hgpos
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have herr := sw_err_le (C' := C') (n := (N : ℝ)) hL hKpos hKN hNpos.le hC'θ
  have hφbound := phi_bound_alg hNpos hL hKpos hφg (a := (Nat.primeCounting N : ℝ))
    (c := C' * N / Real.log N ^ (C + 2)) (by linarith) herr hρ
  -- `φ(g) ≤ (1 + μ) K`
  have hφK : (Nat.totient (gcdDiff P p₀) : ℝ) ≤ (1 + μ) * K := by
    have h1θ : 0 < 1 - θ := by rw [hθ]; linarith
    have h2 : (1 + θ) ≤ (1 + μ) * (1 - θ) := by rw [hθ]; nlinarith
    have h3 : (Nat.totient (gcdDiff P p₀) : ℝ) * (1 - θ) ≤ ((1 + μ) * K) * (1 - θ) := by
      nlinarith
    exact le_of_mul_le_mul_right h3 h1θ
  -- Landau, then `log log((1+μ)K) ≤ log log K + log(1+μ)/log K`
  have hland := hx0 ((1 + μ) * K) hx0K (gcdDiff P p₀) hgpos hφK
  have hll2 := loglog_mul_le (1 + μ) (by linarith) K hK1
  calc (X.card : ℝ) ≤ gcdDiff P p₀ := by exact_mod_cast hXg
    _ ≤ (eγ + ε / 4) * ((1 + μ) * K) * Real.log (Real.log ((1 + μ) * K)) := hland
    _ = a * K * Real.log (Real.log ((1 + μ) * K)) := by rw [ha]; ring
    _ ≤ a * K * (Real.log (Real.log K) + Real.log (1 + μ) / Real.log K) :=
        mul_le_mul_of_nonneg_left hll2 (by positivity)
    _ = K * (a * Real.log (Real.log K) + a * (Real.log (1 + μ) / Real.log K)) := by ring
    _ ≤ K * ((eγ + ε / 2) * Real.log (Real.log K) + ε / 2 * Real.log (Real.log K)) := by
        apply mul_le_mul_of_nonneg_left _ hKpos.le
        have := mul_le_mul_of_nonneg_right ha_le hll0
        linarith
    _ = (eγ + ε) * K * Real.log (Real.log K) := by ring

/-! ## `prop:Aone`(ii), lower bound: the construction `M₁ = jW` -/

/-- `M_y/φ(M_y) = ∏_{p ≤ y} p/(p−1) ≤ ∏_{2 ≤ n ≤ y} n/(n−1) = y` (for `y ≥ 1`). -/
lemma ratio_primorial_le (y : ℕ) :
    (primorial y : ℝ) / Nat.totient (primorial y) ≤ max (y : ℝ) 1 := by
  induction y with
  | zero => simp [primorial_eq_prod_primesLE, Nat.primesLE_zero]
  | succ n ih =>
    rw [primorial_ratio_eq_prod] at ih ⊢
    rw [Nat.primesLE_succ]
    have hR0 : 0 ≤ ∏ p ∈ Nat.primesLE n, ((p : ℝ) / ((p : ℝ) - 1)) := by
      apply Finset.prod_nonneg
      intro p hp
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast Nat.two_le_of_mem_primesLE hp
      apply div_nonneg <;> linarith
    split_ifs with hp
    · rw [Finset.prod_insert (Nat.notMem_primesLE n)]
      have hn : 1 ≤ n := by have := hp.two_le; omega
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      rw [max_eq_left hn'] at ih
      push_cast
      rw [show (n : ℝ) + 1 - 1 = n by ring, max_eq_left (by linarith)]
      calc ((n : ℝ) + 1) / n * ∏ p ∈ Nat.primesLE n, ((p : ℝ) / ((p : ℝ) - 1))
          ≤ ((n : ℝ) + 1) / n * n := mul_le_mul_of_nonneg_left ih (by positivity)
        _ = n + 1 := by field_simp
    · calc ∏ p ∈ Nat.primesLE n, ((p : ℝ) / ((p : ℝ) - 1)) ≤ max (n : ℝ) 1 := ih
        _ ≤ max ((n + 1 : ℕ) : ℝ) 1 := max_le_max (by push_cast; linarith) le_rfl

/-- Choice of `W = M_y` in the proof of `prop:Aone`(ii): for `b ≥ 1` there is `y` with
`φ(M_y) ≤ b < φ(M_{y+1})` and `y ≤ 2b + 3` (Bertrand's postulate). -/
lemma exists_y_of_b (b : ℝ) (hb : 1 ≤ b) :
    ∃ y : ℕ, (Nat.totient (primorial y) : ℝ) ≤ b ∧
      b < Nat.totient (primorial (y + 1)) ∧ (y : ℝ) ≤ 2 * b + 3 := by
  obtain ⟨p, hp, hnp, hp2n⟩ := Nat.exists_prime_lt_and_le_two_mul (⌈b⌉₊ + 1) (by omega)
  have hp1 : p - 1 + 1 = p := by have := hp.two_le; omega
  have hw : b < Nat.totient (primorial (p - 1 + 1)) := by
    rw [hp1]
    have hdvd : p ∣ primorial p := by
      rw [primorial_eq_prod_primesLE]
      exact Finset.dvd_prod_of_mem _ (Nat.mem_primesLE.2 ⟨le_rfl, hp⟩)
    have h1 : Nat.totient p ≤ Nat.totient (primorial p) :=
      Nat.le_of_dvd (Nat.totient_pos.2 (primorial_pos p)) (Nat.totient_dvd_of_dvd hdvd)
    rw [Nat.totient_prime hp] at h1
    have h2 : b < (⌈b⌉₊ + 1 : ℕ) := by
      push_cast; linarith [Nat.le_ceil b]
    have h3 : ⌈b⌉₊ + 1 ≤ Nat.totient (primorial p) := by omega
    calc b < (⌈b⌉₊ + 1 : ℕ) := h2
      _ ≤ (Nat.totient (primorial p) : ℝ) := by exact_mod_cast h3
  have hex : ∃ y : ℕ, b < Nat.totient (primorial (y + 1)) := ⟨p - 1, hw⟩
  classical
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex, ?_⟩
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0]; simpa [primorial_eq_prod_primesLE, Nat.primesLE_zero] using hb
    · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at this
      exact not_lt.1 this
  · have h1 : Nat.find hex ≤ p - 1 := Nat.find_min' hex hw
    have h2 : (Nat.find hex : ℝ) ≤ (p : ℝ) - 1 := by
      have : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.cast_sub (by have := hp.two_le; omega)]; simp
      rw [← this]; exact_mod_cast h1
    have h3 : (p : ℝ) ≤ 2 * ((⌈b⌉₊ : ℝ) + 1) := by exact_mod_cast hp2n
    have h4 : (⌈b⌉₊ : ℝ) < b + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith

/-- Lower bound for `y` in the construction: if `K'/log K' < 4^{y+1}`, `log K' ≥ 10` and
`log log K' ≤ ½ log K'`, then `y ≥ log K'/4`, and `y ≥ y₀` when `log K' ≥ 2 log 4 (y₀ + 1)`. -/
lemma y_lower {K' : ℝ} {y y₀ : ℕ} (hK' : 0 < K') (hk1 : 10 ≤ Real.log K')
    (hk3 : 2 * Real.log 4 * ((y₀ : ℝ) + 1) ≤ Real.log K')
    (hll : Real.log (Real.log K') ≤ Real.log K' / 2)
    (hW4 : K' / Real.log K' < 4 ^ (y + 1)) : Real.log K' / 4 ≤ y ∧ y₀ ≤ y := by
  have hlK : 0 < Real.log K' := by linarith
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlog4' := log_four_lt
  have hlogb : Real.log (K' / Real.log K') < ((y : ℝ) + 1) * Real.log 4 := by
    have := Real.log_lt_log (by positivity) hW4
    rw [Real.log_pow] at this; push_cast at this; linarith
  rw [Real.log_div hK'.ne' hlK.ne'] at hlogb
  have hy1 : ((y : ℝ) + 1) * Real.log 4 < ((y : ℝ) + 1) * 1.3863 :=
    mul_lt_mul_of_pos_left hlog4' (by positivity)
  refine ⟨by linarith, ?_⟩
  have h5 : ((y₀ : ℝ) + 1) * (2 * Real.log 4) < ((y : ℝ) + 1) * (2 * Real.log 4) := by
    linarith
  have := lt_of_mul_lt_mul_right h5 (by positivity)
  exact_mod_cast (show (y₀ : ℝ) ≤ y by linarith)

/-- The final inequality of the construction:
`(e^γ − ε₁) K' L ≤ (1 − 2s) K' r` from `r ≥ (e^γ − ε₁/2)(L − log 4)`, `2 s e^γ ≤ ε₁/4`, and
`L ≥ 4 e^γ log 4/ε₁`, in the case `ε₁ < e^γ`. -/
lemma construct_final {E ε₁ s K' L r : ℝ} (hε₁ : 0 < ε₁) (hcase : ε₁ < E) (hs0 : 0 < s)
    (hs1 : s ≤ 1 / 10) (hK' : 0 < K') (hsE : 2 * s * E ≤ ε₁ / 4)
    (hk5 : 4 * E * Real.log 4 / ε₁ ≤ L)
    (hr : (E - ε₁ / 2) * (L - Real.log 4) ≤ r) :
    (E - ε₁) * K' * L ≤ (1 - 2 * s) * K' * r := by
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hk5' : 4 * E * Real.log 4 ≤ L * ε₁ := (div_le_iff₀ hε₁).1 hk5
  have hL4 : Real.log 4 ≤ L := by
    have : Real.log 4 * ε₁ ≤ Real.log 4 * (4 * E) :=
      mul_le_mul_of_nonneg_left (by linarith) hlog4.le
    nlinarith
  have h2 : (E - 3 * ε₁ / 4) ≤ (1 - 2 * s) * (E - ε₁ / 2) := by
    nlinarith [mul_nonneg hs0.le hε₁.le]
  have h2' : (E - 3 * ε₁ / 4) * (L - Real.log 4) ≤ (1 - 2 * s) * (E - ε₁ / 2) * (L - Real.log 4) :=
    mul_le_mul_of_nonneg_right h2 (by linarith)
  have h3 : (E - ε₁) * L ≤ (E - 3 * ε₁ / 4) * (L - Real.log 4) := by
    nlinarith [mul_nonneg hε₁.le hlog4.le]
  have h1 : (1 - 2 * s) * K' * ((E - ε₁ / 2) * (L - Real.log 4)) ≤ (1 - 2 * s) * K' * r :=
    mul_le_mul_of_nonneg_left hr (mul_nonneg (by linarith) hK'.le)
  have h4 := mul_le_mul_of_nonneg_left (h3.trans h2') hK'.le
  calc (E - ε₁) * K' * L = K' * ((E - ε₁) * L) := by ring
    _ ≤ K' * ((1 - 2 * s) * (E - ε₁ / 2) * (L - Real.log 4)) := h4
    _ = (1 - 2 * s) * K' * ((E - ε₁ / 2) * (L - Real.log 4)) := by ring
    _ ≤ (1 - 2 * s) * K' * r := h1

/-- **The construction of `prop:Aone`(ii), lower bound** (conditional on Mertens' third
theorem).  For every `ε₁ > 0` and all large `K'`, there is `M₁ = jW` (`W = M_y` a primorial
with `φ(W) ≤ K'/log K' < φ(M_{y+1})`, `j = ⌊(1 − 1/log K') K'/φ(W)⌋`) with `M₁ ≥ 2`,
`φ(M₁) ≤ (1 − 1/log K') K'`, `M₁ ≤ 4K'²` and `M₁ ≥ (e^γ − ε₁) K' log log K'`. -/
lemma construct_M1 (H_Mertens : Hyp.MertensThird) (ε₁ : ℝ) (hε₁ : 0 < ε₁) :
    ∀ᶠ K' : ℝ in atTop, 10 ≤ Real.log K' ∧ ∃ M₁ : ℕ, 2 ≤ M₁ ∧
      (Nat.totient M₁ : ℝ) ≤ (1 - 1 / Real.log K') * K' ∧
      (M₁ : ℝ) ≤ 4 * K' ^ 2 ∧
      (eγ - ε₁) * K' * Real.log (Real.log K') ≤ M₁ := by
  have hE1 : 1 ≤ eγ := Real.one_le_exp (by linarith [Real.one_half_lt_eulerMascheroniConstant])
  -- Mertens: `M_y/φ(M_y) ≥ (e^γ − ε₁/2) log y` for `y ≥ y₀`
  have hy : ∀ᶠ y : ℕ in atTop, (eγ - ε₁ / 2) * Real.log y ≤
      (primorial y : ℝ) / Nat.totient (primorial y) := by
    filter_upwards [(primorial_ratio_mertens H_Mertens).eventually
      (lt_mem_nhds (show eγ - ε₁ / 2 < eγ by linarith)), eventually_ge_atTop 2] with y h1 h2
    have hl : 0 < Real.log y := Real.log_pos (by exact_mod_cast (show 1 < y by omega))
    rw [lt_div_iff₀ hl] at h1
    linarith
  obtain ⟨y₀, hy₀⟩ := eventually_atTop.1 hy
  have hlo := (Real.isLittleO_log_id_atTop.comp_tendsto Real.tendsto_log_atTop).def
    (c := 1 / 2) (by norm_num)
  have hloglog := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [eventually_gt_atTop 1, Real.tendsto_log_atTop.eventually_ge_atTop 10,
    Real.tendsto_log_atTop.eventually_ge_atTop (2 * Real.log 4 * ((y₀ : ℝ) + 1)),
    Real.tendsto_log_atTop.eventually_ge_atTop (8 * eγ / ε₁),
    hloglog.eventually_ge_atTop (4 * eγ * Real.log 4 / ε₁), hlo] with K' hk0 hk1 hk3 hk4 hk5 hk2
  simp only [Function.comp, id, Real.norm_eq_abs] at hk2 hk5
  refine ⟨hk1, ?_⟩
  have hlK : 0 < Real.log K' := by linarith
  have hK'pos : 0 < K' := by linarith
  rw [abs_of_pos hlK] at hk2
  have hll : Real.log (Real.log K') ≤ Real.log K' / 2 := by
    linarith [le_abs_self (Real.log (Real.log K'))]
  have hlogle : Real.log K' < K' := by linarith [Real.log_le_sub_one_of_pos hK'pos]
  set s := 1 / Real.log K' with hs
  clear_value s
  have hs0 : 0 < s := by rw [hs]; positivity
  have hs1 : s ≤ 1 / 10 := by rw [hs]; exact one_div_le_one_div_of_le (by norm_num) hk1
  have hsE : 2 * s * eγ ≤ ε₁ / 4 := by
    have h1 : s ≤ 1 / (8 * eγ / ε₁) := by
      rw [hs]; exact one_div_le_one_div_of_le (by positivity) hk4
    rw [one_div_div] at h1
    calc 2 * s * eγ ≤ 2 * (ε₁ / (8 * eγ)) * eγ := by gcongr
      _ = ε₁ / 4 := by field_simp; ring
  -- `b = K'/log K'`, `W = M_y`
  set b := K' / Real.log K' with hb
  clear_value b
  have hb1 : 1 ≤ b := by rw [hb, le_div_iff₀ hlK]; linarith
  have hbK : b ≤ K' := by
    rw [hb, div_le_iff₀ hlK]
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ Real.log K' by linarith) hK'pos.le
    linarith
  have hbs : b = s * K' := by rw [hb, hs]; ring
  obtain ⟨y, hφW, hφW1, hyb⟩ := exists_y_of_b b hb1
  have hW4 : (b : ℝ) < 4 ^ (y + 1) := by
    have h1 : Nat.totient (primorial (y + 1)) ≤ 4 ^ (y + 1) :=
      (Nat.totient_le _).trans (primorial_le_four_pow _)
    calc b < Nat.totient (primorial (y + 1)) := hφW1
      _ ≤ ((4 ^ (y + 1) : ℕ) : ℝ) := by exact_mod_cast h1
      _ = 4 ^ (y + 1) := by push_cast; ring
  clear hφW1
  obtain ⟨hyK, hyy₀⟩ := y_lower hK'pos hk1 hk3 hll (hb ▸ hW4)
  have hry : (primorial y : ℝ) / Nat.totient (primorial y) ≤ max (y : ℝ) 1 :=
    ratio_primorial_le y
  have hrlow' := hy₀ y hyy₀
  have hWpos : 0 < primorial y := primorial_pos y
  set W := primorial y with hW
  clear_value W
  clear hy₀ hy
  have hφWpos : (0 : ℝ) < Nat.totient W := totient_pos_real hWpos
  set r := (W : ℝ) / Nat.totient W with hr
  clear_value r
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hWr : (W : ℝ) = Nat.totient W * r := by rw [hr]; field_simp
  -- `j`
  set q := (1 - s) * K' / Nat.totient W with hq
  clear_value q
  have hq0 : 0 ≤ q := by
    rw [hq]; apply div_nonneg _ hφWpos.le; apply mul_nonneg _ hK'pos.le; linarith
  have hq9 : 9 ≤ q := by
    have h1 : (1 - s) * K' / b ≤ q := by
      rw [hq]; apply div_le_div_of_nonneg_left _ hφWpos hφW
      apply mul_nonneg _ hK'pos.le; linarith
    have h2 : (1 - s) * K' / b = (1 - s) * Real.log K' := by
      rw [hb]; field_simp
    rw [h2] at h1
    have h3 : (9 / 10) * 10 ≤ (1 - s) * Real.log K' :=
      mul_le_mul (by linarith) hk1 (by norm_num) (by linarith)
    linarith
  set j := ⌊q⌋₊ with hj
  clear_value j
  have hjle : (j : ℝ) ≤ q := by rw [hj]; exact Nat.floor_le hq0
  have hjlt : q < (j : ℝ) + 1 := by rw [hj]; exact Nat.lt_floor_add_one q
  have hj2 : 2 ≤ j := by
    have : (2 : ℝ) ≤ j := by linarith
    exact_mod_cast this
  refine ⟨j * W, ?_, ?_, ?_, ?_⟩
  · -- `M₁ ≥ 2`
    calc 2 ≤ j := hj2
      _ ≤ j * W := Nat.le_mul_of_pos_right j hWpos
  · -- `φ(M₁) ≤ (1 − s) K'`
    have h1 : (Nat.totient (j * W) : ℝ) ≤ j * Nat.totient W := by
      exact_mod_cast totient_mul_le_mul j W
    calc (Nat.totient (j * W) : ℝ) ≤ j * Nat.totient W := h1
      _ ≤ q * Nat.totient W := mul_le_mul_of_nonneg_right hjle hφWpos.le
      _ = (1 - s) * K' := by rw [hq]; field_simp
  · -- `M₁ ≤ 4 K'²`
    have hmax : max (y : ℝ) 1 ≤ 2 * K' + 3 := by
      apply max_le <;> linarith
    have h3 : r ≤ 2 * K' + 3 := hry.trans hmax
    have h4 : (1 - s) * K' ≤ K' := by
      have := mul_nonneg hs0.le hK'pos.le
      linarith
    have h5 : 3 * K' ≤ 2 * K' * K' :=
      mul_le_mul_of_nonneg_right (by linarith) hK'pos.le
    push_cast
    calc (j : ℝ) * W ≤ q * W := mul_le_mul_of_nonneg_right hjle (by positivity)
      _ = (1 - s) * K' * r := by rw [hq, hr]; field_simp
      _ ≤ K' * (2 * K' + 3) := mul_le_mul h4 h3 hr0 hK'pos.le
      _ ≤ 4 * K' ^ 2 := by linarith [sq K']
  · -- `M₁ ≥ (e^γ − ε₁) K' log log K'`
    have hrlow : (eγ - ε₁ / 2) * Real.log y ≤ r := hrlow'
    have hlogy : Real.log (Real.log K') - Real.log 4 ≤ Real.log y := by
      have hpos : 0 < Real.log K' / 4 := by positivity
      have := Real.log_le_log hpos hyK
      rw [Real.log_div hlK.ne' (by norm_num)] at this
      exact this
    have hM₁low : (1 - 2 * s) * K' * r ≤ (j : ℝ) * W := by
      have h1 : (q - 1) * W ≤ (j : ℝ) * W :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h2 : (q - 1) * W = (1 - s) * K' * r - W := by rw [hq, hr]; field_simp
      have h3 : (W : ℝ) ≤ s * K' * r := by
        rw [hWr, ← hbs]
        exact mul_le_mul_of_nonneg_right hφW hr0
      linarith
    push_cast
    rcases le_or_gt eγ ε₁ with hcase | hcase
    · have hll0 : 0 ≤ Real.log (Real.log K') := by
        linarith [show 0 ≤ 4 * eγ * Real.log 4 / ε₁ by positivity]
      have h1 : (eγ - ε₁) * K' ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hK'pos.le
      have h2 : (eγ - ε₁) * K' * Real.log (Real.log K') ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h1 hll0
      have : (0 : ℝ) ≤ (j : ℝ) * W := by positivity
      linarith
    · have hEp : 0 < eγ - ε₁ / 2 := by linarith
      have hr' : (eγ - ε₁ / 2) * (Real.log (Real.log K') - Real.log 4) ≤ r :=
        (mul_le_mul_of_nonneg_left hlogy hEp.le).trans hrlow
      exact (construct_final hε₁ hcase hs0 hs1 hK'pos hsE hk5 hr').trans hM₁low

/-- `(log N)^r ≤ c N^s` for all large `N` (`c, s > 0`). -/
lemma eventually_log_rpow_le (r c s : ℝ) (hc : 0 < c) (hs : 0 < s) :
    ∀ᶠ N : ℕ in atTop, Real.log N ^ r ≤ c * (N : ℝ) ^ s := by
  have h := ((isLittleO_log_rpow_rpow_atTop r hs).def hc)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with N h1 h2
  simp only [Real.norm_eq_abs] at h1
  rw [abs_of_nonneg (Real.rpow_nonneg (by linarith) s)] at h1
  exact (le_abs_self _).trans h1

/-- Counting step of the lower bound: with `K' = Kρ`, `π(N) = ρN/log N`,
`φ(M₁) ≤ (1 − s)K'`, `s = 1/log K' ≥ 1/log N`, the Siegel–Walfisz lower bound for
`π(N; M₁, 1)` and `⌊√N⌋ ≤ ½ N/(log N)^{C+2}`, we get `|𝒫*| ≥ N/(K log N)`. -/
lemma count_lower {n L K ρ π f s lK' piAP card sq C C' : ℝ}
    (hn : 0 < n) (hL : 0 < L) (hK : 0 < K) (hKL : K ≤ L ^ C) (hρ : 0 < ρ)
    (hπ : π = ρ * n / L) (hf : 0 < f) (hs : s = 1 / lK') (hlK0 : 0 < lK') (hlKL : lK' ≤ L)
    (hs1 : s < 1) (hφ : f ≤ (1 - s) * (K * ρ))
    (hSW : π / f - C' * n / L ^ (C + 3) ≤ piAP) (hC' : |C'| / L ≤ 1 / 2)
    (hsq : sq ≤ 1 / 2 * (n / L ^ (C + 2))) (hcount : piAP ≤ card + sq) :
    n / (K * L) ≤ card := by
  set u := n / (K * L) with hu
  set v := n / L ^ (C + 2) with hv
  have hLC : 0 < L ^ C := Real.rpow_pos_of_pos hL C
  have hu0 : 0 < u := by positivity
  have hs0 : 0 < s := by rw [hs]; positivity
  have hπ0 : 0 ≤ π := by rw [hπ]; positivity
  -- `π/f ≥ u (1 + s)`
  have h1 : u * (1 + s) ≤ π / f := by
    have ha : π / ((1 - s) * (K * ρ)) ≤ π / f :=
      div_le_div_of_nonneg_left hπ0 hf hφ
    have hb : π / ((1 - s) * (K * ρ)) = u / (1 - s) := by
      rw [hπ, hu]; field_simp
    have hc : u * (1 + s) ≤ u / (1 - s) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith [mul_pos hu0 (mul_pos hs0 hs0)]
    linarith
  -- `s u ≥ v`
  have h2 : v ≤ s * u := by
    have hsL : 1 / L ≤ s := by rw [hs]; exact one_div_le_one_div_of_le hlK0 hlKL
    have huL : n / (L ^ C * L) ≤ u := by
      rw [hu]; apply div_le_div_of_nonneg_left hn.le (by positivity)
      exact mul_le_mul_of_nonneg_right hKL hL.le
    have e : v = 1 / L * (n / (L ^ C * L)) := by
      rw [hv, Real.rpow_add hL, Real.rpow_two]; field_simp
    rw [e]
    exact mul_le_mul hsL huL (by positivity) hs0.le
  -- `C' n / L^(C+3) ≤ v/2`
  have h3 : C' * n / L ^ (C + 3) ≤ v / 2 := by
    have e : L ^ (C + 3) = L ^ (C + 2) * L := by
      rw [show C + 3 = (C + 2) + 1 by ring, Real.rpow_add_one hL.ne']
    have hLC2 : 0 < L ^ (C + 2) := Real.rpow_pos_of_pos hL _
    rw [e]
    calc C' * n / (L ^ (C + 2) * L) ≤ |C'| * n / (L ^ (C + 2) * L) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right (le_abs_self _) hn.le
      _ = (|C'| / L) * v := by rw [hv]; field_simp
      _ ≤ 1 / 2 * v := mul_le_mul_of_nonneg_right hC' (by positivity)
      _ = v / 2 := by ring
  nlinarith

/-- Final inequality of the lower bound (case `ε < e^γ`). -/
lemma lower_final {E ε θ K K' L₂ L₂' M : ℝ} (hε : 0 < ε) (hcase : ε < E) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1 / 2) (hEθ : E * θ ≤ ε / 4) (hK : 0 < K) (hK' : (1 - θ) * K ≤ K')
    (hL2 : Real.log 2 ≤ L₂) (hL2' : L₂ - Real.log 2 ≤ L₂') (hk : 4 * E * Real.log 2 / ε ≤ L₂)
    (hM : (E - ε / 2) * K' * L₂' ≤ M) : (E - ε) * K * L₂ ≤ M := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hEp : 0 < E - ε / 2 := by linarith
  have hK'0 : 0 ≤ K' := le_trans (mul_nonneg (by linarith) hK.le) hK'
  have h1 : (E - ε / 2) * ((1 - θ) * K) * (L₂ - Real.log 2) ≤ (E - ε / 2) * K' * L₂' :=
    mul_le_mul (mul_le_mul_of_nonneg_left hK' hEp.le) hL2' (by linarith)
      (mul_nonneg hEp.le hK'0)
  have h2 : (E - 3 * ε / 4) ≤ (E - ε / 2) * (1 - θ) := by
    nlinarith [mul_nonneg hε.le hθ0]
  have hk' : 4 * E * Real.log 2 ≤ L₂ * ε := (div_le_iff₀ hε).1 hk
  have h3 : (E - ε) * L₂ ≤ (E - 3 * ε / 4) * (L₂ - Real.log 2) := by
    nlinarith [mul_nonneg hε.le hlog2.le]
  have h4 : (E - 3 * ε / 4) * (L₂ - Real.log 2) ≤ (E - ε / 2) * (1 - θ) * (L₂ - Real.log 2) :=
    mul_le_mul_of_nonneg_right h2 (by linarith)
  have h5 := mul_le_mul_of_nonneg_left (h3.trans h4) hK.le
  calc (E - ε) * K * L₂ = K * ((E - ε) * L₂) := by ring
    _ ≤ K * ((E - ε / 2) * (1 - θ) * (L₂ - Real.log 2)) := h5
    _ = (E - ε / 2) * ((1 - θ) * K) * (L₂ - Real.log 2) := by ring
    _ ≤ (E - ε / 2) * K' * L₂' := h1
    _ ≤ M := hM

/-- `((log N)^C)² = (log N)^{2C}` etc. -/
lemma rpow_sq_eq {L C : ℝ} (hL : 0 < L) : (L ^ C) ^ 2 = L ^ (2 * C) := by
  rw [sq, ← Real.rpow_add hL]; ring_nf

/-! ## `prop:Aone`(ii), lower bound -/

/-- **`prop:Aone`(ii), lower bound** (conditional on Siegel–Walfisz and Mertens' third theorem).
Fix `C > 0`.  For every `ε > 0` there is `K₀` such that for all `N`, `K` with
`K₀ ≤ K ≤ (log N)^C` there are `𝒫* ⊂ [√N, N]` (in Ramaré's setting) with
`|𝒫*| ≥ N/(K log N)` and a `1/N`-well spaced set of `1`-cusps with at least
`(e^γ − ε) K log log K` points.  Here `𝒫* = {p ∈ [√N, N] : p ≡ 1 (mod M₁)}` with `M₁ = jW` as in
the paper, except that the construction is run with `K' = K · π(N) log N / N` instead of `K`
(so that no rate in the prime number theorem is needed; `K'/K → 1` by Mathlib's PNT). -/
theorem prop_Aone_ii_lower (H_SW : Hyp.SiegelWalfisz) (H_Mertens : Hyp.MertensThird)
    (C : ℝ) (hC : 0 < C) :
    ∀ ε : ℝ, 0 < ε → ∃ K₀ : ℝ, ∀ (N : ℕ) (K : ℝ), K₀ ≤ K → K ≤ Real.log N ^ C →
      ∃ P : Finset ℕ, Kdep.RamareSetting N P ∧ (N : ℝ) / (K * Real.log N) ≤ P.card ∧
      ∃ X : Finset ℝ, WellSpaced (1 / N) X ∧ (∀ x ∈ X, IsCusp P 1 x) ∧
        (eγ - ε) * K * Real.log (Real.log K) ≤ X.card := by
  intro ε hε
  have hE1 : 1 ≤ eγ := Real.one_le_exp (by linarith [Real.one_half_lt_eulerMascheroniConstant])
  obtain ⟨K'₀, hK'₀⟩ := eventually_atTop.1 (construct_M1 H_Mertens (ε / 2) (by linarith))
  obtain ⟨C', hC'⟩ := Hyp.SiegelWalfisz.uniform_pi H_SW (2 * C + 1) (C + 3) (by linarith)
  set θ : ℝ := min (1 / 2) (ε / (4 * eγ)) with hθ
  have hθ0 : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ12 : θ ≤ 1 / 2 := min_le_left _ _
  have hEθ : eγ * θ ≤ ε / 4 := by
    have : θ ≤ ε / (4 * eγ) := min_le_right _ _
    calc eγ * θ ≤ eγ * (ε / (4 * eγ)) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = ε / 4 := by field_simp
  -- conditions on `N`
  have hevN : ∀ᶠ N : ℕ in atTop, 3 ≤ N ∧ 16 ≤ Real.log N ∧
      |(Nat.primeCounting N : ℝ) * Real.log N / N - 1| ≤ θ ∧ |C'| / Real.log N ≤ 1 / 2 ∧
      Real.log N ^ C ≤ 1 / 2 * (N : ℝ) ^ (1 : ℝ) ∧
      Real.log N ^ (C + 2) ≤ 1 / 2 * (N : ℝ) ^ (1 / 2 : ℝ) ∧
      Real.log N ^ (2 * C + 1) ≤ 1 * (N : ℝ) ^ (1 : ℝ) ∧
      Real.log N ^ (C + 1) ≤ 1 / 2 * (N : ℝ) ^ (1 : ℝ) := by
    filter_upwards [eventually_ge_atTop 3, tendsto_log_nat.eventually_ge_atTop 16,
      tendsto_primeCounting_ratio.eventually (Metric.closedBall_mem_nhds 1 hθ0),
      tendsto_log_nat.eventually_ge_atTop (2 * |C'|),
      eventually_log_rpow_le C (1 / 2) 1 (by norm_num) one_pos,
      eventually_log_rpow_le (C + 2) (1 / 2) (1 / 2) (by norm_num) (by norm_num),
      eventually_log_rpow_le (2 * C + 1) 1 1 one_pos one_pos,
      eventually_log_rpow_le (C + 1) (1 / 2) 1 (by norm_num) one_pos]
      with N h1 h2 h3 h4 h5 h6 h7 h8
    refine ⟨h1, h2, ?_, ?_, h5, h6, h7, h8⟩
    · rw [Real.dist_eq] at h3; exact h3
    · rw [div_le_iff₀ (by linarith)]; linarith
  obtain ⟨K₁, hK₁⟩ := exists_K_of_eventually hC hevN
  -- conditions on `K`
  have hloglog := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hevK : ∀ᶠ K : ℝ in atTop, 2 * max K'₀ 1 ≤ K ∧ 2 * Real.log 2 ≤ Real.log K ∧
      Real.log 2 ≤ Real.log (Real.log K) ∧
      4 * eγ * Real.log 2 / ε ≤ Real.log (Real.log K) := by
    filter_upwards [eventually_ge_atTop (2 * max K'₀ 1),
      Real.tendsto_log_atTop.eventually_ge_atTop (2 * Real.log 2),
      hloglog.eventually_ge_atTop (Real.log 2),
      hloglog.eventually_ge_atTop (4 * eγ * Real.log 2 / ε)] with K h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.1 hevK
  refine ⟨max K₁ K₂, ?_⟩
  intro N K hK hKN
  obtain ⟨hN3, hlogN16, hρ, hC'2, hN1, hN2, hN3', hN4⟩ :=
    hK₁ N K (le_trans (le_max_left _ _) hK) hKN
  obtain ⟨hKK'₀, hlogK2, hll2, hllε⟩ := hK₂ K (le_trans (le_max_right _ _) hK)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK1 : 2 ≤ K := le_trans (by linarith [le_max_right K'₀ 1]) hKK'₀
  have hKpos : 0 < K := by linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  set L := Real.log N with hLdef
  have hL : 0 < L := by linarith
  rw [Real.rpow_one] at hN1 hN3' hN4
  rw [← Real.sqrt_eq_rpow] at hN2
  -- `ρ = π(N) log N / N` and `K' = K ρ`
  set ρ := (Nat.primeCounting N : ℝ) * L / N with hρdef
  obtain ⟨hρ1, hρ2⟩ := abs_le.1 hρ
  have hρpos : 0 < ρ := by linarith
  set K' := K * ρ with hK'def
  have hK'lo : (1 - θ) * K ≤ K' := by
    rw [hK'def, mul_comm K ρ]
    exact mul_le_mul_of_nonneg_right (by linarith) hKpos.le
  have hK'hi : K' ≤ 2 * K := by
    rw [hK'def, mul_comm 2 K]
    exact mul_le_mul_of_nonneg_left (by linarith) hKpos.le
  have hK'pos : 0 < K' := by positivity
  have hK'₀le : K'₀ ≤ K' := by
    have : K'₀ ≤ max K'₀ 1 := le_max_left _ _
    have : 0 ≤ (1 / 2 - θ) * K := mul_nonneg (by linarith) hKpos.le
    linarith
  obtain ⟨hlK'10, M₁, hM₁2, hφM₁, hM₁K', hM₁low⟩ := hK'₀ K' hK'₀le
  -- `M₁ ≤ (log N)^{2C+1} ≤ N`
  have hLC0 : 0 ≤ L ^ C := by positivity
  have hM₁B : (M₁ : ℝ) ≤ L ^ (2 * C + 1) := by
    have h1 : K' ^ 2 ≤ (2 * K) ^ 2 := pow_le_pow_left₀ hK'pos.le hK'hi 2
    have h2 : K ^ 2 ≤ (L ^ C) ^ 2 := pow_le_pow_left₀ hKpos.le hKN 2
    rw [rpow_sq_eq hL] at h2
    have h3 : 0 ≤ L ^ (2 * C) := by positivity
    rw [Real.rpow_add_one hL.ne']
    have h4 : L ^ (2 * C) * 16 ≤ L ^ (2 * C) * L := mul_le_mul_of_nonneg_left hlogN16 h3
    have h5 : (2 * K) ^ 2 = 4 * K ^ 2 := by ring
    linarith
  have hM₁N : M₁ ≤ N := by
    have : (M₁ : ℝ) ≤ N := by linarith
    exact_mod_cast this
  have hM₁pos : 0 < M₁ := by omega
  -- the set `𝒫*`
  set P := Kdep.Pstar M₁ N with hPdef
  have hP1 : ∀ p ∈ P, p % M₁ = 1 := fun p hp => by
    simp only [hPdef, Kdep.Pstar, Finset.mem_filter] at hp; exact hp.2.2.2
  have hcount : (Hyp.primeCountAP N M₁ 1 : ℝ) ≤ P.card + Nat.sqrt N := by
    exact_mod_cast (Pstar_card_bounds hM₁2 N).2
  have hSW := hC' N (by exact_mod_cast hN3) M₁ 1 (by omega) hM₁B (Nat.coprime_one_left M₁)
  rw [Nat.floor_natCast] at hSW
  have hSW' := (abs_le.1 hSW).1
  have hsq : (Nat.sqrt N : ℝ) ≤ 1 / 2 * (N / L ^ (C + 2)) := by
    have hLC2 : 0 < L ^ (C + 2) := Real.rpow_pos_of_pos hL _
    have hs : (Nat.sqrt N : ℝ) ≤ Real.sqrt N := Real.nat_sqrt_le_real_sqrt
    have hsqN : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hNpos.le
    have hsq0 : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
    rw [show 1 / 2 * ((N : ℝ) / L ^ (C + 2)) = N / (2 * L ^ (C + 2)) by ring,
      le_div_iff₀ (by positivity)]
    calc (Nat.sqrt N : ℝ) * (2 * L ^ (C + 2)) ≤ Real.sqrt N * (2 * L ^ (C + 2)) := by gcongr
      _ ≤ Real.sqrt N * Real.sqrt N := by
          apply mul_le_mul_of_nonneg_left _ hsq0; linarith
      _ = N := hsqN
  have hlK'L : Real.log K' ≤ L := by
    apply Real.log_le_log hK'pos
    have : 2 * K ≤ 2 * L ^ C := by linarith
    linarith
  have hφpos : (0 : ℝ) < Nat.totient M₁ := totient_pos_real hM₁pos
  have hcard : (N : ℝ) / (K * L) ≤ P.card :=
    count_lower (π := (Nat.primeCounting N : ℝ)) hNpos hL hKpos hKN hρpos
      (by rw [hρdef]; field_simp) hφpos rfl (by linarith) hlK'L
      (by rw [div_lt_one (by linarith)]; linarith) hφM₁ (by linarith) hC'2 hsq hcount
  -- Ramaré's setting
  have hcard2 : 2 ≤ P.card := by
    have h1 : (N : ℝ) / (L ^ C * L) ≤ (N : ℝ) / (K * L) :=
      div_le_div_of_nonneg_left hNpos.le (by positivity) (mul_le_mul_of_nonneg_right hKN hL.le)
    have h2 : (2 : ℝ) ≤ (N : ℝ) / (L ^ C * L) := by
      rw [← Real.rpow_add_one hL.ne', le_div_iff₀ (by positivity)]; linarith
    have : (2 : ℝ) ≤ P.card := by linarith
    exact_mod_cast this
  have hset : Kdep.RamareSetting N P := ⟨hcard2, fun p hp => by
    simp only [hPdef, Kdep.Pstar, Finset.mem_filter, Finset.mem_Icc] at hp
    exact ⟨hp.2.1, hp.2.2.1, hp.1.2⟩⟩
  refine ⟨P, hset, hcard, Kdep.ratPoints M₁, Kdep.wellSpaced_ratPoints_of_le hM₁pos hM₁N,
    Kdep.isCusp_ratPoints P hM₁pos hP1, ?_⟩
  rw [Kdep.card_ratPoints hM₁pos]
  -- the final inequality
  rcases le_or_gt eγ ε with hcase | hcase
  · have h1 : (eγ - ε) * K ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hKpos.le
    have h2 : (eγ - ε) * K * Real.log (Real.log K) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h1 (by linarith)
    have : (0 : ℝ) ≤ M₁ := by positivity
    linarith
  · -- `log log K' ≥ log log K − log 2`
    have hlK : 0 < Real.log K := by linarith
    have hl1 : Real.log K / 2 ≤ Real.log K' := by
      have h1 : Real.log ((1 - θ) * K) ≤ Real.log K' :=
        Real.log_le_log (mul_pos (by linarith) hKpos) hK'lo
      have h2 : -Real.log 2 ≤ Real.log (1 - θ) := by
        rw [← Real.log_inv]; apply Real.log_le_log (by norm_num); norm_num; linarith
      rw [Real.log_mul (by linarith) hKpos.ne'] at h1
      linarith
    have hl2 : Real.log (Real.log K) - Real.log 2 ≤ Real.log (Real.log K') := by
      have := Real.log_le_log (by positivity) hl1
      rw [Real.log_div hlK.ne' (by norm_num)] at this
      exact this
    exact lower_final hε hcase hθ0.le hθ12 hEθ hKpos hK'lo hll2 hl2 hllε hM₁low

/-! ## `rem:Kdep-BT` (stretch; conditional on Brun–Titchmarsh and `lem:prelim-landau`) -/

/-- If `N₀^α < K ≤ N^α` (`α > 0`) then `N₀ < N`. -/
lemma lt_of_rpow_lt {α : ℝ} (hα : 0 < α) {N₀ N : ℕ}
    (h : (N₀ : ℝ) ^ α < (N : ℝ) ^ α) : N₀ < N := by
  by_contra hle
  have hle' : (N : ℝ) ≤ N₀ := by exact_mod_cast not_lt.1 hle
  have := Real.rpow_le_rpow (Nat.cast_nonneg N) hle' hα.le
  linarith

lemma exists_K_of_eventually_pow {α : ℝ} (hα : 0 < α) {Q : ℕ → Prop}
    (h : ∀ᶠ N : ℕ in atTop, Q N) :
    ∃ K₁ : ℝ, ∀ (N : ℕ) (K : ℝ), K₁ ≤ K → K ≤ (N : ℝ) ^ α → Q N := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 h
  exact ⟨(N₀ : ℝ) ^ α + 1, fun N K hK hKN => hN₀ N (lt_of_rpow_lt hα (by linarith)).le⟩

lemma primeCountAP_one_eq_zero (q a : ℕ) : Hyp.primeCountAP 1 q a = 0 := by
  unfold Hyp.primeCountAP
  rw [Nat.floor_one, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp
  have : p = 1 := by simp only [Finset.mem_Ioc] at hp; omega
  rw [this]
  exact fun h => Nat.not_prime_one h.1

/-- Real algebra for `rem:Kdep-BT`: from `N/(K L) ≤ |𝒫*| < 2N/(φ D)` and `D ≥ η L/(1 + μ)` we get
`φ < (2/η)(1 + μ) K`. -/
lemma phi_bound_BT {n L K card f D η μ : ℝ} (hn : 0 < n) (hL : 0 < L) (hK : 0 < K)
    (hf : 0 < f) (hη : 0 < η) (hμ : 0 ≤ μ) (hD : η * L / (1 + μ) ≤ D)
    (h1 : n / (K * L) ≤ card) (h2 : card < 2 * n / (f * D)) :
    f < 2 / η * (1 + μ) * K := by
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hD
  have h3 : n / (K * L) < 2 * n / (f * D) := lt_of_le_of_lt h1 h2
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h3
  -- `n f D < 2 n K L`, so `f D < 2 K L`
  have h4 : f * D < 2 * K * L := by nlinarith
  have h5 : f * (η * L / (1 + μ)) ≤ f * D := mul_le_mul_of_nonneg_left hD hf.le
  have h6 : f * (η * L / (1 + μ)) < 2 * K * L := lt_of_le_of_lt h5 h4
  rw [show f * (η * L / (1 + μ)) = (f * η / (1 + μ)) * L by ring] at h6
  have h7 : f * η / (1 + μ) < 2 * K := lt_of_mul_lt_mul_right (by linarith) hL.le
  rw [div_lt_iff₀ (by linarith)] at h7
  rw [show 2 / η * (1 + μ) * K = (2 * K * (1 + μ)) / η by ring, lt_div_iff₀ hη]
  linarith

/-- **`rem:Kdep-BT`** (stretch; conditional on Brun–Titchmarsh [MV73, Thm 2] and on
`lem:prelim-landau`).  Fix `η ∈ (0, 1)`.  For every `ε > 0` there is `K₀` such that for all `N`,
`K` with `K₀ ≤ K ≤ N^{1−η}`, every `𝒫*` in Ramaré's setting with `|𝒫*| ≥ N/(K log N)` and every
`1/N`-well spaced set `X` of `1`-cusps: `|X| ≤ (2/η + ε) e^γ K log log K`. -/
theorem rem_Kdep_BT (H_BT : Hyp.BrunTitchmarshMV) (H_Classical_landau : Interface.LandauBound)
    (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) :
    ∀ ε : ℝ, 0 < ε → ∃ K₀ : ℝ, ∀ (N : ℕ) (K : ℝ), K₀ ≤ K → K ≤ (N : ℝ) ^ (1 - η) →
      ∀ P : Finset ℕ, Kdep.RamareSetting N P → (N : ℝ) / (K * Real.log N) ≤ P.card →
      ∀ X : Finset ℝ, WellSpaced (1 / N) X → (∀ x ∈ X, IsCusp P 1 x) →
        (X.card : ℝ) ≤ (2 / η + ε) * eγ * K * Real.log (Real.log K) := by
  intro ε hε
  have hE1 : 1 ≤ eγ := Real.one_le_exp (by linarith [Real.one_half_lt_eulerMascheroniConstant])
  set μ : ℝ := min 1 (ε * η / 16) with hμ
  have hμ0 : 0 < μ := lt_min one_pos (by positivity)
  have hμ1 : μ ≤ 1 := min_le_left _ _
  have hμε : μ ≤ ε * η / 16 := min_le_right _ _
  set ε' : ℝ := ε * η * eγ / 16 with hε'
  have hε'0 : 0 < ε' := by positivity
  set lam : ℝ := 2 / η * (1 + μ) with hlam
  have h2η : 2 ≤ 2 / η := by rw [le_div_iff₀ hη0]; linarith
  have hlam1 : 1 ≤ lam := by rw [hlam]; nlinarith
  set a : ℝ := (eγ + ε') * lam with ha
  have ha0 : 0 ≤ a := by positivity
  have ha_le : a ≤ 2 / η * eγ + ε * eγ / 2 := by
    have e1 : 2 / η * ε' = ε * eγ / 8 := by rw [hε']; field_simp; ring
    have e2 : 2 / η * (μ * eγ) ≤ ε * eγ / 8 := by
      have : 2 / η * (μ * eγ) ≤ 2 / η * (ε * η / 16 * eγ) := by gcongr
      calc 2 / η * (μ * eγ) ≤ 2 / η * (ε * η / 16 * eγ) := this
        _ = ε * eγ / 8 := by field_simp; ring
    have e3 : 2 / η * (μ * ε') ≤ ε * eγ / 8 := by
      have : 2 / η * (μ * ε') ≤ 2 / η * (1 * ε') := by gcongr
      linarith
    have e4 : a = 2 / η * eγ + (2 / η * ε' + 2 / η * (μ * eγ) + 2 / η * (μ * ε')) := by
      rw [ha, hlam]; ring
    have : 0 < ε * eγ := by positivity
    rw [e4]; linarith
  obtain ⟨x0, hx0⟩ := H_Classical_landau ε' hε'0
  -- conditions on `N`
  have hevN : ∀ᶠ N : ℕ in atTop, 3 ≤ N ∧
      Real.log 2 + 1 * Real.log (Real.log N) ≤ η * μ / (1 + μ) * Real.log N ∧
      Real.log N ^ (1 : ℝ) ≤ 1 / 4 * (N : ℝ) ^ η := by
    filter_upwards [eventually_ge_atTop 3,
      tendsto_natCast_atTop_atTop.eventually
        (eventually_add_loglog_le (Real.log 2) (η * μ / (1 + μ)) 1 (by positivity) zero_le_one),
      eventually_log_rpow_le 1 (1 / 4) η (by norm_num) hη0] with N h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨K₁, hK₁⟩ := exists_K_of_eventually_pow (show 0 < 1 - η by linarith) hevN
  -- conditions on `K`
  have hloglam : 0 ≤ Real.log lam := Real.log_nonneg hlam1
  have hevK : ∀ᶠ K : ℝ in atTop, x0 ≤ lam * K ∧ 1 < K ∧ 0 ≤ Real.log (Real.log K) ∧
      a * (Real.log lam / Real.log K) ≤ ε * eγ / 2 * Real.log (Real.log K) := by
    have hloglog := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
    filter_upwards [eventually_ge_atTop (x0 / lam), eventually_gt_atTop 1,
      hloglog.eventually_ge_atTop 1,
      Real.tendsto_log_atTop.eventually_ge_atTop (2 * a * Real.log lam / (ε * eγ) + 1)]
      with K h1 h2 h4 h5
    simp only [Function.comp] at h4
    refine ⟨?_, h2, by linarith, ?_⟩
    · rwa [div_le_iff₀ (by linarith), mul_comm] at h1
    · have h6 : 0 ≤ 2 * a * Real.log lam / (ε * eγ) := by positivity
      have hlK : 0 < Real.log K := by linarith
      have h7 : a * (Real.log lam / Real.log K) ≤ ε * eγ / 2 := by
        rw [← mul_div_assoc, div_le_iff₀ hlK]
        have : 2 * a * Real.log lam / (ε * eγ) * (ε * eγ) = 2 * a * Real.log lam := by
          field_simp
        nlinarith
      have : ε * eγ / 2 ≤ ε * eγ / 2 * Real.log (Real.log K) := by
        have : 0 ≤ ε * eγ / 2 := by positivity
        nlinarith
      linarith
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.1 hevK
  refine ⟨max K₁ K₂, ?_⟩
  intro N K hK hKN P hset hcard X hX hcusp
  obtain ⟨hN3, hlogN, hNη⟩ := hK₁ N K (le_trans (le_max_left _ _) hK) hKN
  obtain ⟨hx0K, hK1, hll0, hll⟩ := hK₂ K (le_trans (le_max_right _ _) hK)
  have hKpos : 0 < K := by linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hL : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  rw [Real.rpow_one] at hNη
  -- `log K ≤ (1 − η) log N`
  have hlogK : Real.log K ≤ (1 - η) * Real.log N := by
    have := Real.log_le_log hKpos hKN
    rwa [Real.log_rpow hNpos] at this
  -- `p₀`, `g`
  obtain ⟨p₀, hp₀⟩ : P.Nonempty := Finset.card_pos.1 (by have := hset.1; omega)
  have hPN : ∀ p ∈ P, p ≤ N := fun p hp => (hset.2 p hp).2.2
  have hXg : X.card ≤ gcdDiff P p₀ := (rsp_one_eq_gcdDiff N P hPN hset.1 hp₀).1 X hcusp hX
  have hglt := gcdDiff_lt_K N (by omega) K hKpos P hset hcard hp₀
  have hcop := gcdDiff_coprime P (fun p hp => (hset.2 p hp).1) hset.1 hp₀
  obtain ⟨p₁, hp₁, hne⟩ := Finset.exists_mem_ne (by have := hset.1; omega : 1 < P.card) p₀
  have hgpos := (gcdDiff_pos_le P hp₁ hne).1
  have hgR : (0 : ℝ) < gcdDiff P p₀ := by exact_mod_cast hgpos
  -- `g < N`
  have hgN : (gcdDiff P p₀ : ℝ) < N := by
    have h1 : 2 * K * Real.log N ≤ 2 * (N : ℝ) ^ (1 - η) * Real.log N := by
      have := mul_le_mul_of_nonneg_right hKN (show (0 : ℝ) ≤ 2 * Real.log N by positivity)
      linarith
    have h2 : (N : ℝ) ^ (1 - η) * (N : ℝ) ^ η = N := by
      rw [← Real.rpow_add hNpos]; simp
    have h3 : 2 * (N : ℝ) ^ (1 - η) * Real.log N ≤ 2 * (N : ℝ) ^ (1 - η) * (1 / 4 * (N : ℝ) ^ η) :=
      mul_le_mul_of_nonneg_left hNη (by positivity)
    linarith
  -- Brun–Titchmarsh with `x = 1`, `y = N`, `q = g`, `a = p₀`
  have hp₀pos : 0 < p₀ := (hset.2 p₀ hp₀).1.pos
  have hBT := H_BT 1 N (gcdDiff P p₀) p₀ one_pos hNpos hgpos hp₀pos hcop.symm hgN
  rw [primeCountAP_one_eq_zero, Nat.cast_zero, sub_zero] at hBT
  have hPcount : (P.card : ℝ) ≤ Hyp.primeCountAP (1 + N) (gcdDiff P p₀) p₀ := by
    have e : (1 : ℝ) + N = ((N + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [e]
    exact_mod_cast card_le_primeCountAP (N + 1) _ p₀ P (fun p hp =>
      ⟨(hset.2 p hp).1, by have := hPN p hp; omega, gcdDiff_modEq P hp₀ hp⟩)
  -- `log(N/g) ≥ η log N/(1 + μ)`
  have hD : η * Real.log N / (1 + μ) ≤ Real.log (N / gcdDiff P p₀) := by
    rw [Real.log_div hNpos.ne' hgR.ne']
    have h1 : Real.log (gcdDiff P p₀) ≤ Real.log (2 * K * Real.log N) :=
      Real.log_le_log hgR hglt.le
    rw [Real.log_mul (by positivity) hL.ne', Real.log_mul (by norm_num) hKpos.ne'] at h1
    have e : η * Real.log N / (1 + μ) = η * Real.log N - η * μ / (1 + μ) * Real.log N := by
      field_simp; ring
    rw [e]
    linarith
  have hφ := phi_bound_BT hNpos hL hKpos (totient_pos_real hgpos) hη0 hμ0.le hD hcard
    (lt_of_le_of_lt hPcount hBT)
  -- Landau
  have hland := hx0 (lam * K) hx0K (gcdDiff P p₀) hgpos (by rw [hlam]; exact hφ.le)
  have hll2 := loglog_mul_le lam hlam1 K hK1
  calc (X.card : ℝ) ≤ gcdDiff P p₀ := by exact_mod_cast hXg
    _ ≤ (eγ + ε') * (lam * K) * Real.log (Real.log (lam * K)) := hland
    _ = a * K * Real.log (Real.log (lam * K)) := by rw [ha]; ring
    _ ≤ a * K * (Real.log (Real.log K) + Real.log lam / Real.log K) :=
        mul_le_mul_of_nonneg_left hll2 (by positivity)
    _ = K * (a * Real.log (Real.log K) + a * (Real.log lam / Real.log K)) := by ring
    _ ≤ K * ((2 / η * eγ + ε * eγ / 2) * Real.log (Real.log K) +
          ε * eγ / 2 * Real.log (Real.log K)) := by
        apply mul_le_mul_of_nonneg_left _ hKpos.le
        have := mul_le_mul_of_nonneg_right ha_le hll0
        linarith
    _ = (2 / η + ε) * eγ * K * Real.log (Real.log K) := by ring

/-! ## `rem:Kdep-measure` (stretch, unconditional) -/

lemma eC_add (x y : ℝ) : eC (x + y) = eC x * eC y := by
  unfold eC; rw [← Complex.exp_add]; push_cast; ring_nf

lemma norm_eC_sub_one_le (t : ℝ) : ‖eC t - 1‖ ≤ 2 * Real.pi * |t| := by
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * t)
  have e : eC t = Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ)) := by
    unfold eC; push_cast; ring_nf
  rw [e]
  refine h.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]

/-- `|T(β)| ≥ |𝒫*|/2` for `|β| ≤ 1/(4πN)` (`𝒫* ⊂ [1, N]`). -/
lemma norm_T_ge_half (P : Finset ℕ) {N : ℕ} (hN : 0 < N) (hPN : ∀ p ∈ P, p ≤ N) {β : ℝ}
    (hβ : |β| ≤ 1 / (4 * Real.pi * N)) : (P.card : ℝ) / 2 ≤ ‖T P β‖ := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : T P β = (P.card : ℂ) + ∑ p ∈ P, (eC (β * p) - 1) := by
    unfold T; rw [Finset.sum_sub_distrib]; simp
  have hterm : ∀ p ∈ P, ‖eC (β * p) - 1‖ ≤ 1 / 2 := by
    intro p hp
    have hp : (p : ℝ) ≤ N := by exact_mod_cast hPN p hp
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    refine (norm_eC_sub_one_le _).trans ?_
    rw [abs_mul, abs_of_nonneg hp0]
    have : |β| * p ≤ 1 / (4 * Real.pi * N) * N := mul_le_mul hβ hp hp0 (by positivity)
    have e : 1 / (4 * Real.pi * N) * N = 1 / (4 * Real.pi) := by field_simp
    rw [e] at this
    have hpi : 0 < Real.pi := Real.pi_pos
    calc 2 * Real.pi * (|β| * p) ≤ 2 * Real.pi * (1 / (4 * Real.pi)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = 1 / 2 := by field_simp; ring
  have h2 : ‖∑ p ∈ P, (eC (β * p) - 1)‖ ≤ (P.card : ℝ) / 2 := by
    calc ‖∑ p ∈ P, (eC (β * p) - 1)‖ ≤ ∑ p ∈ P, ‖eC (β * p) - 1‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ P, (1 / 2 : ℝ) := Finset.sum_le_sum hterm
      _ = (P.card : ℝ) / 2 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  rw [h1]
  have h3 := norm_sub_le ((P.card : ℂ) + ∑ p ∈ P, (eC (β * p) - 1)) (∑ p ∈ P, (eC (β * p) - 1))
  rw [add_sub_cancel_right, Complex.norm_natCast] at h3
  linarith

/-- For the family `p ≡ 1 (mod M)`, `𝒫* ⊂ [1, N]`: every point `j/M + β` with `|β| ≤ 1/(4πN)` is a
`2`-cusp, since `T(j/M + β) = e(j/M) T(β)`. -/
lemma isCusp_two_near (P : Finset ℕ) {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    (hP1 : ∀ p ∈ P, p % M = 1) (hPN : ∀ p ∈ P, p ≤ N) (j : ℤ) {β : ℝ}
    (hβ : |β| ≤ 1 / (4 * Real.pi * N)) : IsCusp P 2 ((j : ℝ) / M + β) := by
  unfold IsCusp
  have h : T P ((j : ℝ) / M + β) = eC ((j : ℝ) / M) * T P β := by
    unfold T
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [add_mul, eC_add, Kdep.eC_mul_of_mod_eq hM j (hP1 p hp)]
    simp
  rw [h, norm_mul, norm_eC, one_mul]
  exact norm_T_ge_half P hN hPN hβ

/-- **`rem:Kdep-measure`** (unconditional): for the family `p ≡ 1 (mod M)` with `𝒫* ⊂ [1, N]` and
`M ≤ N`, the set `𝒞(𝒫*, 2)` has measure at least `M/(2πN)`: the `M` arcs of length `1/(2πN)`
around the points `j/M` consist of `2`-cusps and are disjoint.  The measure of `𝒞(𝒫*, 2) ⊂ ℝ/ℤ` is
computed on the fundamental domain `(0, 1]`; each arc around `j/M` is split as
`(j/M, j/M + r] ∪ ((j+1)/M − r, (j+1)/M]` modulo `1`. -/
theorem rem_Kdep_measure (P : Finset ℕ) {M N : ℕ} (hM : 0 < M) (hMN : M ≤ N)
    (hP1 : ∀ p ∈ P, p % M = 1) (hPN : ∀ p ∈ P, p ≤ N) :
    ENNReal.ofReal ((M : ℝ) / (2 * Real.pi * N)) ≤
      MeasureTheory.volume {α : ℝ | α ∈ Set.Ioc 0 1 ∧ IsCusp P 2 α} := by
  have hN : 0 < N := lt_of_lt_of_le hM hMN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hMN' : (M : ℝ) ≤ N := by exact_mod_cast hMN
  have hpi : 3 < Real.pi := Real.pi_gt_three
  set r : ℝ := 1 / (4 * Real.pi * N) with hr
  have hr0 : 0 < r := by positivity
  have h2r : 2 * r ≤ 1 / M := by
    rw [hr, show 2 * (1 / (4 * Real.pi * N)) = 1 / (2 * Real.pi * N) by field_simp; ring]
    apply one_div_le_one_div_of_le hMpos
    nlinarith
  set A : ℕ → Set ℝ := fun j => Set.Ioc ((j : ℝ) / M) ((j : ℝ) / M + r) ∪
    Set.Ioc (((j : ℝ) + 1) / M - r) (((j : ℝ) + 1) / M) with hA
  have hstep : ∀ j : ℕ, ((j : ℝ) + 1) / M = (j : ℝ) / M + 1 / M := by
    intro j; field_simp
  -- each piece lies in `(j/M, (j+1)/M]`
  have hAsub : ∀ j : ℕ, A j ⊆ Set.Ioc ((j : ℝ) / M) (((j : ℝ) + 1) / M) := by
    intro j x hx
    rw [hstep j]
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1, by linarith⟩
    · rw [hstep j] at h1 h2; exact ⟨by linarith, h2⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range M)) A := by
    intro i _ j _ hij
    refine Set.disjoint_of_subset (hAsub i) (hAsub j) ?_
    rw [Set.Ioc_disjoint_Ioc]
    rcases lt_or_gt_of_ne hij with h | h
    · have : ((i : ℝ) + 1) / M ≤ (j : ℝ) / M := by
        apply div_le_div_of_nonneg_right _ hMpos.le
        exact_mod_cast h
      exact le_trans (min_le_left _ _) (le_trans this (le_max_right _ _))
    · have : ((j : ℝ) + 1) / M ≤ (i : ℝ) / M := by
        apply div_le_div_of_nonneg_right _ hMpos.le
        exact_mod_cast h
      exact le_trans (min_le_right _ _) (le_trans this (le_max_left _ _))
  have hmeas : ∀ j ∈ Finset.range M, MeasurableSet (A j) :=
    fun j _ => measurableSet_Ioc.union measurableSet_Ioc
  have hvol : ∀ j : ℕ, MeasureTheory.volume (A j) = ENNReal.ofReal (2 * r) := by
    intro j
    have hd : Disjoint (Set.Ioc ((j : ℝ) / M) ((j : ℝ) / M + r))
        (Set.Ioc (((j : ℝ) + 1) / M - r) (((j : ℝ) + 1) / M)) := by
      rw [Set.Ioc_disjoint_Ioc, hstep j]
      exact le_trans (min_le_left _ _) (le_trans (by linarith) (le_max_right _ _))
    rw [hA]
    simp only
    rw [MeasureTheory.measure_union hd measurableSet_Ioc, Real.volume_Ioc, Real.volume_Ioc,
      ← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1; ring
  have hsub : (⋃ j ∈ Finset.range M, A j) ⊆ {α : ℝ | α ∈ Set.Ioc 0 1 ∧ IsCusp P 2 α} := by
    intro x hx
    simp only [Set.mem_iUnion, Finset.mem_range] at hx
    obtain ⟨j, hj, hxj⟩ := hx
    have hjM : (j : ℝ) + 1 ≤ M := by exact_mod_cast hj
    have hj1 : ((j : ℝ) + 1) / M ≤ 1 := by rw [div_le_one hMpos]; exact hjM
    have hj0 : (0 : ℝ) ≤ (j : ℝ) / M := by positivity
    have hxI := hAsub j hxj
    refine ⟨⟨by linarith [hxI.1], le_trans hxI.2 hj1⟩, ?_⟩
    rcases hxj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := isCusp_two_near P hM hN hP1 hPN (j : ℤ) (β := x - (j : ℝ) / M)
        (by rw [abs_le]; constructor <;> linarith)
      simpa using this
    · have := isCusp_two_near P hM hN hP1 hPN ((j : ℤ) + 1) (β := x - ((j : ℝ) + 1) / M)
        (by rw [abs_le]; constructor <;> linarith)
      simpa using this
  calc ENNReal.ofReal ((M : ℝ) / (2 * Real.pi * N))
      = ∑ _j ∈ Finset.range M, ENNReal.ofReal (2 * r) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; rw [hr]; field_simp; ring
    _ = ∑ j ∈ Finset.range M, MeasureTheory.volume (A j) := by simp only [hvol]
    _ = MeasureTheory.volume (⋃ j ∈ Finset.range M, A j) :=
        (MeasureTheory.measure_biUnion_finset hdisj hmeas).symm
    _ ≤ _ := MeasureTheory.measure_mono hsub

/-- `rem:Kdep-measure` for the family `𝒫*_{N,y}`: for every `y ≥ 2`, for all large `N`,
`|𝒞(𝒫*, 2)| ≥ M/(2πN)` with `M = ∏_{p ≤ y} p`, while `K/φ(M) → 1` (`thm_Kdep_main`); since
`M/φ(M) → ∞`, the measure is neither `O(A²(log A)/N)` nor `O(A²K(log A)/N)` uniformly in `K`. -/
theorem rem_Kdep_measure_family (y : ℕ) (hy : 2 ≤ y) :
    ∀ᶠ N : ℕ in atTop, ENNReal.ofReal ((primorial y : ℝ) / (2 * Real.pi * N)) ≤
      MeasureTheory.volume
        {α : ℝ | α ∈ Set.Ioc 0 1 ∧ IsCusp (Kdep.Pstar (primorial y) N) 2 α} := by
  filter_upwards [(thm_Kdep_main y hy).1] with N hN
  exact rem_Kdep_measure _ (primorial_pos y) hN.1
    (fun p hp => by simp only [Kdep.Pstar, Finset.mem_filter] at hp; exact hp.2.2.2)
    (fun p hp => by simp only [Kdep.Pstar, Finset.mem_filter, Finset.mem_Icc] at hp; exact hp.1.2)

/-! ## A sharper enclosure of `γ` and of `4e^γ log 2` (stretch)

`a_n = H_n − log n − 1/(2n)` increases and `b_n = a_n + 1/(12n²)` decreases to `γ`; both facts
follow from the series `log(1 + 1/n) = 2∑ t^{2k+1}/(2k+1)`, `t = 1/(2n+1)`
(`Real.hasSum_log_one_add_inv`). -/

lemma two_t_div (n : ℝ) (hn : 0 < n) :
    2 * (1 / (2 * n + 1)) * (1 - (1 / (2 * n + 1)) ^ 2)⁻¹ = 1 / (2 * n) + 1 / (2 * (n + 1)) := by
  have h1 : 1 - (1 / (2 * n + 1)) ^ 2 = 4 * n * (n + 1) / (2 * n + 1) ^ 2 := by
    field_simp; ring
  rw [h1]
  field_simp
  ring

/-- `log(1 + 1/n) < 1/(2n) + 1/(2(n+1))`. -/
lemma log_one_add_inv_lt (n : ℝ) (hn : 0 < n) :
    Real.log (1 + n⁻¹) < 1 / (2 * n) + 1 / (2 * (n + 1)) := by
  have h := Real.hasSum_log_one_add_inv hn
  set t := 1 / (2 * n + 1) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t < 1 := by rw [ht, div_lt_one (by linarith)]; linarith
  have ht2 : t ^ 2 < 1 := by nlinarith
  have hg : HasSum (fun k : ℕ => 2 * t * (t ^ 2) ^ k) (2 * t * (1 - t ^ 2)⁻¹) :=
    (hasSum_geometric_of_lt_one (sq_nonneg t) ht2).mul_left (2 * t)
  have hlt := hasSum_lt (f := fun k : ℕ => 2 * (1 / (2 * (k : ℝ) + 1)) * t ^ (2 * k + 1))
    (g := fun k : ℕ => 2 * t * (t ^ 2) ^ k) (i := 1) ?_ ?_ h hg
  · rwa [ht, two_t_div n hn] at hlt
  · intro k
    show 2 * (1 / (2 * (k : ℝ) + 1)) * t ^ (2 * k + 1) ≤ 2 * t * (t ^ 2) ^ k
    have e : t ^ (2 * k + 1) = t * (t ^ 2) ^ k := by rw [pow_succ, pow_mul]; ring
    rw [e]
    have h1 : 1 / (2 * (k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
    have h2 : 0 ≤ t * (t ^ 2) ^ k := by positivity
    nlinarith
  · show 2 * (1 / (2 * ((1 : ℕ) : ℝ) + 1)) * t ^ (2 * 1 + 1) < 2 * t * (t ^ 2) ^ 1
    norm_num
    nlinarith [pow_pos ht0 3]

/-- `log(1 + 1/n) ≥ 2/(2n+1) + (2/3)/(2n+1)³`. -/
lemma log_one_add_inv_ge (n : ℝ) (hn : 0 < n) :
    2 * (2 * n + 1)⁻¹ + 2 / 3 * ((2 * n + 1) ^ 3)⁻¹ ≤ Real.log (1 + n⁻¹) := by
  have h := Real.hasSum_log_one_add_inv hn
  have := sum_le_hasSum (Finset.range 2) (fun i _ => by positivity) h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at this
  norm_num at this
  linarith

/-- `a_n = H_n − log n − 1/(2n)`. -/
noncomputable def gammaLow (n : ℕ) : ℝ := (harmonic n : ℝ) - Real.log n - 1 / (2 * n)

/-- `b_n = a_n + 1/(12 n²)`. -/
noncomputable def gammaUp (n : ℕ) : ℝ := gammaLow n + 1 / (12 * (n : ℝ) ^ 2)

lemma gammaLow_succ_sub (n : ℕ) (hn : 1 ≤ n) :
    gammaLow (n + 1) - gammaLow n =
      1 / (2 * n) + 1 / (2 * ((n : ℝ) + 1)) - Real.log (1 + (n : ℝ)⁻¹) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog : Real.log ((n : ℝ) + 1) - Real.log n = Real.log (1 + (n : ℝ)⁻¹) := by
    rw [← Real.log_div (by positivity) hn'.ne']; congr 1; field_simp
  unfold gammaLow
  rw [harmonic_succ]
  push_cast
  have e : (1 : ℝ) / (2 * ((n : ℝ) + 1)) = ((n : ℝ) + 1)⁻¹ - 1 / (2 * ((n : ℝ) + 1)) := by
    field_simp; ring
  linarith

lemma gammaLow_lt_succ (n : ℕ) (hn : 1 ≤ n) : gammaLow n < gammaLow (n + 1) := by
  have h := gammaLow_succ_sub n hn
  have h2 := log_one_add_inv_lt n (by exact_mod_cast hn)
  linarith

lemma gammaUp_succ_lt (n : ℕ) (hn : 1 ≤ n) : gammaUp (n + 1) < gammaUp n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := gammaLow_succ_sub n hn
  have h2 := log_one_add_inv_ge n hn'
  unfold gammaUp
  push_cast
  have key : 1 / (2 * (n : ℝ)) + 1 / (2 * ((n : ℝ) + 1)) -
      (2 * (2 * (n : ℝ) + 1)⁻¹ + 2 / 3 * ((2 * (n : ℝ) + 1) ^ 3)⁻¹) +
      1 / (12 * ((n : ℝ) + 1) ^ 2) - 1 / (12 * (n : ℝ) ^ 2) =
      -(((2 * n + 1) ^ 2 + 1) / (24 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 * (2 * n + 1) ^ 3)) := by
    field_simp; ring
  have hpos : 0 < ((2 * (n : ℝ) + 1) ^ 2 + 1) /
      (24 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 * (2 * n + 1) ^ 3) := by positivity
  linarith

lemma tendsto_gammaLow : Tendsto gammaLow atTop (𝓝 Real.eulerMascheroniConstant) := by
  have h1 := Real.tendsto_eulerMascheroniSeq'
  have h2 : Tendsto (fun n : ℕ => 1 / (2 * (n : ℝ))) atTop (𝓝 0) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat (1 / 2 : ℝ))
    refine this.congr (fun n => ?_)
    field_simp
  have h3 := h1.sub h2
  rw [sub_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp [Real.eulerMascheroniSeq', gammaLow, show n ≠ 0 by omega]

lemma tendsto_gammaUp : Tendsto gammaUp atTop (𝓝 Real.eulerMascheroniConstant) := by
  have h2 : Tendsto (fun n : ℕ => 1 / (12 * (n : ℝ) ^ 2)) atTop (𝓝 0) := by
    have h := tendsto_const_div_atTop_nhds_zero_nat (1 / 12 : ℝ)
    refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ h
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have := tendsto_gammaLow.add h2
  rw [add_zero] at this
  exact this

/-- `a_n < γ < b_n` for every `n ≥ 1`. -/
theorem gammaLow_lt_gamma_lt_gammaUp (n : ℕ) (hn : 1 ≤ n) :
    gammaLow n < Real.eulerMascheroniConstant ∧ Real.eulerMascheroniConstant < gammaUp n := by
  constructor
  · have hmono : Monotone (fun k : ℕ => gammaLow (k + (n + 1))) := by
      refine monotone_nat_of_le_succ (fun k => ?_)
      show gammaLow (k + (n + 1)) ≤ gammaLow (k + 1 + (n + 1))
      rw [show k + 1 + (n + 1) = k + (n + 1) + 1 by omega]
      exact (gammaLow_lt_succ _ (by omega)).le
    have ht := tendsto_gammaLow.comp (tendsto_add_atTop_nat (n + 1))
    have := hmono.ge_of_tendsto ht 0
    simp only [zero_add] at this
    exact lt_of_lt_of_le (gammaLow_lt_succ n hn) this
  · have hanti : Antitone (fun k : ℕ => gammaUp (k + (n + 1))) := by
      refine antitone_nat_of_succ_le (fun k => ?_)
      show gammaUp (k + 1 + (n + 1)) ≤ gammaUp (k + (n + 1))
      rw [show k + 1 + (n + 1) = k + (n + 1) + 1 by omega]
      exact (gammaUp_succ_lt _ (by omega)).le
    have ht := tendsto_gammaUp.comp (tendsto_add_atTop_nat (n + 1))
    have := hanti.le_of_tendsto ht 0
    simp only [zero_add] at this
    exact lt_of_le_of_lt this (gammaUp_succ_lt n hn)

/-- `γ > 0.5772155` (from `a₁₀₂₄ < γ`, `H₁₀₂₄` computed exactly by the kernel). -/
theorem gamma_gt_sharp : 0.5772155 < Real.eulerMascheroniConstant := by
  have h := (gammaLow_lt_gamma_lt_gammaUp 1024 (by norm_num)).1
  unfold gammaLow at h
  have hH : (7509175672 / 1000000000 : ℚ) < harmonic 1024 := by decide +kernel
  have hH' : (7509175672 / 1000000000 : ℝ) < ((harmonic 1024 : ℚ) : ℝ) := by
    have := (Rat.cast_lt (K := ℝ)).2 hH
    generalize harmonic 1024 = H at this ⊢
    have e : ((7509175672 / 1000000000 : ℚ) : ℝ) = 7509175672 / 1000000000 := by push_cast; ring
    rwa [e] at this
  have hlog : Real.log ((1024 : ℕ) : ℝ) = 10 * Real.log 2 := by
    rw [show ((1024 : ℕ) : ℝ) = 2 ^ 10 by norm_num, Real.log_pow]; norm_num
  rw [hlog] at h
  have := Real.log_two_lt_d9
  generalize ((harmonic 1024 : ℚ) : ℝ) = H at h hH'
  norm_num at h ⊢
  linarith

/-- `γ < 0.5772159` (from `γ < b₁₆`). -/
theorem gamma_lt_sharp : Real.eulerMascheroniConstant < 0.5772159 := by
  have h := (gammaLow_lt_gamma_lt_gammaUp 16 (by norm_num)).2
  unfold gammaUp gammaLow at h
  have hH : harmonic 16 < (3380729 / 1000000 : ℚ) := by decide +kernel
  have hH' : ((harmonic 16 : ℚ) : ℝ) < (3380729 / 1000000 : ℝ) := by
    have := (Rat.cast_lt (K := ℝ)).2 hH
    generalize harmonic 16 = H at this ⊢
    have e : ((3380729 / 1000000 : ℚ) : ℝ) = 3380729 / 1000000 := by push_cast; ring
    rwa [e] at this
  have hlog : Real.log ((16 : ℕ) : ℝ) = 4 * Real.log 2 := by
    rw [show ((16 : ℕ) : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  rw [hlog] at h
  have := Real.log_two_gt_d9
  generalize ((harmonic 16 : ℚ) : ℝ) = H at h hH'
  norm_num at h ⊢
  linarith

/-- **`lem:Kdep-numerics`(i), five decimals**: `4.93818 < 4e^γ log 2 < 4.93819`
(the paper's `4e^γ log 2 = 4.93818…`). -/
theorem four_exp_gamma_log_two_sharp :
    4.93818 < 4 * eγ * Real.log 2 ∧ 4 * eγ * Real.log 2 < 4.93819 := by
  have hl2a := Real.log_two_gt_d9
  have hl2b := Real.log_two_lt_d9
  constructor
  · have h := Real.sum_le_exp_of_nonneg (x := 0.5772155) (by norm_num) 12
    have h2 : Real.exp 0.5772155 < eγ := Real.exp_lt_exp.2 gamma_gt_sharp
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h
    have h3 : (1.78107212 : ℝ) < eγ := by linarith
    have := mul_lt_mul'' h3 hl2a (by norm_num) (by norm_num)
    linarith
  · have h := Real.exp_bound' (x := 0.5772159) (by norm_num) (by norm_num) (n := 12) (by norm_num)
    have h2 : eγ < Real.exp 0.5772159 := Real.exp_lt_exp.2 gamma_lt_sharp
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h
    have h3 : eγ < (1.7810729 : ℝ) := by linarith
    have hpos : 0 < eγ := Real.exp_pos _
    have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have := mul_lt_mul'' h3 hl2b hpos.le hl0.le
    linarith

/-! ## `rem:Kdep-pigeonhole` (stretch, unconditional, PNT only) -/

/-- The primes of `[√N, N]` in the class `a mod M`. -/
def Pclass (M N a : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun p => p.Prime ∧ N ≤ p * p ∧ p % M = a)

lemma tendsto_sqrt_log_div :
    Tendsto (fun N : ℕ => (Nat.sqrt N : ℝ) * Real.log N / N) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ tendsto_log_div_sqrt_nat
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
    positivity
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hlog : 0 ≤ Real.log N := Real.log_nonneg hN'
    have hs : (Nat.sqrt N : ℝ) ≤ Real.sqrt N := Real.nat_sqrt_le_real_sqrt
    have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (by linarith)
    have hspos : 0 < Real.sqrt N := Real.sqrt_pos.2 (by linarith)
    rw [div_le_div_iff₀ (by linarith) hspos]
    calc (Nat.sqrt N : ℝ) * Real.log N * Real.sqrt N ≤ Real.sqrt N * Real.log N * Real.sqrt N := by
          gcongr
      _ = Real.log N * N := by linear_combination (Real.log N) * hsq

/-- A prime `p > y` does not divide `M_y`, so it is coprime to `M_y`. -/
lemma coprime_primorial_of_lt {y p : ℕ} (hp : p.Prime) (hyp : y < p) :
    Nat.Coprime (primorial y) p := by
  apply Nat.Coprime.symm
  rw [Nat.Prime.coprime_iff_not_dvd hp, primorial_eq_prod_primesLE]
  intro hdvd
  obtain ⟨q, hq, hpq⟩ := Prime.exists_mem_finset_dvd hp.prime hdvd
  have hq' := Nat.mem_primesLE.1 hq
  have := (Nat.prime_dvd_prime_iff_eq hp hq'.2).1 hpq
  omega

/-- **`rem:Kdep-pigeonhole`** (unconditional; uses only the prime number theorem, not PNT in
arithmetic progressions).  For `y ≥ 2`, `M = ∏_{p ≤ y} p` and `ε > 0`, for all large `N` some
reduced class `a mod M` gives `𝒫* = {p ∈ [√N, N] prime : p ≡ a (mod M)}` in Ramaré's setting with
`K ≤ (1 + ε) φ(M)` and a `1/N`-well spaced set of `M` one-cusps (`T(j/M) = e(ja/M)|𝒫*|`). -/
theorem rem_Kdep_pigeonhole (y : ℕ) (hy : 2 ≤ y) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∃ a : ℕ, Nat.Coprime (primorial y) a ∧
      Kdep.RamareSetting N (Pclass (primorial y) N a) ∧
      Kdep.Kpar (Pclass (primorial y) N a) N ≤ (1 + ε) * Nat.totient (primorial y) ∧
      ∃ X : Finset ℝ, X.card = primorial y ∧ WellSpaced (1 / N) X ∧
        ∀ x ∈ X, IsCusp (Pclass (primorial y) N a) 1 x := by
  set M := primorial y with hMdef
  have hM2 : 2 ≤ M := two_le_primorial hy
  have hM0 : 0 < M := by omega
  have hφ : (0 : ℝ) < Nat.totient M := totient_pos_real hM0
  -- `(π(N) − ⌊√N⌋) log N / N → 1`
  have hlim : Tendsto (fun N : ℕ => ((Nat.primeCounting N : ℝ) - Nat.sqrt N) * Real.log N / N)
      atTop (𝓝 1) := by
    have := tendsto_primeCounting_ratio.sub tendsto_sqrt_log_div
    rw [sub_zero] at this
    refine this.congr (fun N => ?_)
    ring
  have hc : 1 / (1 + ε) < 1 := by rw [div_lt_one (by linarith)]; linarith
  filter_upwards [eventually_gt_atTop (y * y), eventually_ge_atTop M,
    hlim.eventually (lt_mem_nhds hc),
    eventually_log_rpow_le 1 (1 / (2 * (1 + ε) * Nat.totient M)) 1 (by positivity) one_pos]
    with N hNy hMN hNlim hNlog
  rw [Real.rpow_one, Real.rpow_one] at hNlog
  have hN2 : 2 ≤ N := by nlinarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hL : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  -- the primes of `[√N, N]`
  set Q := (Finset.Icc 1 N).filter (fun p => p.Prime ∧ N ≤ p * p) with hQ
  have hQcard : (Nat.primeCounting N : ℝ) - Nat.sqrt N ≤ Q.card := by
    have h1 := Finset.card_filter_add_card_filter_not
      (s := (Finset.Icc 1 N).filter Nat.Prime) (fun p => N ≤ p * p)
    have h2 : ((Finset.Icc 1 N).filter Nat.Prime).filter (fun p => N ≤ p * p) = Q := by
      rw [hQ, Finset.filter_filter]
    have h3 : (((Finset.Icc 1 N).filter Nat.Prime).filter (fun p => ¬ N ≤ p * p)).card ≤
        Nat.sqrt N := by
      rw [Finset.filter_filter]; exact card_small_le N Nat.Prime
    have h4 : ((Finset.Icc 1 N).filter Nat.Prime).card = Nat.primeCounting N := by
      rw [← Nat.primesLE_eq_filter_Icc_one, Nat.primesLE_card_eq_primeCounting]
    rw [h2, h4] at h1
    have : Nat.primeCounting N ≤ Q.card + Nat.sqrt N := by omega
    have : (Nat.primeCounting N : ℝ) ≤ Q.card + Nat.sqrt N := by exact_mod_cast this
    linarith
  -- pigeonhole over the reduced classes
  set t := (Finset.range M).filter (fun a => M.Coprime a) with ht
  have htcard : t.card = Nat.totient M := rfl
  have hmaps : ∀ p ∈ Q, p % M ∈ t := by
    intro p hp
    simp only [hQ, Finset.mem_filter, Finset.mem_Icc] at hp
    have hyp : y < p := by
      by_contra h
      have : p * p ≤ y * y := Nat.mul_le_mul (not_lt.1 h) (not_lt.1 h)
      omega
    have hcop := coprime_primorial_of_lt hp.2.1 hyp
    simp only [ht, Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt _ hM0, ?_⟩
    rw [Nat.Coprime, Nat.gcd_comm, ← Nat.gcd_rec]
    exact hcop
  have htne : t.Nonempty := ⟨1, by simp [ht]; omega⟩
  obtain ⟨a, hat, ha⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (b := (Q.card : ℝ) / Nat.totient M) hmaps htne (by
      rw [htcard, nsmul_eq_mul]; field_simp; rfl)
  have hfiber : Q.filter (fun p => p % M = a) = Pclass M N a := by
    rw [hQ, Pclass, Finset.filter_filter]
    apply Finset.filter_congr; intro p _; tauto
  rw [hfiber] at ha
  set P := Pclass M N a with hPdef
  have hPmod : ∀ p ∈ P, p % M = a := fun p hp => by
    simp only [hPdef, Pclass, Finset.mem_filter] at hp; exact hp.2.2.2
  -- `|𝒫*| log N ≥ N/((1 + ε) φ(M))`
  have hlow : (N : ℝ) / ((1 + ε) * Nat.totient M) ≤ P.card * Real.log N := by
    have h1 : (N : ℝ) / (1 + ε) ≤ ((Nat.primeCounting N : ℝ) - Nat.sqrt N) * Real.log N := by
      rw [lt_div_iff₀ hNpos] at hNlim
      rw [div_le_iff₀ (by linarith)]
      have := mul_le_mul_of_nonneg_left hNlim.le (show (0 : ℝ) ≤ 1 + ε by linarith)
      field_simp at this ⊢
      linarith
    have h2 : ((Nat.primeCounting N : ℝ) - Nat.sqrt N) * Real.log N ≤
        Nat.totient M * P.card * Real.log N := by
      apply mul_le_mul_of_nonneg_right _ hL.le
      have := mul_le_mul_of_nonneg_left ha hφ.le
      rw [mul_div_cancel₀ _ hφ.ne'] at this
      linarith
    rw [div_le_iff₀ (by positivity)]
    calc (N : ℝ) = (N : ℝ) / (1 + ε) * (1 + ε) := by field_simp
      _ ≤ Nat.totient M * P.card * Real.log N * (1 + ε) :=
          mul_le_mul_of_nonneg_right (h1.trans h2) (by linarith)
      _ = P.card * Real.log N * ((1 + ε) * Nat.totient M) := by ring
  have hPpos : (0 : ℝ) < P.card * Real.log N := lt_of_lt_of_le (by positivity) hlow
  -- `|𝒫*| ≥ 2`
  have hP2 : 2 ≤ P.card := by
    have h1 : (2 : ℝ) * Real.log N ≤ (N : ℝ) / ((1 + ε) * Nat.totient M) := by
      rw [le_div_iff₀ (by positivity)]
      have : Real.log N * (2 * (1 + ε) * Nat.totient M) ≤ N := by
        have := mul_le_mul_of_nonneg_right hNlog (show (0 : ℝ) ≤ 2 * (1 + ε) * Nat.totient M by
          positivity)
        rw [show 1 / (2 * (1 + ε) * (Nat.totient M : ℝ)) * N * (2 * (1 + ε) * Nat.totient M) = N by
          field_simp] at this
        exact this
      linarith
    have h2 : (2 : ℝ) * Real.log N ≤ P.card * Real.log N := h1.trans hlow
    have : (2 : ℝ) ≤ P.card := le_of_mul_le_mul_right h2 hL
    exact_mod_cast this
  refine ⟨a, (Finset.mem_filter.1 hat).2, ⟨hP2, fun p hp => ?_⟩, ?_, Kdep.ratPoints M,
    Kdep.card_ratPoints hM0, Kdep.wellSpaced_ratPoints_of_le hM0 hMN, ?_⟩
  · simp only [Pclass, Finset.mem_filter, Finset.mem_Icc] at hp
    exact ⟨hp.2.1, hp.2.2.1, hp.1.2⟩
  · unfold Kdep.Kpar
    rw [div_le_iff₀ hPpos]
    rw [div_le_iff₀ (by positivity)] at hlow
    linarith
  · intro x hx
    simp only [Kdep.ratPoints, Finset.mem_image, Finset.mem_range] at hx
    obtain ⟨j, -, rfl⟩ := hx
    unfold IsCusp
    have := Kdep.norm_T_at_rational_of_mod_eq P hM0 hPmod (j : ℤ)
    simp only [Int.cast_natCast] at this
    rw [this, div_one]

/-! ## `thm:Kdep`(c), last sentence: what [Ra24, Thm 1.1] gives (stretch) -/

/-- `280e/(e − 1) = 442.96… < 443`. -/
lemma two_eighty_e_lt : 280 * (Real.exp 1 / (Real.exp 1 - 1)) < 443 := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  rw [div_eq_mul_inv, ← mul_assoc, ← div_eq_mul_inv, div_lt_iff₀ (by linarith)]
  linarith

/-- **`thm:Kdep`(c), [Ra24] paragraph**: a large sieve inequality of the shape of [Ra26, Thm 2.4]
with the constant `280` of [Ra24, Thm 1.1], applied to `u_p = 1_{𝒫*}(p)` (hypothesis `hLS`,
an instance of [Ra24, Thm 1.1] for the given data; not a literature hypothesis of
`Hypotheses.lean`), gives `R ≤ 280 A'² log(2R)` and hence `R < 443 A'² log(560 A'²)`. -/
theorem ra24_corrected (N : ℕ) (hN : 2 ≤ N) (P : Finset ℕ) (hP : Kdep.RamareSetting N P)
    (δ A : ℝ) (hδ : 0 < δ) (hA : 1 ≤ A) (X : Finset ℝ) (hc : ∀ x ∈ X, IsCusp P A x)
    (hLS : ∑ x ∈ X, ‖∑ p ∈ Nat.primesLE ⌊(N : ℝ)⌋₊,
        (if p ∈ P then (1 : ℂ) else 0) * eC (x * p)‖ ^ 2 ≤
      280 * (((N : ℝ) + δ⁻¹) / Real.log N) * Real.log (2 * X.card) *
        ∑ p ∈ Nat.primesLE ⌊(N : ℝ)⌋₊, ‖(if p ∈ P then (1 : ℂ) else 0)‖ ^ 2) :
    (X.card : ℝ) ≤ 280 * (A ^ 2 * Kdep.Kpar P N * (1 + 1 / (N * δ))) * Real.log (2 * X.card) ∧
    (X.card : ℝ) < 443 * (A ^ 2 * Kdep.Kpar P N * (1 + 1 / (N * δ))) *
      Real.log (560 * (A ^ 2 * Kdep.Kpar P N * (1 + 1 / (N * δ)))) := by
  have h1 := ls_cusp_bound 280 N hN P hP δ A hδ hA X hc hLS
  refine ⟨h1, ?_⟩
  set S := A ^ 2 * Kdep.Kpar P N * (1 + 1 / (N * δ)) with hS
  have hK := Kpar_ge N hN P hP
  have hlog4 := log_four_lt
  have hlog4' : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hA2 : 1 ≤ A ^ 2 := one_le_pow₀ hA
  have hK0 : 0 < Kdep.Kpar P N := lt_of_lt_of_le (by positivity) hK
  have hfac : 1 ≤ 1 + 1 / (N * δ) := by
    have : 0 ≤ 1 / (N * δ) := by positivity
    linarith
  have hSK : Kdep.Kpar P N ≤ S := by
    rw [hS]
    calc Kdep.Kpar P N = 1 * Kdep.Kpar P N * 1 := by ring
      _ ≤ A ^ 2 * Kdep.Kpar P N * (1 + 1 / (N * δ)) := by gcongr
  have hS560 : 1 < 560 * S := by
    have h1' : (1 : ℝ) / (2 * 1.3863) < 1 / (2 * Real.log 4) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have e : (1 : ℝ) / (2 * 1.3863) = 10000 / 27726 := by norm_num
    linarith
  have hS0 : 0 < S := by linarith
  have hlogS : 0 < Real.log (560 * S) := Real.log_pos hS560
  rcases Nat.eq_zero_or_pos X.card with h0 | hpos
  · rw [h0, Nat.cast_zero]; positivity
  · have hR : (0 : ℝ) < X.card := by exact_mod_cast hpos
    have h2 := solve_R_le (280 * S) X.card (by positivity) hR h1
    rw [show 2 * (280 * S) = 560 * S by ring] at h2
    have h3 := two_eighty_e_lt
    have hpos' : 0 < S * Real.log (560 * S) := by positivity
    calc (X.card : ℝ) ≤ Real.exp 1 / (Real.exp 1 - 1) * (280 * S) * Real.log (560 * S) := h2
      _ = 280 * (Real.exp 1 / (Real.exp 1 - 1)) * (S * Real.log (560 * S)) := by ring
      _ < 443 * (S * Real.log (560 * S)) := by gcongr
      _ = 443 * S * Real.log (560 * S) := by ring

end

end Kdep2

end PaperA

#print axioms PaperA.Kdep2.pnt_ap_Pstar
#print axioms PaperA.Kdep2.not_ramareExplicit19
#print axioms PaperA.Kdep2.not_ramareExplicit20
#print axioms PaperA.Kdep2.not_ramareAsymptoticAtOne
#print axioms PaperA.Kdep2.no_uniform_bound
#print axioms PaperA.Kdep2.not_ramareExplicit_of_ratio
#print axioms PaperA.Kdep2.not_ramareAsymptoticAtOne_of_ratio
#print axioms PaperA.Kdep2.exists_unbounded
#print axioms PaperA.Kdep2.thm_Kdep_a
#print axioms PaperA.Kdep2.thm_Kdep_main
#print axioms PaperA.Kdep2.primorial_ratio_eq_prod
#print axioms PaperA.Kdep2.primorial_ratio_mertens
#print axioms PaperA.Kdep2.ratio_primorial_mono
#print axioms PaperA.Kdep2.not_ramareAsymptoticSecondReading
#print axioms PaperA.Kdep2.card_le_of_wellSpaced
#print axioms PaperA.Kdep2.le_Dmax
#print axioms PaperA.Kdep2.exists_card_eq_Dmax
#print axioms PaperA.Kdep2.Dmax_le
#print axioms PaperA.Kdep2.Dmax_mono
#print axioms PaperA.Kdep2.not_ramareThm17Upper
#print axioms PaperA.Kdep2.not_ramareThm17Integral
#print axioms PaperA.Kdep2.not_RaICTS_Thm92
#print axioms PaperA.Kdep2.not_RaICTS_ThmD
#print axioms PaperA.Kdep2.not_Ra24AttributedBound
#print axioms PaperA.Kdep2.ratio_primorial_11
#print axioms PaperA.Kdep2.ratio_primorial_13_bounds
#print axioms PaperA.Kdep2.gamma_gt
#print axioms PaperA.Kdep2.four_exp_gamma_log_two_bounds
#print axioms PaperA.Kdep2.ratio_11_lt
#print axioms PaperA.Kdep2.ratio_13_gt
#print axioms PaperA.Kdep2.log_two_mul_bounds
#print axioms PaperA.Kdep2.ratio_primorial_1583_bounds
#print axioms PaperA.Kdep2.ratio_primorial_1579_bounds
#print axioms PaperA.Kdep2.ratio_primorial_2351_bounds
#print axioms PaperA.Kdep2.ratio_primorial_2347_bounds
#print axioms PaperA.Kdep2.ratio_primorial_1579_lt
#print axioms PaperA.Kdep2.ratio_primorial_2347_lt
#print axioms PaperA.Kdep2.least_y_13
#print axioms PaperA.Kdep2.least_y_1583
#print axioms PaperA.Kdep2.least_y_2351
#print axioms PaperA.Kdep2.prop_corrected
#print axioms PaperA.Kdep2.prop_corrected_one_over_N
#print axioms PaperA.Kdep2.prop_corrected_asymp
#print axioms PaperA.Kdep2.gcdDiff_modEq
#print axioms PaperA.Kdep2.gcdDiff_coprime
#print axioms PaperA.Kdep2.gcdDiff_lt
#print axioms PaperA.Kdep2.gcdDiff_lt_K
#print axioms PaperA.Kdep2.prop_Aone_ii_upper
#print axioms PaperA.Kdep2.construct_M1
#print axioms PaperA.Kdep2.prop_Aone_ii_lower
#print axioms PaperA.Kdep2.rem_Kdep_BT
#print axioms PaperA.Kdep2.rem_Kdep_measure
#print axioms PaperA.Kdep2.rem_Kdep_measure_family
#print axioms PaperA.Kdep2.gammaLow_lt_gamma_lt_gammaUp
#print axioms PaperA.Kdep2.four_exp_gamma_log_two_sharp
#print axioms PaperA.Kdep2.rem_Kdep_pigeonhole
#print axioms PaperA.Kdep2.ra24_corrected
