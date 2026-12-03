import PaperA.Classical
import PaperA.Kdep2
import PaperA.Construction
import PaperA.FiniteCoset
import PaperA.FiniteProduct
import PaperA.ConstantSieve
import PaperA.ConstantMain
import PaperA.CuspCS
import PaperA.Mertens3
import PaperA.SelbergMajorant

/-!
# Paper A — final statements

This file restates every formalized statement of the paper in its **final** form.

**Interfaces.**  All *interface* hypotheses `H_<Module>_...` (props of `PaperA.Interface`, which
one module of the library proves and others took as arguments while they were written in
parallel) are discharged here by the theorems that prove them:

| interface `Prop` | discharged by |
|---|---|
| `Interface.Mertens2BigO` | `PaperA.Classical.mertens2_bigO` |
| `Interface.Mertens3BigO` | `PaperA.Classical.mertens3_bigO mertens_third` |
| `Interface.ErdosSum` | `PaperA.Classical.erdos_sum` |
| `Interface.LandauBound` | `PaperA.Classical.landau_bound mertens_third` |
| `Interface.VanLintRichert` | `PaperA.Classical.vanLint_richert` |
| `∀ z0 z, 8 ≤ z0 → 1 ≤ z → Interface.SieveMajorantPackage z0 z` | `PaperA.ConstantSieve.sieveMajorantPackage` |
| `H_PNT_AP` of `Counterexample.lean` (PNT in APs for `Pstar`) | `PaperA.Kdep2.pnt_ap_Pstar` (from Mathlib) |

**Two literature hypotheses are now theorems.**  `Hyp.MertensThird` is proved in
`Mertens3.lean` (`mertens_third` below) and `Hyp.SelbergMajorant` in `SelbergMajorant.lean`
(`lem_const_majorant` below).  Every theorem that needed one of them is stated twice:
`X_of_hyp` takes the hypothesis as an argument (kept for reference) and `X` is the final form,
with the hypothesis discharged.

**Remaining hypotheses** — literature `Prop`s of `PaperA/Hypotheses.lean` (namespace
`PaperA.Hyp`), always explicit arguments:

* `H_SW : Hyp.SiegelWalfisz` — Siegel–Walfisz, power-of-log error ([Da00, Ch. 22]);
* `H_BT : Hyp.BrunTitchmarshMV` — Brun–Titchmarsh, Montgomery–Vaughan form ([MV73, Thm 2]);
* `H_Ra24 : Hyp.RamareThm24Explicit`, `H_Ra24' : Hyp.RamareThm24Asymptotic` — [Ra26, Thm 2.4];
* `H_Ra24old : Hyp.Ramare24Thm11` — [Ra24, Thm 1.1] (only `thm_Kdep_c_Ra24`);
* `H_RS5 : Hyp.RS62Theorem5` — [RS62, Thm 5] (only the explicit constants `430` and `4600`;
  the `∃ C` forms are unconditional);
* `H_RS1 : Hyp.RS62Theorem1Upper` — [RS62, Thm 1 (3.2)] (only `D0_prime_card_le_RS`, which is
  not a paper label).

Theorems are named after the paper labels (`thm:Kdep` ↦ `thm_Kdep`, `prop:Aone`(ii) ↦
`prop_Aone_ii`, …).  Theorems whose module version already has its final form are restated
with `alias` (same type, new name); all others are stated in full below.

## Main results (paper label ↦ final Lean name ↦ remaining `Hyp` hypotheses)

| paper | `PaperA.Final.` | remaining hypotheses |
|---|---|---|
| `thm:Kdep` (main, `M/φ(M) = ∏ p/(p−1)`) | `thm_Kdep`, `thm_Kdep_eventually` | — |
| `eq:intro-Kdep` (`(e^γ + o(1)) log y`) | `thm_Kdep_mertens` | — |
| `thm:Kdep`(a) | `thm_Kdep_a`, `thm_Kdep_a_no_uniform_bound`, `thm_Kdep_a_no_uniform_bound_from` | — |
| `thm:Kdep`(b) | `thm_Kdep_b`, `thm_Kdep_b_of_ratio` | — |
| `thm:Kdep`(c) | `thm_Kdep_c`, `thm_Kdep_c_RaICTS_parts`; `thm_Kdep_c_Ra24` | —; `Ramare24Thm11` |
| `prop:corrected` | `prop_corrected`, `prop_corrected_asymp` | `RamareThm24Explicit` (+ `RamareThm24Asymptotic`) |
| `thm:constant` | `thm_constant_R`, `thm_constant_s`, `thm_constant_dual` | — |
| `cor:cuspconst` | `cor_cuspconst`, `cor_cuspconst_one_over_N` | — |
| `prop:Aone`(i) | `prop_Aone_i` | — |
| `prop:Aone`(ii) | `prop_Aone_ii` | `SiegelWalfisz` |
| `thm:construction` (fixed `m₁`) | `thm_construction_fixed` | — |
| `thm:construction`(i), (ii)–(iii), ratio | `thm_construction_i`, `thm_construction_ii_iii`, `thm_construction_ratio` | `SiegelWalfisz` |
| `thm:construction`, `m₁ = Q_y` | `thm_construction_Qy` (`thm_construction_Qy_loglog` unconditional) | `SiegelWalfisz` |
| `thm:construction`, last sentence; `cor:s5-monotone` | `thm_construction_f_lower_bound`, `cor_s5_monotone` | — |
| `thm:finite`(a) | `thm_finite_a`, `thm_finite_a_full` | — |
| `thm:finite`(b), `lem:moment` | `thm_finite_b`, `lem_moment` (absolute `C`) | — |
| `thm:finite`(b), `lem:moment` with `4600`, `430` | `thm_finite_b_4600`, `lem_moment_430` | `RS62Theorem5` |
| `thm:finite`(c) | `thm_finite_c`; sharpness `prop_s6_coset_primorial` | — |
| `lem:remarks-Kone`, `rem:s6-K1` | `lem_remarks_Kone` | — |

The other lemmas and remarks (`lem:prelim-*`, `lem:Kdep-*`, `rem:Kdep-*`, `lem:const-*`,
`prop:const-*`, `rem:const-*`, `lem:s5-*`, `prop:s5-*`, `rem:s5-*`, `lem:s6-*`, `prop:s6-*`,
`rem:s6-*`) are below, each with its label in the docstring.

## Deviations recorded here
* `N` is a natural number in all statements about sets of primes `𝒫*` (project convention,
  `Kdep.RamareSetting`); the paper allows real `N ≥ 2`.  Theorem 1.3 (`thm_constant_*`,
  `prop_const_*`, the large sieve) is stated for real `N`.
* `prop_const_explicit` is the paper's statement with `η = η(z₀)`; the older form with "some
  `η` with the same bounds" is `prop_const_explicit_of_hyp`.
* Selberg's majorant is proved continuous, not smooth (as in `Hyp.SelbergMajorant`; smoothness is
  never used).

No `sorry`, no axioms, no `native_decide`.  The end of the file prints the axioms of every
theorem.
-/

namespace PaperA.Final

open Filter Topology

local notation "eγ" => Real.exp Real.eulerMascheroniConstant

/-! ## §0 Two classical theorems proved in the library

`Hyp.MertensThird` and `Hyp.SelbergMajorant` were literature hypotheses while the library was
written; both are now proved (`Mertens3.lean`, `SelbergMajorant.lean`).  Every theorem below that
needed one of them is stated twice: `X_of_hyp` keeps the hypothesis as an argument, and `X` (the
final form) has it discharged. -/

/-- **Mertens' third theorem** (§2.4, ratio form): `(∏_{p≤x} p/(p−1))/log x → e^γ`.
**Unconditional** (`Mertens3.mertensThird`). -/
theorem mertens_third : Hyp.MertensThird := PaperA.Mertens3.mertensThird

/-- **`lem:const-majorant`** (Selberg's majorant of `[0, N]` with `∫ψ = N + δ⁻¹` and `ψ̂ = 0` off
`[−δ, δ]`; continuous, not claimed smooth).  **Unconditional**
(`SelbergMajorant.selbergMajorant`). -/
theorem lem_const_majorant : Hyp.SelbergMajorant := PaperA.SelbergMajorant.selbergMajorant

/-- Mertens' third theorem, product form: `∏_{p≤x} (1 − 1/p) · log x → e^{−γ}`.
**Unconditional.** -/
theorem mertens_third_inv :
    Tendsto (fun x : ℝ => (∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - 1 / (p : ℝ))) * Real.log x) atTop
      (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) :=
  PaperA.Mertens3.mertens3_inv

/-! ## §2 Preliminaries -/

/-- `subsec:prelim-notation`: a `δ`-well spaced subset of `ℝ/ℤ` has at most `max(1, 1/δ)`
points. -/
alias prelim_card_le_of_wellSpaced := Kdep2.card_le_of_wellSpaced

/-- `subsec:prelim-notation`: `D(𝒫*, A) = ℛ(𝒫*, A)` (`Kdep2.Dmax`) is attained. -/
alias prelim_exists_card_eq_Dmax := Kdep2.exists_card_eq_Dmax

/-- `subsec:prelim-notation`: every `1/N`-well spaced set of `A`-cusps has at most `D(𝒫*, A)`
points. -/
alias prelim_le_Dmax := Kdep2.le_Dmax

/-- `subsec:prelim-notation`: `D(𝒫*, A) ≤ N`. -/
alias prelim_Dmax_le := Kdep2.Dmax_le

/-- `subsec:prelim-notation`: `ℛ(𝒫*, A)` is non-decreasing in `A`. -/
alias prelim_Dmax_mono := Kdep2.Dmax_mono

/-- **`lem:prelim-ramanujan`(iii)** (squarefree `m`, every `b`):
`c_m(b) = μ(m/(b,m)) φ((b,m))`, `c_m(b) = μ(m)` for units, `|c_m(b)| = φ(m)/φ(m/(b,m))`.
Unconditional. -/
theorem lem_prelim_ramanujan_iii {m : ℕ} [NeZero m] (hsq : Squarefree m) (b : ZMod m) :
    GaussFlat.ramSum b =
        (ArithmeticFunction.moebius (m / Nat.gcd b.val m) : ℂ) * (Nat.totient (Nat.gcd b.val m) : ℂ) ∧
      (IsUnit b → GaussFlat.ramSum b = (ArithmeticFunction.moebius m : ℂ)) ∧
      ‖GaussFlat.ramSum b‖ = (Nat.totient m : ℝ) / (Nat.totient (m / Nat.gcd b.val m) : ℝ) :=
  ⟨FiniteCoset.ramSum_eq hsq b, fun hb => FiniteCoset.ramSum_eq_moebius_of_isUnit hsq b hb,
    FiniteCoset.norm_ramSum_eq hsq b⟩

/-- **`lem:prelim-ramanujan`(ii)**, in the CRT form used by the library: for coprime `m, n`,
`c_{mn}(b) = c_m(n⁻¹ b) c_n(m⁻¹ b)`.  (The paper's `c_{qr}(n) = c_q(n) c_r(n)` follows because
`c_m` is invariant under multiplication by units; that last step is not stated separately.)
Unconditional. -/
alias lem_prelim_ramanujan_ii_crt := GaussFlat.ramSum_mul

/-- **`lem:prelim-ramanujan`**, values at a prime: `c_p(b) = −1` for `b ≠ 0`.  Unconditional. -/
alias lem_prelim_ramanujan_prime := GaussFlat.ramSum_prime

/-- **`lem:prelim-ramanujan`(iv)**: `d · 1_{d ∣ n} = ∑_{q ∣ d} c_q(n)`.  Unconditional. -/
alias lem_prelim_ramanujan_iv := ConstantSieve.indicator_eq_sum_ramanujanC

/-- **`lem:prelim-gauss`**, Jacobi-symbol case (the case used in the paper): for odd squarefree
`m₁`, the Jacobi symbol is a primitive character, `∑_x χ(x) e(bx/m₁) = χ(b) τ(χ)` for every
`b`, `|τ(χ)| = √m₁` and `τ(χ)² = χ(−1) m₁`.  Unconditional.  (The general statement for an
arbitrary primitive character is Mathlib's `gaussSum_mulShift_of_isPrimitive` /
`DirichletCharacter.norm_gaussSum_stdAddChar`.) -/
theorem lem_prelim_gauss_jacobi {m₁ : ℕ} [NeZero m₁] (hsq : Squarefree m₁) (hodd : Odd m₁) :
    (Construction.jacobiChar m₁).IsPrimitive ∧
      (∀ b : ZMod m₁, GaussFlat.Gj m₁ b = (GaussFlat.jac m₁ b : ℂ) * GaussFlat.Gj m₁ 1) ∧
      ‖GaussFlat.Gj m₁ 1‖ = Real.sqrt m₁ ∧
      GaussFlat.Gj m₁ 1 ^ 2 = (GaussFlat.jac m₁ (-1) : ℂ) * m₁ :=
  ⟨Construction.jacobiChar_isPrimitive hsq hodd, Construction.Gj_eq hsq hodd,
    Construction.norm_Gj_one hsq hodd, Construction.Gj_one_sq hsq hodd⟩

/-- **`lem:prelim-pnt`(i)**, the `li` part (weaker form): `li(x) = x/log x + O(x/log² x)`.
Unconditional. -/
alias lem_prelim_pnt_i_li := Construction.li_asymp

/-- **`lem:prelim-pnt`(ii)** (fixed modulus, asymptotic form without error term, from Mathlib's
PNT in arithmetic progressions): `#{p ∈ [√N, N] : p ≡ a mod q} · log N / N → 1/φ(q)`.
Unconditional. -/
alias lem_prelim_pnt_ii := Construction.tendsto_cntAP

/-- **`lem:prelim-pnt`(iii)** (Siegel–Walfisz) in the `li`-free form used by the library; this is
the hypothesis `Hyp.SiegelWalfisz` itself (`Hyp.SiegelWalfisz.uniform_pi`). -/
alias lem_prelim_pnt_iii := Hyp.SiegelWalfisz.uniform_pi

/-- **`eq:prelim-mertens`**, conditional form: `∏_{p≤x} p/(p−1) = e^γ log x + O(1)` for
`x ≥ 2`, from `Hyp.MertensThird` (ratio form), which identifies the constant. -/
theorem eq_prelim_mertens_of_hyp (H_Mertens : Hyp.MertensThird) :
    ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
      |∏ p ∈ Nat.primesLE ⌊x⌋₊, ((p : ℝ) / ((p : ℝ) - 1)) - eγ * Real.log x| ≤ C :=
  PaperA.Classical.mertens3_bigO H_Mertens

/-- **`eq:prelim-mertens`**: `∏_{p≤x} p/(p−1) = e^γ log x + O(1)` for `x ≥ 2`.
**Unconditional.** -/
theorem eq_prelim_mertens :
    ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
      |∏ p ∈ Nat.primesLE ⌊x⌋₊, ((p : ℝ) / ((p : ℝ) - 1)) - eγ * Real.log x| ≤ C :=
  eq_prelim_mertens_of_hyp mertens_third

/-- Mertens' second theorem with bounded error (§2.4): `|∑_{p≤x} 1/p − log log x| ≤ C`.
Unconditional. -/
theorem prelim_mertens2 :
    ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
      |∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p - Real.log (Real.log x)| ≤ C :=
  PaperA.Classical.mertens2_bigO

/-- **`lem:prelim-landau`**, conditional form (from `Hyp.MertensThird`). -/
theorem lem_prelim_landau_of_hyp (H_Mertens : Hyp.MertensThird) :
    (∀ ε : ℝ, 0 < ε → ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
      (n : ℝ) / Nat.totient n ≤ (eγ + ε) * Real.log (Real.log n)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ n : ℕ, 0 < n → (Nat.totient n : ℝ) ≤ x →
      (n : ℝ) ≤ (eγ + ε) * x * Real.log (Real.log x)) :=
  ⟨PaperA.Classical.landau_ratio H_Mertens, PaperA.Classical.landau_bound H_Mertens⟩

/-- **`lem:prelim-landau`**: `n/φ(n) ≤ (e^γ + o(1)) log log n`, and `φ(n) ≤ x` implies
`n ≤ (e^γ + o(1)) x log log x` uniformly in `n`.  **Unconditional.** -/
theorem lem_prelim_landau :
    (∀ ε : ℝ, 0 < ε → ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
      (n : ℝ) / Nat.totient n ≤ (eγ + ε) * Real.log (Real.log n)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ n : ℕ, 0 < n → (Nat.totient n : ℝ) ≤ x →
      (n : ℝ) ≤ (eγ + ε) * x * Real.log (Real.log x)) :=
  lem_prelim_landau_of_hyp mertens_third

/-- **`lem:prelim-erdos`**: `#{n ≥ 1 : φ(n) ≤ X} ≤ 11X`, `∑_{φ(n) ≤ X} φ(n) ≤ 11X²`, and
`F(X) = ∑_{q squarefree, φ(q) ≤ X} φ(q) ≤ 11X²` (every finite truncation).  Unconditional
(the proof differs from the paper's: partial summation with `C' ≤ 85/12`). -/
theorem lem_prelim_erdos :
    (∀ X : ℝ, 0 < X → ∀ S : Finset ℕ, (∀ n ∈ S, 1 ≤ n ∧ (Nat.totient n : ℝ) ≤ X) →
      (S.card : ℝ) ≤ 11 * X) ∧
    (∀ X : ℝ, 0 < X → ∀ S : Finset ℕ, (∀ n ∈ S, 1 ≤ n ∧ (Nat.totient n : ℝ) ≤ X) →
      ∑ n ∈ S, (Nat.totient n : ℝ) ≤ 11 * X ^ 2) ∧
    (∀ X : ℝ, 0 < X → ∀ B : ℕ,
      ∑ q ∈ (Finset.Icc 1 B).filter (fun q => Squarefree q ∧ (Nat.totient q : ℝ) ≤ X),
        (Nat.totient q : ℝ) ≤ 11 * X ^ 2) :=
  ⟨PaperA.Classical.erdos_count, PaperA.Classical.erdos_sum,
    fun X hX B => PaperA.Classical.erdos_F X hX B⟩

/-! ## §1.2, §3: Theorem 1.1 (`thm:Kdep`), Proposition 1.2, Proposition 1.5 -/

/-- **`lem:Kdep-coset`(i)**: for fixed `M ≥ 2`, `|𝒫*_N| log N φ(M)/N → 1`, where
`𝒫*_N = {p ∈ [√N, N] : p ≡ 1 mod M}`.  Unconditional (Mathlib's PNT in APs). -/
alias lem_Kdep_coset_i := Kdep2.pnt_ap_Pstar

/-- **`lem:Kdep-coset`(ii)**: if all `p ∈ P` are `≡ 1 mod M` and `0 < M ≤ N`, then
`|T(j/M)| = |P|` for every `j`, and `{j/M : 0 ≤ j < M}` is a `1/N`-well spaced set of `M`
one-cusps.  Unconditional. -/
theorem lem_Kdep_coset_ii (P : Finset ℕ) {M N : ℕ} (hM : 0 < M) (hMN : M ≤ N)
    (hP : ∀ p ∈ P, p % M = 1) :
    (∀ j : ℤ, ‖T P ((j : ℝ) / M)‖ = P.card) ∧ (Kdep.ratPoints M).card = M ∧
      WellSpaced (1 / (N : ℝ)) (Kdep.ratPoints M) ∧ ∀ x ∈ Kdep.ratPoints M, IsCusp P 1 x :=
  ⟨Kdep.norm_T_at_rational P hM hP, Kdep.card_ratPoints hM, Kdep.wellSpaced_ratPoints_of_le hM hMN,
    Kdep.isCusp_ratPoints P hM hP⟩

/-- **`lem:Kdep-numerics`(i)**: `M₁₃ = 30030`, `φ(M₁₃) = 5760`, `5.21354 < M₁₃/φ(M₁₃) < 5.21355`,
`4.93818 < 4e^γ log 2 < 4.93819`, `M₁₃/φ(M₁₃) > 4e^γ log 2`, and `M₁₁/φ(M₁₁) = 4.8125 < 4e^γ log 2`.
Unconditional. -/
theorem lem_Kdep_numerics_i :
    primorial 13 = 30030 ∧ Nat.totient 30030 = 5760 ∧
      (5.21354 < (primorial 13 : ℝ) / (Nat.totient (primorial 13) : ℝ) ∧
        (primorial 13 : ℝ) / (Nat.totient (primorial 13) : ℝ) < 5.21355) ∧
      (4.93818 < 4 * eγ * Real.log 2 ∧ 4 * eγ * Real.log 2 < 4.93819) ∧
      4 * eγ * Real.log 2 < (primorial 13 : ℝ) / (Nat.totient (primorial 13) : ℝ) ∧
      (primorial 11 : ℝ) / (Nat.totient (primorial 11) : ℝ) = 4.8125 ∧
      (primorial 11 : ℝ) / (Nat.totient (primorial 11) : ℝ) < 4 * eγ * Real.log 2 :=
  ⟨Kdep.primorial_13, Kdep.totient_30030, Kdep2.ratio_primorial_13_bounds,
    Kdep2.four_exp_gamma_log_two_sharp, Kdep2.ratio_13_gt, Kdep2.ratio_primorial_11,
    Kdep2.ratio_11_lt⟩

/-- **`lem:Kdep-numerics`(ii),(iii)** and the five-decimal values of `19 log 2`, `20 log 2`.
Unconditional. -/
theorem lem_Kdep_numerics_ii_iii :
    (13.17603 < (primorial 1583 : ℝ) / (Nat.totient (primorial 1583) : ℝ) ∧
      (primorial 1583 : ℝ) / (Nat.totient (primorial 1583) : ℝ) < 13.17604) ∧
    (13.16770 < (primorial 1579 : ℝ) / (Nat.totient (primorial 1579) : ℝ) ∧
      (primorial 1579 : ℝ) / (Nat.totient (primorial 1579) : ℝ) < 13.16771) ∧
    (13.86402 < (primorial 2351 : ℝ) / (Nat.totient (primorial 2351) : ℝ) ∧
      (primorial 2351 : ℝ) / (Nat.totient (primorial 2351) : ℝ) < 13.86403) ∧
    (13.85813 < (primorial 2347 : ℝ) / (Nat.totient (primorial 2347) : ℝ) ∧
      (primorial 2347 : ℝ) / (Nat.totient (primorial 2347) : ℝ) < 13.85814) ∧
    (13.16979 < 19 * Real.log 2 ∧ 19 * Real.log 2 < 13.16980 ∧
      13.86294 < 20 * Real.log 2 ∧ 20 * Real.log 2 < 13.86295) :=
  ⟨Kdep2.ratio_primorial_1583_bounds, Kdep2.ratio_primorial_1579_bounds,
    Kdep2.ratio_primorial_2351_bounds, Kdep2.ratio_primorial_2347_bounds, Kdep2.log_two_mul_bounds⟩

/-- **`lem:Kdep-numerics`, last sentence**: `y ↦ M_y/φ(M_y)` is monotone, and `y = 13, 1583, 2351`
are the least `y` with `M_y/φ(M_y)` above `4e^γ log 2`, `19 log 2`, `20 log 2`.  Unconditional. -/
theorem lem_Kdep_numerics_minimal :
    Monotone (fun y : ℕ => (primorial y : ℝ) / (Nat.totient (primorial y) : ℝ)) ∧
    (∀ y : ℕ, y < 13 → (primorial y : ℝ) / (Nat.totient (primorial y) : ℝ) < 4 * eγ * Real.log 2) ∧
    (∀ y : ℕ, y < 1583 → (primorial y : ℝ) / (Nat.totient (primorial y) : ℝ) < 19 * Real.log 2) ∧
    (∀ y : ℕ, y < 2351 → (primorial y : ℝ) / (Nat.totient (primorial y) : ℝ) < 20 * Real.log 2) ∧
    4 * eγ * Real.log 2 < (primorial 13 : ℝ) / (Nat.totient (primorial 13) : ℝ) ∧
    19 * Real.log 2 < (primorial 1583 : ℝ) / (Nat.totient (primorial 1583) : ℝ) ∧
    20 * Real.log 2 < (primorial 2351 : ℝ) / (Nat.totient (primorial 2351) : ℝ) :=
  ⟨Kdep2.ratio_primorial_mono, Kdep2.least_y_13, Kdep2.least_y_1583, Kdep2.least_y_2351,
    Kdep2.ratio_13_gt, Kdep.ratio_primorial_1583, Kdep.ratio_primorial_2351⟩

/-- **Theorem 1.1 (`thm:Kdep`), main statement.**  Let `y ≥ 2`, `M = ∏_{p≤y} p` and
`𝒫* = {p ∈ [√N, N] : p ≡ 1 mod M}`.  For all large `N`: `M ≤ N`, `𝒫*` is in Ramaré's setting
(`|𝒫*| ≥ 2`, primes in `[√N, N]`), and it has a `1/N`-well spaced set of `M` one-cusps
(`ℛ(𝒫*, 1) ≥ M`); `K/φ(M) → 1`; for every `ε > 0`, eventually `ℛ(𝒫*,1)/K ≥ (1−ε) M/φ(M)`;
and `M/φ(M) = ∏_{p≤y} p/(p−1)`.  **Unconditional.** -/
theorem thm_Kdep (y : ℕ) (hy : 2 ≤ y) :
    ((∀ᶠ N : ℕ in atTop, primorial y ≤ N ∧ Kdep.RamareSetting N (Kdep.Pstar (primorial y) N) ∧
        ∃ X : Finset ℝ, X.card = primorial y ∧ WellSpaced (1 / (N : ℝ)) X ∧
          ∀ x ∈ X, IsCusp (Kdep.Pstar (primorial y) N) 1 x) ∧
      Tendsto (fun N : ℕ => Kdep.Kpar (Kdep.Pstar (primorial y) N) N /
        (Nat.totient (primorial y) : ℝ)) atTop (𝓝 1) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∃ X : Finset ℝ, WellSpaced (1 / (N : ℝ)) X ∧
        (∀ x ∈ X, IsCusp (Kdep.Pstar (primorial y) N) 1 x) ∧
        (1 - ε) * ((primorial y : ℝ) / (Nat.totient (primorial y) : ℝ)) ≤
          (X.card : ℝ) / Kdep.Kpar (Kdep.Pstar (primorial y) N) N)) ∧
    (primorial y : ℝ) / (Nat.totient (primorial y) : ℝ) =
      ∏ p ∈ Nat.primesLE y, ((p : ℝ) / ((p : ℝ) - 1)) :=
  ⟨Kdep2.thm_Kdep_main y hy, Kdep2.primorial_ratio_eq_prod y⟩

/-- **Theorem 1.1, `eq:intro-Kdep` (asymptotic part)**, conditional form. -/
theorem thm_Kdep_mertens_of_hyp (H_Mertens : Hyp.MertensThird) :
    Tendsto (fun y : ℕ => ((primorial y : ℝ) / (Nat.totient (primorial y) : ℝ)) / Real.log y)
      atTop (𝓝 eγ) :=
  Kdep2.primorial_ratio_mertens H_Mertens

/-- **Theorem 1.1, `eq:intro-Kdep` (asymptotic part)**: `M_y/φ(M_y) = (e^γ + o(1)) log y`.
**Unconditional.** -/
theorem thm_Kdep_mertens :
    Tendsto (fun y : ℕ => ((primorial y : ℝ) / (Nat.totient (primorial y) : ℝ)) / Real.log y)
      atTop (𝓝 eγ) :=
  thm_Kdep_mertens_of_hyp mertens_third

/-- **Theorem 1.1, general fixed modulus** (the `H_PNT_AP` hypothesis of
`Kdep.eventually_counterexample` discharged by `Kdep2.pnt_ap_Pstar`): for every `M ≥ 2` and
`C ≥ 0` with `C log 2 · φ(M) < M`, for all large `N`, `N ≥ 10⁴`, `Pstar M N` is in Ramaré's
setting and has a `1/N`-well spaced set of `M` one-cusps with `M > C·1²·K·log(2·1)`.
**Unconditional.** -/
theorem thm_Kdep_eventually (C : ℝ) {M : ℕ} (hM : 2 ≤ M) (hC : 0 ≤ C)
    (hnum : C * Real.log 2 * (Nat.totient M : ℝ) < M) :
    ∀ᶠ N : ℕ in atTop, 10 ^ 4 ≤ N ∧ Kdep.RamareSetting N (Kdep.Pstar M N) ∧
      ∃ X : Finset ℝ, X.card = M ∧ WellSpaced (1 / (N : ℝ)) X ∧
        (∀ x ∈ X, IsCusp (Kdep.Pstar M N) 1 x) ∧
        C * 1 ^ 2 * Kdep.Kpar (Kdep.Pstar M N) N * Real.log (2 * 1) < X.card :=
  Kdep.eventually_counterexample C (by omega) hC hnum (Kdep2.pnt_ap_Pstar M hM)

/-- **Theorem 1.1(a)**: for every `A ≥ 1`, `N₁` and `B` there are `N ≥ N₁`, `𝒫*` in Ramaré's
setting and a `1/N`-well spaced set `X` of `A`-cusps with `|X|/K > B`.  **Unconditional.** -/
theorem thm_Kdep_a (A : ℝ) (hA : 1 ≤ A) (N₁ : ℕ) (B : ℝ) :
    ∃ N : ℕ, N₁ ≤ N ∧ ∃ P : Finset ℕ, Kdep.RamareSetting N P ∧ ∃ X : Finset ℝ,
      WellSpaced (1 / (N : ℝ)) X ∧ (∀ x ∈ X, IsCusp P A x) ∧ B < (X.card : ℝ) / Kdep.Kpar P N :=
  Kdep2.thm_Kdep_a A hA N₁ B

/-- **Theorem 1.1(a), second sentence**: no bound `ℛ(𝒫*, A) ≤ F(A) K` (for all `N ≥ 10⁴`, all
`𝒫*` in Ramaré's setting, all `A ≥ 1`) holds, for any `F`.  **Unconditional.**  (Threshold
`10⁴`; the form with an arbitrary threshold is `thm_Kdep_a_no_uniform_bound_from`.) -/
theorem thm_Kdep_a_no_uniform_bound (F : ℝ → ℝ) : ¬ Kdep.UniformCuspBound F :=
  Kdep2.no_uniform_bound F

/-- The bound `ℛ(𝒫*, A) ≤ F(A) K` for all `N ≥ N₀`, all `𝒫*` in Ramaré's setting and all
`A ≥ 1` (`Kdep.UniformCuspBound` with an arbitrary threshold `N₀`). -/
def UniformCuspBoundFrom (F : ℝ → ℝ) (N₀ : ℕ) : Prop :=
  ∀ N : ℕ, N₀ ≤ N → ∀ P : Finset ℕ, Kdep.RamareSetting N P → ∀ A : ℝ, 1 ≤ A →
    ∀ X : Finset ℝ, WellSpaced (1 / (N : ℝ)) X → (∀ x ∈ X, IsCusp P A x) →
      (X.card : ℝ) ≤ F A * Kdep.Kpar P N

/-- **Theorem 1.1(a), second sentence, any threshold**: for every `F` and every `N₀`, the bound
`ℛ(𝒫*, A) ≤ F(A) K` fails for some `N ≥ N₀`.  **Unconditional.** -/
theorem thm_Kdep_a_no_uniform_bound_from (F : ℝ → ℝ) (N₀ : ℕ) : ¬ UniformCuspBoundFrom F N₀ := by
  intro h
  obtain ⟨N, hN, -, P, hset, -, X, hws, hc, hlt, -⟩ := Kdep2.exists_unbounded (F 1) N₀
  have := h N hN P hset 1 le_rfl X hws hc
  linarith

/-- **Theorem 1.1(b)**: read uniformly in `K`, Ramaré's explicit bounds `19 A²K log(2A)`
(`N ≥ 10⁴`) and `20 A²K log(2A)` (abstract) are false; the asymptotic form
`(4e^γ + o(1)) A²K log(2A)` is false at `A = 1` when `o(1) → 0` as `N → ∞`, and also under the
second reading (`o(1) → 0` only when `N`, `A`, `|X|` all tend to `∞`).  **Unconditional.** -/
theorem thm_Kdep_b :
    ¬ Kdep.RamareExplicitBound 19 ∧ ¬ Kdep.RamareExplicitBound 20 ∧
      ¬ Kdep.RamareAsymptoticBoundAtOne ∧ ¬ Kdep2.RamareAsymptoticSecondReading :=
  ⟨Kdep2.not_ramareExplicit19, Kdep2.not_ramareExplicit20, Kdep2.not_ramareAsymptoticAtOne,
    Kdep2.not_ramareAsymptoticSecondReading⟩

/-- **Theorem 1.1(b), general form**: the explicit form with constant `C` fails as soon as
`M_y/φ(M_y) > C log 2` for some `y ≥ 2`; the asymptotic form fails as soon as
`M_y/φ(M_y) > 4e^γ log 2`.  **Unconditional.** -/
theorem thm_Kdep_b_of_ratio (y : ℕ) (hy : 2 ≤ y) :
    (∀ C : ℝ, 0 ≤ C → C * Real.log 2 < (primorial y : ℝ) / (Nat.totient (primorial y) : ℝ) →
      ¬ Kdep.RamareExplicitBound C) ∧
    (4 * eγ * Real.log 2 < (primorial y : ℝ) / (Nat.totient (primorial y) : ℝ) →
      ¬ Kdep.RamareAsymptoticBoundAtOne) :=
  ⟨fun C hC h => Kdep2.not_ramareExplicit_of_ratio C hC y hy h,
    fun h => Kdep2.not_ramareAsymptoticAtOne_of_ratio y hy h⟩

/-- **Theorem 1.1(c)**: read uniformly in `K`, the pointwise and the integrated upper bounds of
[Ra26, Thm 1.7] fail for every `C₂` and every threshold `N₀`; so do [RaICTS] Theorems 9.2 and D;
and so does the bound `O(A²K log A)` attributed to [Ra24] (for every `C`, `N₀`).
**Unconditional.** -/
theorem thm_Kdep_c :
    (∀ (C₂ : ℝ) (N₀ : ℕ), ¬ Kdep2.RamareThm17Upper C₂ N₀ ∧ ¬ Kdep2.RamareThm17Integral C₂ N₀ ∧
      ¬ Kdep2.RaICTS_ThmD C₂ N₀) ∧
    ¬ Kdep2.RaICTS_Thm92 ∧ ∀ (C : ℝ) (N₀ : ℕ), ¬ Kdep2.Ra24AttributedBound C N₀ :=
  ⟨fun C₂ N₀ => ⟨Kdep2.not_ramareThm17Upper C₂ N₀, Kdep2.not_ramareThm17Integral C₂ N₀,
      Kdep2.not_RaICTS_ThmD C₂ N₀⟩,
    Kdep2.not_RaICTS_Thm92, Kdep2.not_Ra24AttributedBound⟩

/-- **Theorem 1.1(c), [RaICTS] Theorems 9.2 and D, each part separately**: both conjuncts of
Theorem 9.2 (the explicit bound with `19` and the asymptotic bound at `A = 1`) fail, and both
parts of Theorem D (= [Ra26, Thm 1.7]: pointwise and integrated bounds) fail for every `C₂`, `N₀`.
**Unconditional.** -/
theorem thm_Kdep_c_RaICTS_parts :
    (¬ Kdep.RamareExplicitBound 19 ∧ ¬ Kdep.RamareAsymptoticBoundAtOne) ∧
    ∀ (C₂ : ℝ) (N₀ : ℕ), ¬ Kdep2.RamareThm17Upper C₂ N₀ ∧ ¬ Kdep2.RamareThm17Integral C₂ N₀ :=
  ⟨⟨Kdep2.not_ramareExplicit19, Kdep2.not_ramareAsymptoticAtOne⟩, fun C₂ N₀ =>
    ⟨Kdep2.not_ramareThm17Upper C₂ N₀, Kdep2.not_ramareThm17Integral C₂ N₀⟩⟩

/-- **Theorem 1.1(c), [Ra24] paragraph**: from the large sieve inequality of [Ra24, Thm 1.1]
(`Hyp.Ramare24Thm11`: the shape of [Ra26, Thm 2.4] with constant `280`, `N ≥ 1000`), every
`δ`-well spaced set of `A`-cusps satisfies `R ≤ 280 A'² log(2R)` and
`R < 443 A'² log(560 A'²)`.  Needs `Hyp.Ramare24Thm11`. -/
theorem thm_Kdep_c_Ra24 (H_Ra24old : Hyp.Ramare24Thm11) (N : ℕ) (hN : 1000 ≤ N)
    (P : Finset ℕ) (hP : Kdep.RamareSetting N P) (δ A : ℝ) (hδ : 0 < δ) (hA : 1 ≤ A)
    (X : Finset ℝ) (hX : WellSpaced δ X) (hc : ∀ x ∈ X, IsCusp P A x) :
    (X.card : ℝ) ≤ 280 * (A ^ 2 * Kdep.Kpar P N * (1 + 1 / (N * δ))) * Real.log (2 * X.card) ∧
      (X.card : ℝ) < 443 * (A ^ 2 * Kdep.Kpar P N * (1 + 1 / (N * δ))) *
        Real.log (560 * (A ^ 2 * Kdep.Kpar P N * (1 + 1 / (N * δ)))) :=
  Kdep2.ra24_corrected N (by omega) P hP δ A hδ hA X hc
    (H_Ra24old N δ (by exact_mod_cast hN) hδ X hX _)

/-- **`rem:Kdep-measure`**: if all `p ∈ 𝒫*` are `≡ 1 mod M`, `0 < M ≤ N` and `𝒫* ⊂ [1, N]`, then
the measure of `𝒞(𝒫*, 2)` (on `(0,1]`) is at least `M/(2πN)`.  Unconditional. -/
alias rem_Kdep_measure := Kdep2.rem_Kdep_measure

/-- **`rem:Kdep-measure`**, for the family of Theorem 1.1.  Unconditional. -/
alias rem_Kdep_measure_family := Kdep2.rem_Kdep_measure_family

/-- **`rem:Kdep-pigeonhole`**: the most populous reduced class `a mod M` gives a set with
`K ≤ (1+ε) φ(M)` and `M` one-cusps, `1/N`-well spaced.  Unconditional (PNT only). -/
alias rem_Kdep_pigeonhole := Kdep2.rem_Kdep_pigeonhole

/-- **`lem:Kdep-gcd`**, congruence part: `p ≡ p₀ mod g`.  Unconditional. -/
alias lem_Kdep_gcd_modEq := Kdep2.gcdDiff_modEq

/-- **`lem:Kdep-gcd`**: `(p₀, g) = 1`.  Unconditional. -/
alias lem_Kdep_gcd_coprime := Kdep2.gcdDiff_coprime

/-- **`lem:Kdep-gcd`**: `g < 2N/|𝒫*|`.  Unconditional. -/
alias lem_Kdep_gcd_lt := Kdep2.gcdDiff_lt

/-- **`lem:Kdep-gcd`**, last sentence: `|𝒫*| ≥ N/(K log N)` implies `g < 2K log N`.
Unconditional. -/
alias lem_Kdep_gcd_lt_K := Kdep2.gcdDiff_lt_K

/-- **Proposition 1.2 (`prop:corrected`)**, explicit part: for `N ≥ 10⁴`, every `δ`-well spaced set
`X` of `A`-cusps satisfies `R ≤ 19 A'² log(2R)` and `R < 30.07 A'² log(38 A'²)`, where
`R = |X|`, `A'² = A²K(1 + (Nδ)⁻¹)`.  Needs `Hyp.RamareThm24Explicit` ([Ra26, Thm 2.4]). -/
theorem prop_corrected (H_Ra24 : Hyp.RamareThm24Explicit) (N : ℕ) (hN : 10 ^ 4 ≤ N)
    (P : Finset ℕ) (hP : Kdep.RamareSetting N P) (δ A : ℝ) (hδ : 0 < δ) (hA : 1 ≤ A)
    (X : Finset ℝ) (hX : WellSpaced δ X) (hc : ∀ x ∈ X, IsCusp P A x) :
    (X.card : ℝ) ≤ 19 * (A ^ 2 * Kdep.Kpar P N * (1 + 1 / (N * δ))) * Real.log (2 * X.card) ∧
      (X.card : ℝ) < 30.07 * (A ^ 2 * Kdep.Kpar P N * (1 + 1 / (N * δ))) *
        Real.log (38 * (A ^ 2 * Kdep.Kpar P N * (1 + 1 / (N * δ)))) :=
  Kdep2.prop_corrected H_Ra24 N hN P hP δ A hδ hA X hX hc

/-- **Proposition 1.2**, asymptotic part: `R ≤ (4e^γ + o(1)) A'² log(A'²)` as `N → ∞` and
`A' → ∞`, uniformly in `𝒫*`, `δ`, `A`.  Needs [Ra26, Thm 2.4] (both parts). -/
theorem prop_corrected_asymp (H_Ra24 : Hyp.RamareThm24Explicit)
    (H_Ra24' : Hyp.RamareThm24Asymptotic) :
    ∀ ε : ℝ, 0 < ε → ∃ (N₁ : ℕ) (T : ℝ), ∀ N : ℕ, N₁ ≤ N → ∀ P : Finset ℕ,
      Kdep.RamareSetting N P → ∀ δ A : ℝ, 0 < δ → 1 ≤ A →
      T ≤ A ^ 2 * Kdep.Kpar P N * (1 + 1 / (N * δ)) →
      ∀ X : Finset ℝ, WellSpaced δ X → (∀ x ∈ X, IsCusp P A x) →
        (X.card : ℝ) ≤ (4 * eγ + ε) * (A ^ 2 * Kdep.Kpar P N * (1 + 1 / (N * δ))) *
          Real.log (A ^ 2 * Kdep.Kpar P N * (1 + 1 / (N * δ))) :=
  Kdep2.prop_corrected_asymp H_Ra24 H_Ra24'

/-- **`rem:Kdep-lemma81`**, final display: for `δ = 1/N`, `ℛ(𝒫*, A) < 60.14 A²K log(76 A²K)`.
Needs `Hyp.RamareThm24Explicit`. -/
alias rem_Kdep_lemma81 := Kdep2.prop_corrected_one_over_N

/-- **Proposition 1.5(i) (`prop:Aone`(i))**: with `g = gcd(𝒫* − 𝒫*)` (`gcdDiff P p₀`),
`𝒞(𝒫*, 1) = (1/g)ℤ/ℤ` and `ℛ(𝒫*, 1) = g`.  **Unconditional** (and valid for any finite
`P ⊂ [0, N]` with `|P| ≥ 2`; primality is not used). -/
theorem prop_Aone_i (N : ℕ) (P : Finset ℕ) (hPN : ∀ p ∈ P, p ≤ N) (hcard : 2 ≤ P.card)
    {p0 : ℕ} (hp0 : p0 ∈ P) :
    (∀ α : ℝ, IsCusp P 1 α ↔ ∃ k : ℤ, α * (gcdDiff P p0 : ℝ) = k) ∧
      (∀ X : Finset ℝ, (∀ x ∈ X, IsCusp P 1 x) → WellSpaced (1 / (N : ℝ)) X →
        X.card ≤ gcdDiff P p0) ∧
      ∃ X : Finset ℝ, (∀ x ∈ X, IsCusp P 1 x) ∧ WellSpaced (1 / (N : ℝ)) X ∧
        X.card = gcdDiff P p0 :=
  ⟨isCusp_one_iff P hp0, rsp_one_eq_gcdDiff N P hPN hcard hp0⟩

/-- **Proposition 1.5(ii)**, conditional form (`Hyp.SiegelWalfisz`, `Hyp.MertensThird`). -/
theorem prop_Aone_ii_of_hyp (H_SW : Hyp.SiegelWalfisz) (H_Mertens : Hyp.MertensThird) (C : ℝ)
    (hC : 0 < C) :
    (∀ ε : ℝ, 0 < ε → ∃ K₀ : ℝ, ∀ (N : ℕ) (K : ℝ), K₀ ≤ K → K ≤ Real.log N ^ C →
      ∀ P : Finset ℕ, Kdep.RamareSetting N P → (N : ℝ) / (K * Real.log N) ≤ P.card →
      ∀ X : Finset ℝ, WellSpaced (1 / (N : ℝ)) X → (∀ x ∈ X, IsCusp P 1 x) →
        (X.card : ℝ) ≤ (eγ + ε) * K * Real.log (Real.log K)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ K₀ : ℝ, ∀ (N : ℕ) (K : ℝ), K₀ ≤ K → K ≤ Real.log N ^ C →
      ∃ P : Finset ℕ, Kdep.RamareSetting N P ∧ (N : ℝ) / (K * Real.log N) ≤ P.card ∧
      ∃ X : Finset ℝ, WellSpaced (1 / (N : ℝ)) X ∧ (∀ x ∈ X, IsCusp P 1 x) ∧
        (eγ - ε) * K * Real.log (Real.log K) ≤ X.card) :=
  ⟨Kdep2.prop_Aone_ii_upper H_SW H_Mertens (PaperA.Classical.landau_bound H_Mertens) C hC,
    Kdep2.prop_Aone_ii_lower H_SW H_Mertens C hC⟩

/-- **Proposition 1.5(ii) (`prop:Aone`(ii))**: for fixed `C > 0`, uniformly for
`K ≤ (log N)^C`, `K → ∞`: every `𝒫*` with `|𝒫*| ≥ max(2, N/(K log N))` has
`ℛ(𝒫*, 1) ≤ (e^γ + o(1)) K log log K`, and some such `𝒫*` has
`ℛ(𝒫*, 1) ≥ (e^γ − o(1)) K log log K`.  Needs `Hyp.SiegelWalfisz` only (Mertens' third
theorem and the Landau bound are proved). -/
theorem prop_Aone_ii (H_SW : Hyp.SiegelWalfisz) (C : ℝ) (hC : 0 < C) :
    (∀ ε : ℝ, 0 < ε → ∃ K₀ : ℝ, ∀ (N : ℕ) (K : ℝ), K₀ ≤ K → K ≤ Real.log N ^ C →
      ∀ P : Finset ℕ, Kdep.RamareSetting N P → (N : ℝ) / (K * Real.log N) ≤ P.card →
      ∀ X : Finset ℝ, WellSpaced (1 / (N : ℝ)) X → (∀ x ∈ X, IsCusp P 1 x) →
        (X.card : ℝ) ≤ (eγ + ε) * K * Real.log (Real.log K)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ K₀ : ℝ, ∀ (N : ℕ) (K : ℝ), K₀ ≤ K → K ≤ Real.log N ^ C →
      ∃ P : Finset ℕ, Kdep.RamareSetting N P ∧ (N : ℝ) / (K * Real.log N) ≤ P.card ∧
      ∃ X : Finset ℝ, WellSpaced (1 / (N : ℝ)) X ∧ (∀ x ∈ X, IsCusp P 1 x) ∧
        (eγ - ε) * K * Real.log (Real.log K) ≤ X.card) :=
  prop_Aone_ii_of_hyp H_SW mertens_third C hC

/-- **`rem:Kdep-BT`**, conditional form (`Hyp.BrunTitchmarshMV`, `Hyp.MertensThird`). -/
theorem rem_Kdep_BT_of_hyp (H_BT : Hyp.BrunTitchmarshMV) (H_Mertens : Hyp.MertensThird)
    (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) :
    ∀ ε : ℝ, 0 < ε → ∃ K₀ : ℝ, ∀ (N : ℕ) (K : ℝ), K₀ ≤ K → K ≤ (N : ℝ) ^ (1 - η) →
      ∀ P : Finset ℕ, Kdep.RamareSetting N P → (N : ℝ) / (K * Real.log N) ≤ P.card →
      ∀ X : Finset ℝ, WellSpaced (1 / (N : ℝ)) X → (∀ x ∈ X, IsCusp P 1 x) →
        (X.card : ℝ) ≤ (2 / η + ε) * eγ * K * Real.log (Real.log K) :=
  Kdep2.rem_Kdep_BT H_BT (PaperA.Classical.landau_bound H_Mertens) η hη0 hη1

/-- **`rem:Kdep-BT`**: for fixed `η ∈ (0,1)` and `K ≤ N^{1−η}`, every `𝒫*` with
`|𝒫*| ≥ max(2, N/(K log N))` has `ℛ(𝒫*, 1) ≤ (2/η + o(1)) e^γ K log log K`.
Needs `Hyp.BrunTitchmarshMV` only. -/
theorem rem_Kdep_BT (H_BT : Hyp.BrunTitchmarshMV) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) :
    ∀ ε : ℝ, 0 < ε → ∃ K₀ : ℝ, ∀ (N : ℕ) (K : ℝ), K₀ ≤ K → K ≤ (N : ℝ) ^ (1 - η) →
      ∀ P : Finset ℕ, Kdep.RamareSetting N P → (N : ℝ) / (K * Real.log N) ≤ P.card →
      ∀ X : Finset ℝ, WellSpaced (1 / (N : ℝ)) X → (∀ x ∈ X, IsCusp P 1 x) →
        (X.card : ℝ) ≤ (2 / η + ε) * eγ * K * Real.log (Real.log K) :=
  rem_Kdep_BT_of_hyp H_BT mertens_third η hη0 hη1

/-! ## §4: Theorem 1.3 (`thm:constant`), Corollary 1.4 (`cor:cuspconst`) -/

/-- **`eq:const-beta`** (Ramaré's Lemma 3.1, expansion): `β(n) = ∑_{q∈𝒬} w_q c_q(n)`.
Unconditional. -/
alias eq_const_beta := ConstantSieve.beta_expansion

/-- **`lem:const-Ra31`**: `w_q = μ(q)/(φ(q) G) · G_[q]/G` for `q ∈ 𝒬` (`1 ≤ z`).
Unconditional. -/
alias lem_const_Ra31 := ConstantSieve.w_closed_form

/-- **`eq:prelim-xi`** ([Ra26, (3.6)]), first part: `ξ_q(y) = q/φ(q)` for `y ≥ q`.
Unconditional. -/
alias eq_prelim_xi_eq := ConstantSieve.xi_eq_of_le

/-- **`eq:prelim-xi`**, second part: `|ξ_q(y)| ≤ ∏_{p∣q} (3p−4)/(p−1)`.  Unconditional. -/
alias eq_prelim_xi_le := ConstantSieve.abs_xi_le

/-- **`lem:const-eta`(a)**: `F > 0` and `F` is non-increasing on `(2, ∞)` (the paper says
strictly decreasing; only the non-strict form is formalized, and it is all that is used);
`η(z₀) = F(p*)` with `p*` the least prime `≥ z₀` (`z₀ ≥ 3`); `η` is non-increasing.
Unconditional. -/
theorem lem_const_eta_a :
    (∀ x : ℝ, 2 < x → 0 < ConstantSieve.etaF x) ∧ AntitoneOn ConstantSieve.etaF (Set.Ioi 2) ∧
      (∀ z0 : ℝ, 3 ≤ z0 →
        ConstantSieve.eta z0 = ConstantSieve.etaF (ConstantSieve.leastPrimeGe z0)) ∧
      Antitone ConstantSieve.eta :=
  ⟨fun _ hx => ConstantSieve.etaF_pos hx, ConstantSieve.etaF_antitone,
    fun _ hz0 => ConstantSieve.eta_eq_etaF_least_prime hz0, ConstantSieve.eta_antitone⟩

/-- `log 3.19 < 1.161` (used for the strict inequality of `lem:const-eta`(b)). -/
lemma log_three_nineteen_lt : Real.log 3.19 < 1.161 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.161 by norm_num)
  have h3 : Real.exp 1.161 = Real.exp 1 * Real.exp 0.161 := by
    rw [← Real.exp_add]; norm_num
  rw [h3]
  have h4 : (0 : ℝ) < Real.exp 0.161 := Real.exp_pos _
  nlinarith

/-- **`lem:const-eta`(b)**: for `z₀ ≥ 8`, `η(z₀) ≤ log(3.19)/log z₀ < 1.161/log z₀`,
`η(z₀) ≤ 0.4838`, and `η(z₀) → 0`.  Unconditional (the strict inequality is derived here from
the module's `≤` statement and `log 3.19 < 1.161`). -/
theorem lem_const_eta_b :
    (∀ z0 : ℝ, 8 ≤ z0 → ConstantSieve.eta z0 ≤ Real.log 3.19 / Real.log z0 ∧
      ConstantSieve.eta z0 < 1.161 / Real.log z0 ∧ ConstantSieve.eta z0 ≤ 0.4838) ∧
    Tendsto ConstantSieve.eta atTop (𝓝 0) := by
  refine ⟨fun z0 hz0 => ?_, ConstantSieve.eta_tendsto_zero⟩
  obtain ⟨h1, h2⟩ := ConstantSieve.eta_le hz0
  have hlog : 0 < Real.log z0 := Real.log_pos (by linarith)
  exact ⟨h1, lt_of_le_of_lt h1 ((div_lt_div_iff_of_pos_right hlog).2 log_three_nineteen_lt), h2⟩

/-- **`lem:const-eta`(c)**: `(3p−4)/(p−1)² ≤ p^{−1+η(z₀)}` for primes `p ≥ z₀ ≥ 3`.
Unconditional. -/
alias lem_const_eta_c := ConstantSieve.prime_bound_eta

/-- **`lem:const-weights`(i)**: `w₁ = 1/G`, `β ≥ 0`, `β(p) = 1` for primes `p > z` (`z ≥ 1`).
Unconditional. -/
theorem lem_const_weights_i {z z0 : ℝ} (hz : 1 ≤ z) :
    ConstantSieve.w z z0 1 = 1 / ConstantSieve.G z z0 ∧ (∀ n : ℤ, 0 ≤ ConstantSieve.beta z z0 n) ∧
      ∀ p : ℕ, p.Prime → z < p → ConstantSieve.beta z z0 p = 1 :=
  ⟨ConstantSieve.w_one hz, ConstantSieve.beta_nonneg, fun p hp hpz => ConstantSieve.beta_prime hz p hp hpz⟩

/-- **`lem:const-weights`(ii)** ([Ra26, Lemma 5.1]): `−1/(p−1) ≤ G w_p ≤ 0` for primes `p ∈ 𝒬`.
Unconditional. -/
alias lem_const_weights_ii := ConstantSieve.w_prime_bounds

/-- **`lem:const-weights`(iii)**: `|G w_q| ≤ ∏_{p∣q} (3p−4)/(p−1)²`, and `|G w_q| ≤ q^{−1+η(z₀)}`
if `z₀ ≥ 3`.  Unconditional. -/
theorem lem_const_weights_iii {z z0 : ℝ} (hz : 1 ≤ z) (q : ℕ) (hq : q ∈ ConstantSieve.Qset z z0) :
    |ConstantSieve.G z z0 * ConstantSieve.w z z0 q| ≤
        ∏ p ∈ q.primeFactors, (3 * (p : ℝ) - 4) / ((p : ℝ) - 1) ^ 2 ∧
      (3 ≤ z0 → |ConstantSieve.G z z0 * ConstantSieve.w z z0 q| ≤
        (q : ℝ) ^ (-1 + ConstantSieve.eta z0)) :=
  ⟨ConstantSieve.abs_Gw_le_prod hz q hq, fun hz0 => ConstantSieve.abs_Gw_le_rpow hz hz0 q hq⟩

/-- **`lem:const-weights`(iv)**: `|G w_q| ≤ 1/(z₀−1)` for `q ∈ 𝒬`, `q > 1`, `z₀ ≥ 8`.
Unconditional. -/
alias lem_const_weights_iv := ConstantSieve.abs_Gw_le_inv

/-- **`lem:const-weights`(v)** (van Lint–Richert): `G(z; z₀) ≥ V(z₀) H(z) ≥ V(z₀) log z` for
`z₀ ≥ 2`, `z ≥ 1`.  Unconditional. -/
theorem lem_const_weights_v {z z0 : ℝ} (hz0 : 2 ≤ z0) (hz : 1 ≤ z) :
    Shared.Vmert z0 * Shared.Hharm z ≤ ConstantSieve.G z z0 ∧
      Shared.Vmert z0 * Real.log z ≤ Shared.Vmert z0 * Shared.Hharm z :=
  ConstantSieve.G_ge_log hz0 hz

/-- **`rem:const-Ramare-lemmas`**, [Ra26, Lemma 4.1] with `τ = 1`:
`G(z/q) ≤ (q/φ(q)) G_q(z/q) ≤ G(z)`.  Unconditional. -/
alias rem_const_Ramare_lemma41 := ConstantSieve.ramare_lemma41

/-- **`lem:const-kernel`**: for `ψ` with the properties of Selberg's majorant and
`0 < δ₁ ≤ 1/2`: `∑_n ψ(n)` converges, equals `N + δ₁⁻¹`, `Ψ(γ) = 0` for `‖γ‖ ≥ δ₁`, and
`|Ψ(γ)| ≤ N + δ₁⁻¹`.  Unconditional (the properties of `ψ` are the lemma's own hypotheses). -/
alias lem_const_kernel := ConstantMain.kernel

/-- §4.4, fact (F): distinct reduced fractions `a/D ≠ a'/D'` satisfy
`‖a/D − a'/D'‖ ≥ 1/(DD')`.  Unconditional. -/
alias const_fact_F := ConstantSieve.farey_spacing

/-- §4.4, fact (C): a `σ`-spaced set inside an arc of length `ℓ` has fewer than `1 + ℓ/σ`
points.  Unconditional. -/
alias const_fact_C := ConstantSieve.card_in_arc

/-- **`lem:const-dyadic`** (every `M ∣ P(z₀)`).  Unconditional. -/
alias lem_const_dyadic := ConstantSieve.dyadic

/-- The large sieve inequality with constant `N + δ⁻¹` (dual form), conditional form. -/
alias large_sieve_dual_of_hyp := ConstantMain.dual_large_sieve

/-- The large sieve inequality with constant `N + δ⁻¹`, conditional form. -/
alias large_sieve_of_hyp := ConstantMain.large_sieve

/-- The large sieve inequality with constant `N + δ⁻¹` (dual form), used in §4.7:
`∑_{1≤n≤N} |∑_{x∈X} c_x e(xn)|² ≤ (N + δ⁻¹) ∑_x |c_x|²`.  **Unconditional.** -/
theorem large_sieve_dual (N δ : ℝ) (hN : 0 < N) (hδ : 0 < δ) (X : Finset ℝ)
    (hX : WellSpaced δ X) (c : ℝ → ℂ) :
    ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, ‖∑ x ∈ X, c x * eC (x * n)‖ ^ 2 ≤ (N + δ⁻¹) * ∑ x ∈ X, ‖c x‖ ^ 2 :=
  ConstantMain.dual_large_sieve lem_const_majorant N δ hN hδ X hX c

/-- The large sieve inequality with constant `N + δ⁻¹` ([MV73, Thm 1]; used for the a priori
bound in `cor:cuspconst`): `∑_{x∈X} |∑_{1≤n≤N} u_n e(xn)|² ≤ (N + δ⁻¹) ∑_n |u_n|²`.
**Unconditional.** -/
theorem large_sieve (N δ : ℝ) (hN : 0 < N) (hδ : 0 < δ) (X : Finset ℝ) (hX : WellSpaced δ X)
    (u : ℕ → ℂ) :
    ∑ x ∈ X, ‖∑ n ∈ Finset.Icc 1 ⌊N⌋₊, u n * eC (x * n)‖ ^ 2 ≤
      (N + δ⁻¹) * ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, ‖u n‖ ^ 2 :=
  ConstantMain.large_sieve lem_const_majorant N δ hN hδ X hX u

/-- **Proposition `prop:const-explicit`**, conditional and weaker form (kept for reference): the
exponent `η` in `E₀` is *some* `η` with `0 ≤ η ≤ 0.4838` and `η log z₀ ≤ 1.161`.  The paper's
form, with `η = η(z₀)`, is `prop_const_explicit`. -/
theorem prop_const_explicit_of_hyp (H_Selberg : Hyp.SelbergMajorant) (N z0 z δ δ₁ : ℝ) (hN : 2 ≤ N)
    (hz0 : 8 ≤ z0) (hz : 1 ≤ z) (hδ : 0 < δ) (B : Finset ℝ) (hB : WellSpaced δ B) (f : ℝ → ℂ)
    (hf : ∃ b ∈ B, f b ≠ 0) (hδ₁ : 0 < δ₁) (hδ₁δ : δ₁ ≤ δ) (hδ₁2 : δ₁ < 1 / 2) :
    ∃ η : ℝ, 0 ≤ η ∧ η ≤ 0.4838 ∧ η * Real.log z0 ≤ 1.161 ∧
      ∑ p ∈ Nat.primesLE ⌊N⌋₊, ‖∑ b ∈ B, f b * eC (b * p)‖ ^ 2 ≤
        (Nat.primeCounting ⌊z⌋₊ : ℝ) * ConstantMain.sF B f * (∑ b ∈ B, ‖f b‖ ^ 2) +
          (N + δ₁⁻¹) / (Shared.Vmert z0 * Shared.Hharm z) * (∑ b ∈ B, ‖f b‖ ^ 2) *
            (1 + ConstantMain.sF B f * (1 / (z0 - 1) +
              ((2 * δ₁) ^ ((1 - η) / 2) / (1 - (2 : ℝ) ^ (-(1 - η))) +
                16 * δ₁ * z ^ (2 + 2 * η)))) :=
  ConstantMain.prop_const_explicit H_Selberg ConstantSieve.sieveMajorantPackage N z0 z δ δ₁ hN
    hz0 hz hδ B hB f hf hδ₁ hδ₁δ hδ₁2

/-- **Proposition `prop:const-explicit`** (the paper's statement, with `η = η(z₀)`): for `N ≥ 2`,
`z₀ ≥ 8`, `z ≥ 1`, a `δ`-well spaced `B`, `f ≢ 0` and `0 < δ₁ ≤ δ`, `δ₁ < 1/2`,
`∑_{p≤N} |S_f(p)|² ≤ π(z) s(f) ‖f‖₂² + (N + δ₁⁻¹)/(V(z₀) H(z)) ‖f‖₂² (1 + s(f)(1/(z₀−1) + E₀))`,
`E₀ = (2δ₁)^{(1−η(z₀))/2}/(1 − 2^{−(1−η(z₀))}) + 16 δ₁ z^{2+2η(z₀)}`.  **Unconditional.** -/
theorem prop_const_explicit (N z0 z δ δ₁ : ℝ) (hN : 2 ≤ N) (hz0 : 8 ≤ z0) (hz : 1 ≤ z)
    (hδ : 0 < δ) (B : Finset ℝ) (hB : WellSpaced δ B) (f : ℝ → ℂ) (hf : ∃ b ∈ B, f b ≠ 0)
    (hδ₁ : 0 < δ₁) (hδ₁δ : δ₁ ≤ δ) (hδ₁2 : δ₁ < 1 / 2) :
    ∑ p ∈ Nat.primesLE ⌊N⌋₊, ‖∑ b ∈ B, f b * eC (b * p)‖ ^ 2 ≤
      (Nat.primeCounting ⌊z⌋₊ : ℝ) * ConstantMain.sF B f * (∑ b ∈ B, ‖f b‖ ^ 2) +
        (N + δ₁⁻¹) / (Shared.Vmert z0 * Shared.Hharm z) * (∑ b ∈ B, ‖f b‖ ^ 2) *
          (1 + ConstantMain.sF B f * (1 / (z0 - 1) +
            ((2 * δ₁) ^ ((1 - ConstantSieve.eta z0) / 2) /
                (1 - (2 : ℝ) ^ (-(1 - ConstantSieve.eta z0))) +
              16 * δ₁ * z ^ (2 + 2 * ConstantSieve.eta z0)))) :=
  ConstantMain.prop_const_explicit_of_data lem_const_majorant z0 z (ConstantSieve.Qset z z0)
    (ConstantSieve.w z z0) (ConstantSieve.G z z0) (ConstantSieve.eta z0) (ConstantSieve.beta z z0)
    ⟨ConstantSieve.one_mem_Qset hz, fun q hq => (ConstantSieve.mem_Qset.1 hq).1.1,
      ConstantSieve.G_pos hz, ConstantSieve.w_one hz, ConstantSieve.beta_nonneg,
      fun p hp hpz => ConstantSieve.beta_prime hz p hp hpz,
      fun n => ConstantSieve.beta_expansion n,
      ConstantSieve.vanLint_richert z z0 (by linarith) hz, ConstantSieve.eta_nonneg z0 (by linarith),
      (ConstantSieve.eta_le hz0).2, ConstantSieve.eta_mul_log_le hz0,
      fun γ δ' Q₁ hδ' hδ'2 hQ₁ h2 => ConstantSieve.dyadic_one hz0 hz γ δ' Q₁ hδ' hδ'2 hQ₁ h2⟩
    N δ δ₁ hN hz0 hz hδ B hB f hf hδ₁ hδ₁δ hδ₁2

/-- Conditional form of `prop_const_asymp` (the classical hypotheses as arguments). -/
theorem prop_const_asymp_of_hyp (H_Selberg : Hyp.SelbergMajorant) (H_Mertens : Hyp.MertensThird) :
    ∀ ε : ℝ, 0 < ε → ∃ t₀ N₀ κ : ℝ, 5 ≤ t₀ ∧ 3 ≤ N₀ ∧ 0 < κ ∧ κ ≤ 1 / 20 ∧
      ∀ N : ℝ, N₀ ≤ N → ∀ t : ℝ, t₀ ≤ t → t ≤ N ^ κ → ∀ δ : ℝ, 0 < δ → ∀ B : Finset ℝ,
      WellSpaced δ B → ∀ f : ℝ → ℂ, (∃ b ∈ B, f b ≠ 0) → ConstantMain.sF B f ≤ t →
        ∑ p ∈ Nat.primesLE ⌊N⌋₊, ‖∑ b ∈ B, f b * eC (b * p)‖ ^ 2 ≤
          (2 * eγ + ε) * (N + δ⁻¹) * (∑ b ∈ B, ‖f b‖ ^ 2) * (Real.log t / Real.log N) :=
  ConstantMain.prop_const_asymp H_Selberg H_Mertens ConstantSieve.sieveMajorantPackage

/-- **Proposition `prop:const-asymp`**: for every `ε > 0` there are `t₀ ≥ 5`, `N₀ ≥ 3`,
`κ ∈ (0, 1/20]` such that for `N ≥ N₀`, `t₀ ≤ t ≤ N^κ`, every `δ`-well spaced `B` and `f ≢ 0` with
`s(f) ≤ t`: `∑_{p≤N} |S_f(p)|² ≤ (2e^γ + ε)(N + δ⁻¹)‖f‖₂² log t/log N`.
**Unconditional.** -/
theorem prop_const_asymp :
    ∀ ε : ℝ, 0 < ε → ∃ t₀ N₀ κ : ℝ, 5 ≤ t₀ ∧ 3 ≤ N₀ ∧ 0 < κ ∧ κ ≤ 1 / 20 ∧
      ∀ N : ℝ, N₀ ≤ N → ∀ t : ℝ, t₀ ≤ t → t ≤ N ^ κ → ∀ δ : ℝ, 0 < δ → ∀ B : Finset ℝ,
      WellSpaced δ B → ∀ f : ℝ → ℂ, (∃ b ∈ B, f b ≠ 0) → ConstantMain.sF B f ≤ t →
        ∑ p ∈ Nat.primesLE ⌊N⌋₊, ‖∑ b ∈ B, f b * eC (b * p)‖ ^ 2 ≤
          (2 * eγ + ε) * (N + δ⁻¹) * (∑ b ∈ B, ‖f b‖ ^ 2) * (Real.log t / Real.log N) :=
  prop_const_asymp_of_hyp lem_const_majorant mertens_third

/-- Conditional form of `thm_constant_R` (the classical hypotheses as arguments). -/
theorem thm_constant_R_of_hyp (H_Selberg : Hyp.SelbergMajorant) (H_Mertens : Hyp.MertensThird) :
    ∀ ε : ℝ, 0 < ε → ∃ t₀ N₀ κ : ℝ, 0 < κ ∧ ∀ N : ℝ, N₀ ≤ N → ∀ δ : ℝ, 0 < δ →
      ∀ B : Finset ℝ, WellSpaced δ B → t₀ ≤ B.card → (B.card : ℝ) ≤ N ^ κ → ∀ f : ℝ → ℂ,
        ∑ p ∈ Nat.primesLE ⌊N⌋₊, ‖∑ b ∈ B, f b * eC (b * p)‖ ^ 2 ≤
          (2 * eγ + ε) * (N + δ⁻¹) * (∑ b ∈ B, ‖f b‖ ^ 2) * (Real.log B.card / Real.log N) :=
  ConstantMain.thm_constant_R H_Selberg H_Mertens ConstantSieve.sieveMajorantPackage

/-- **Theorem 1.3 (`thm:constant`), form with `R = |B|`**: for every `ε > 0` there are `t₀`,
`N₀`, `κ > 0` such that for `N ≥ N₀`, all `δ > 0`, every `δ`-well spaced `B` with
`t₀ ≤ |B| ≤ N^κ` and every `f`:
`∑_{p≤N} |∑_b f(b) e(bp)|² ≤ (2e^γ + ε)(N + δ⁻¹)‖f‖₂² log|B|/log N`.
**Unconditional.** -/
theorem thm_constant_R :
    ∀ ε : ℝ, 0 < ε → ∃ t₀ N₀ κ : ℝ, 0 < κ ∧ ∀ N : ℝ, N₀ ≤ N → ∀ δ : ℝ, 0 < δ →
      ∀ B : Finset ℝ, WellSpaced δ B → t₀ ≤ B.card → (B.card : ℝ) ≤ N ^ κ → ∀ f : ℝ → ℂ,
        ∑ p ∈ Nat.primesLE ⌊N⌋₊, ‖∑ b ∈ B, f b * eC (b * p)‖ ^ 2 ≤
          (2 * eγ + ε) * (N + δ⁻¹) * (∑ b ∈ B, ‖f b‖ ^ 2) * (Real.log B.card / Real.log N) :=
  thm_constant_R_of_hyp lem_const_majorant mertens_third

/-- Conditional form of `thm_constant_s` (the classical hypotheses as arguments). -/
theorem thm_constant_s_of_hyp (H_Selberg : Hyp.SelbergMajorant) (H_Mertens : Hyp.MertensThird) :
    ∀ ε : ℝ, 0 < ε → ∃ t₀ N₀ κ : ℝ, 0 < κ ∧ ∀ N : ℝ, N₀ ≤ N → ∀ δ : ℝ, 0 < δ →
      ∀ B : Finset ℝ, WellSpaced δ B → ∀ f : ℝ → ℂ, t₀ ≤ ConstantMain.sF B f →
        ConstantMain.sF B f ≤ N ^ κ →
        ∑ p ∈ Nat.primesLE ⌊N⌋₊, ‖∑ b ∈ B, f b * eC (b * p)‖ ^ 2 ≤
          (2 * eγ + ε) * (N + δ⁻¹) * (∑ b ∈ B, ‖f b‖ ^ 2) *
            (Real.log (ConstantMain.sF B f) / Real.log N) :=
  ConstantMain.thm_constant_s H_Selberg H_Mertens ConstantSieve.sieveMajorantPackage

/-- **Theorem 1.3, form with `s = ‖f‖₁²/‖f‖₂²`** (`t₀ ≤ s(f) ≤ N^κ`, no condition on `|B|`).
**Unconditional.** -/
theorem thm_constant_s :
    ∀ ε : ℝ, 0 < ε → ∃ t₀ N₀ κ : ℝ, 0 < κ ∧ ∀ N : ℝ, N₀ ≤ N → ∀ δ : ℝ, 0 < δ →
      ∀ B : Finset ℝ, WellSpaced δ B → ∀ f : ℝ → ℂ, t₀ ≤ ConstantMain.sF B f →
        ConstantMain.sF B f ≤ N ^ κ →
        ∑ p ∈ Nat.primesLE ⌊N⌋₊, ‖∑ b ∈ B, f b * eC (b * p)‖ ^ 2 ≤
          (2 * eγ + ε) * (N + δ⁻¹) * (∑ b ∈ B, ‖f b‖ ^ 2) *
            (Real.log (ConstantMain.sF B f) / Real.log N) :=
  thm_constant_s_of_hyp lem_const_majorant mertens_third

/-- Conditional form of `thm_constant_dual` (the classical hypotheses as arguments). -/
theorem thm_constant_dual_of_hyp (H_Selberg : Hyp.SelbergMajorant) (H_Mertens : Hyp.MertensThird) :
    ∀ ε : ℝ, 0 < ε → ∃ t₀ N₀ κ : ℝ, 0 < κ ∧ ∀ N : ℝ, N₀ ≤ N → ∀ δ : ℝ, 0 < δ →
      ∀ X : Finset ℝ, WellSpaced δ X → t₀ ≤ X.card → (X.card : ℝ) ≤ N ^ κ → ∀ u : ℕ → ℂ,
        ∑ x ∈ X, ‖∑ p ∈ Nat.primesLE ⌊N⌋₊, u p * eC (x * p)‖ ^ 2 ≤
          (2 * eγ + ε) * (N + δ⁻¹) * (Real.log X.card / Real.log N) *
            ∑ p ∈ Nat.primesLE ⌊N⌋₊, ‖u p‖ ^ 2 :=
  ConstantMain.thm_constant_dual H_Selberg H_Mertens ConstantSieve.sieveMajorantPackage

/-- **Theorem 1.3, dual form (`eq:intro-dual`)**: for `t₀ ≤ |X| ≤ N^κ`,
`∑_{x∈X} |∑_{p≤N} u_p e(xp)|² ≤ (2e^γ + ε)(N + δ⁻¹)(log|X|/log N) ∑_p |u_p|²`.
**Unconditional.** -/
theorem thm_constant_dual :
    ∀ ε : ℝ, 0 < ε → ∃ t₀ N₀ κ : ℝ, 0 < κ ∧ ∀ N : ℝ, N₀ ≤ N → ∀ δ : ℝ, 0 < δ →
      ∀ X : Finset ℝ, WellSpaced δ X → t₀ ≤ X.card → (X.card : ℝ) ≤ N ^ κ → ∀ u : ℕ → ℂ,
        ∑ x ∈ X, ‖∑ p ∈ Nat.primesLE ⌊N⌋₊, u p * eC (x * p)‖ ^ 2 ≤
          (2 * eγ + ε) * (N + δ⁻¹) * (Real.log X.card / Real.log N) *
            ∑ p ∈ Nat.primesLE ⌊N⌋₊, ‖u p‖ ^ 2 :=
  thm_constant_dual_of_hyp lem_const_majorant mertens_third

/-- Conditional form of `cor_cuspconst` (the classical hypotheses as arguments). -/
theorem cor_cuspconst_of_hyp (H_Selberg : Hyp.SelbergMajorant) (H_Mertens : Hyp.MertensThird) :
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ A₀ N₁ κ' : ℝ, 0 < κ' ∧ ∀ N : ℕ, N₁ ≤ N →
      ∀ P : Finset ℕ, Kdep.RamareSetting N P → ∀ A δ : ℝ, 1 ≤ A → 0 < δ →
      A₀ ^ 2 ≤ A ^ 2 * Kdep.Kpar P N * (1 + 1 / (N * δ)) →
      A ^ 2 * Kdep.Kpar P N * (1 + 1 / (N * δ)) ≤ (N : ℝ) ^ (2 * κ') →
      ∀ X : Finset ℝ, WellSpaced δ X → (∀ x ∈ X, IsCusp P A x) →
        (X.card : ℝ) ≤ (2 * eγ + ε) * (A ^ 2 * Kdep.Kpar P N * (1 + 1 / (N * δ))) *
          Real.log (A ^ 2 * Kdep.Kpar P N * (1 + 1 / (N * δ))) :=
  ConstantMain.cor_cuspconst H_Selberg H_Mertens ConstantSieve.sieveMajorantPackage

/-- **Corollary 1.4 (`cor:cuspconst`)**: for `ε ∈ (0, 1]` there are `A₀`, `N₁`, `κ' > 0` such
that for `N ≥ N₁`, every `𝒫*` in Ramaré's setting, `A ≥ 1`, `δ > 0` with
`A₀² ≤ A'² ≤ N^{2κ'}` (`A'² = A²K(1 + (Nδ)⁻¹)`), every `δ`-well spaced set of `A`-cusps has
`|X| ≤ (2e^γ + ε) A'² log(A'²)`.  **Unconditional.** -/
theorem cor_cuspconst :
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ A₀ N₁ κ' : ℝ, 0 < κ' ∧ ∀ N : ℕ, N₁ ≤ N →
      ∀ P : Finset ℕ, Kdep.RamareSetting N P → ∀ A δ : ℝ, 1 ≤ A → 0 < δ →
      A₀ ^ 2 ≤ A ^ 2 * Kdep.Kpar P N * (1 + 1 / (N * δ)) →
      A ^ 2 * Kdep.Kpar P N * (1 + 1 / (N * δ)) ≤ (N : ℝ) ^ (2 * κ') →
      ∀ X : Finset ℝ, WellSpaced δ X → (∀ x ∈ X, IsCusp P A x) →
        (X.card : ℝ) ≤ (2 * eγ + ε) * (A ^ 2 * Kdep.Kpar P N * (1 + 1 / (N * δ))) *
          Real.log (A ^ 2 * Kdep.Kpar P N * (1 + 1 / (N * δ))) :=
  cor_cuspconst_of_hyp lem_const_majorant mertens_third

/-- Conditional form of `cor_cuspconst_one_over_N` (the classical hypotheses as arguments). -/
theorem cor_cuspconst_one_over_N_of_hyp (H_Selberg : Hyp.SelbergMajorant)
    (H_Mertens : Hyp.MertensThird) :
    ∀ ε : ℝ, 0 < ε → ∃ A₀ N₁ κ' : ℝ, 0 < κ' ∧ ∀ N : ℕ, N₁ ≤ N →
      ∀ P : Finset ℕ, Kdep.RamareSetting N P → ∀ A : ℝ, 1 ≤ A →
      A₀ ^ 2 ≤ 2 * A ^ 2 * Kdep.Kpar P N → 2 * A ^ 2 * Kdep.Kpar P N ≤ (N : ℝ) ^ (2 * κ') →
      ∀ X : Finset ℝ, WellSpaced (1 / (N : ℝ)) X → (∀ x ∈ X, IsCusp P A x) →
        (X.card : ℝ) ≤ (8 * eγ + ε) * A ^ 2 * Kdep.Kpar P N *
          Real.log (A * Real.sqrt (2 * Kdep.Kpar P N)) :=
  ConstantMain.cor_cuspconst_one_over_N H_Selberg H_Mertens ConstantSieve.sieveMajorantPackage

/-- **Corollary 1.4, `δ = 1/N`**: `ℛ(𝒫*, A) ≤ (8e^γ + ε) A²K log(A√(2K))` for
`A₀² ≤ 2A²K ≤ N^{2κ'}`, every `ε > 0`.  **Unconditional.** -/
theorem cor_cuspconst_one_over_N :
    ∀ ε : ℝ, 0 < ε → ∃ A₀ N₁ κ' : ℝ, 0 < κ' ∧ ∀ N : ℕ, N₁ ≤ N →
      ∀ P : Finset ℕ, Kdep.RamareSetting N P → ∀ A : ℝ, 1 ≤ A →
      A₀ ^ 2 ≤ 2 * A ^ 2 * Kdep.Kpar P N → 2 * A ^ 2 * Kdep.Kpar P N ≤ (N : ℝ) ^ (2 * κ') →
      ∀ X : Finset ℝ, WellSpaced (1 / (N : ℝ)) X → (∀ x ∈ X, IsCusp P A x) →
        (X.card : ℝ) ≤ (8 * eγ + ε) * A ^ 2 * Kdep.Kpar P N *
          Real.log (A * Real.sqrt (2 * Kdep.Kpar P N)) :=
  cor_cuspconst_one_over_N_of_hyp lem_const_majorant mertens_third

/-- **`rem:const-range`**, conditional form. -/
alias rem_const_range_of_hyp := ConstantMain.rem_const_range

/-- **`rem:const-range`**, second item: if `log N ≤ 2e^γ log|B|`, the large sieve gives
`∑_p |S_f(p)|² ≤ (N + δ⁻¹)‖f‖₂² ≤ 2e^γ(N + δ⁻¹)‖f‖₂² log|B|/log N`.  **Unconditional.** -/
theorem rem_const_range (N δ : ℝ) (hN : 1 < N) (hδ : 0 < δ) (B : Finset ℝ) (hB : WellSpaced δ B)
    (f : ℝ → ℂ) (hlog : Real.log N ≤ 2 * eγ * Real.log B.card) :
    ∑ p ∈ Nat.primesLE ⌊N⌋₊, ‖∑ b ∈ B, f b * eC (b * p)‖ ^ 2 ≤ (N + δ⁻¹) * ∑ b ∈ B, ‖f b‖ ^ 2 ∧
      (N + δ⁻¹) * ∑ b ∈ B, ‖f b‖ ^ 2 ≤
        (2 * eγ * (N + δ⁻¹) * ∑ b ∈ B, ‖f b‖ ^ 2) * (Real.log B.card / Real.log N) :=
  ConstantMain.rem_const_range lem_const_majorant N δ hN hδ B hB f hlog

/-- **`rem:const-farey`**: the dual form fails with every constant `c < 1/2` (Ramaré's Farey
example).  Needs `Hyp.SiegelWalfisz` (van Lint–Richert discharged by `Classical`). -/
theorem rem_const_farey (H_SW : Hyp.SiegelWalfisz) (c : ℝ) (hc : c < 1 / 2) :
    ¬ ConstantMain.DualFormWith c :=
  ConstantMain.rem_const_farey H_SW PaperA.Classical.vanLint_richert c hc

/-- Conditional form of `rem_const_farey_best_constant` (the classical hypotheses as arguments). -/
theorem rem_const_farey_best_constant_of_hyp (H_SW : Hyp.SiegelWalfisz)
    (H_Selberg : Hyp.SelbergMajorant) (H_Mertens : Hyp.MertensThird) :
    (∀ c : ℝ, (∀ ε : ℝ, 0 < ε → ConstantMain.DualFormWith (c + ε)) → 1 / 2 ≤ c) ∧
      ∀ ε : ℝ, 0 < ε → ConstantMain.DualFormWith (2 * eγ + ε) :=
  ⟨fun c h => ConstantMain.best_constant_ge_half H_SW PaperA.Classical.vanLint_richert c h,
    ConstantMain.best_constant_le H_Selberg H_Mertens ConstantSieve.sieveMajorantPackage⟩

/-- **`rem:const-farey`, the best constant**: `c* ≥ 1/2` (needs `Hyp.SiegelWalfisz`) and
`c* ≤ 2e^γ` (unconditional), where `c*` is the infimum of
the `c` such that `∀ ε > 0, DualFormWith (c + ε)`. -/
theorem rem_const_farey_best_constant (H_SW : Hyp.SiegelWalfisz) :
    (∀ c : ℝ, (∀ ε : ℝ, 0 < ε → ConstantMain.DualFormWith (c + ε)) → 1 / 2 ≤ c) ∧
      ∀ ε : ℝ, 0 < ε → ConstantMain.DualFormWith (2 * eγ + ε) :=
  rem_const_farey_best_constant_of_hyp H_SW lem_const_majorant mertens_third

/-! ## §5: Theorem 1.6 (`thm:construction`) -/

/-- **`lem:s5-crt`(ii)**, two factors: for coprime `m, n`, the transform of
`f(x mod m) g(x mod n)` factors with `u₁ = n⁻¹`, `u₂ = m⁻¹`.  Unconditional. -/
alias lem_s5_crt_two := GaussFlat.sum_crt

/-- **`lem:s5-crt`**, any number of factors (ring-isomorphism form): the coordinate characters
induced by a CRT isomorphism are primitive, and `ĥ_U(b) = ∏_i ĥ_{V_i}(e(b)_i)`.  Unconditional. -/
alias lem_s5_crt_primitive := ProductMoment.crtChar_isPrimitive

/-- **`lem:s5-crt`(ii)**, any number of factors.  Unconditional. -/
alias lem_s5_crt_hhat := ProductMoment.hhatZ_crt

/-- **`lem:s5-padding`(i)**, two factors: `|Spec_{1/A₁}(U₁)| · |Spec_{1/A₂}(U₂)| ≤
|Spec_{1/(A₁A₂)}(U₁ × U₂)|`.  Unconditional. -/
alias lem_s5_padding_i := GaussFlat.card_Spec_crtProd

/-- **`lem:s5-padding`(ii)**, the factor `Z₂ = {0, m₂/2}`: for even `m₂`,
`|Spec_1((ℤ/m₂)ˣ)| ≥ 2`.  Unconditional. -/
alias lem_s5_padding_ii := GaussFlat.two_le_card_Spec_units

/-- **`lem:s5-primitive`**, general product form: a product of non-trivial characters modulo the
primes of a squarefree `f` is primitive modulo `f`.  Unconditional. -/
alias lem_s5_primitive := Construction.isPrimitive_of_squarefree_prod

/-- **`lem:s5-primitive`**, Jacobi symbol: primitive, and `χ(−1) = (−1)^{(m₁−1)/2}`.
Unconditional. -/
theorem lem_s5_primitive_jacobi {m₁ : ℕ} [NeZero m₁] (hsq : Squarefree m₁) (hodd : Odd m₁) :
    (Construction.jacobiChar m₁).IsPrimitive ∧ GaussFlat.jac m₁ (-1) = (-1) ^ ((m₁ - 1) / 2) :=
  ⟨Construction.jacobiChar_isPrimitive hsq hodd, Construction.jac_neg_one hodd⟩

/-- `(ℤ/m₁)ˣ ⊂ Spec_{1/A}(V)` for `A ≥ A₀(m₁)` (last sentence of `prop:s5-finite-model`(i));
adapter from `GaussFlat.norm_hhat_Ujac_ge` and `GaussFlat.card_Ujac`. -/
theorem units_subset_Spec_Ujac {m₁ : ℕ} [NeZero m₁] (hsq : Squarefree m₁) (hodd : Odd m₁)
    (h1 : 1 < m₁) (A : ℝ) (hA : Construction.A0 m₁ ≤ A) :
    Finset.univ.filter IsUnit ⊆ GaussFlat.Spec (GaussFlat.Ujac m₁) A := by
  intro b hb
  have hbu : IsUnit b := (Finset.mem_filter.1 hb).2
  have hA0 : 1 ≤ Construction.A0 m₁ := Construction.one_le_A0 hsq hodd h1
  have hcard := GaussFlat.card_Ujac hsq hodd h1
  have hnorm := GaussFlat.norm_hhat_Ujac_ge hsq hodd b hbu
  have hφ : (0 : ℝ) < Nat.totient m₁ := by exact_mod_cast Nat.totient_pos.2 (by omega)
  have hs : 1 < Real.sqrt m₁ := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast h1)
  have hs' : Real.sqrt m₁ - 1 ≠ 0 := (sub_pos.2 hs).ne'
  have hc : ((GaussFlat.Ujac m₁).card : ℝ) = (Nat.totient m₁ : ℝ) / 2 := by
    have : ((2 * (GaussFlat.Ujac m₁).card : ℕ) : ℝ) = Nat.totient m₁ := by exact_mod_cast hcard
    push_cast at this
    linarith
  simp only [GaussFlat.Spec, Finset.mem_filter, Finset.mem_univ, true_and]
  calc ((GaussFlat.Ujac m₁).card : ℝ) / A ≤ ((GaussFlat.Ujac m₁).card : ℝ) / Construction.A0 m₁ :=
        div_le_div_of_nonneg_left (by positivity) (by linarith) hA
    _ = (Real.sqrt m₁ - 1) / 2 := by
        rw [hc, Construction.A0]
        field_simp
    _ ≤ _ := hnorm

/-- **Proposition `prop:s5-finite-model`(i)**: for odd squarefree `m₁ > 1` and
`V = ker χ ⊂ (ℤ/m₁)ˣ`: `|V| = φ(m₁)/2`; `ĥ_V(b) = (μ(m₁) + χ(b) τ(χ))/2` for units `b`;
`|ĥ_V(b)| ≥ (√m₁ − 1)/2 = |V|/A₀(m₁)`; and `(ℤ/m₁)ˣ ⊂ Spec_{1/A}(V)` for `A ≥ A₀(m₁)`.
Unconditional. -/
theorem prop_s5_finite_model_i {m₁ : ℕ} [NeZero m₁] (hsq : Squarefree m₁) (hodd : Odd m₁)
    (h1 : 1 < m₁) :
    2 * (GaussFlat.Ujac m₁).card = Nat.totient m₁ ∧
      (∀ b : ZMod m₁, IsUnit b → GaussFlat.hhat (GaussFlat.Ujac m₁) b =
        ((ArithmeticFunction.moebius m₁ : ℂ) + (GaussFlat.jac m₁ b : ℂ) * GaussFlat.Gj m₁ 1) / 2) ∧
      (∀ b : ZMod m₁, IsUnit b →
        (Real.sqrt m₁ - 1) / 2 ≤ ‖GaussFlat.hhat (GaussFlat.Ujac m₁) b‖) ∧
      (∀ A : ℝ, Construction.A0 m₁ ≤ A →
        Finset.univ.filter IsUnit ⊆ GaussFlat.Spec (GaussFlat.Ujac m₁) A) :=
  ⟨GaussFlat.card_Ujac hsq hodd h1, fun b hb => Construction.hhat_Ujac_eq hsq hodd b hb,
    fun b hb => GaussFlat.norm_hhat_Ujac_ge hsq hodd b hb,
    fun A hA => units_subset_Spec_Ujac hsq hodd h1 A hA⟩

/-- **Proposition `prop:s5-finite-model`(ii)** (and **Theorem 1.7(c)**, first sentence): for
odd squarefree `m₁ > 1` and even `m₂` coprime to `m₁` (i.e. `m = m₁m₂` any squarefree multiple
of `2m₁`, see `GaussFlat.decomp_of_squarefree`), the lifted kernel `U'` has `K = 2`,
`|Spec_{1/A}(U')| ≥ 2φ(m₁)` for `A ≥ A₀(m₁)`, and
`|Spec_{1/A₀}(U')|/(A₀²K) ≥ (√m₁ − 1)²/φ(m₁)`.  Unconditional. -/
theorem prop_s5_finite_model_ii {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂] (h : Nat.Coprime m₁ m₂)
    (hsq : Squarefree m₁) (hodd : Odd m₁) (h1 : 1 < m₁) (hm₂ : Even m₂) :
    GaussFlat.Kidx (GaussFlat.Ulift m₁ m₂) = 2 ∧
      (∀ A : ℝ, Construction.A0 m₁ ≤ A →
        2 * Nat.totient m₁ ≤ (GaussFlat.Spec (GaussFlat.Ulift m₁ m₂) A).card) ∧
      (Real.sqrt m₁ - 1) ^ 2 / (Nat.totient m₁ : ℝ) ≤
        ((GaussFlat.Spec (GaussFlat.Ulift m₁ m₂) (Construction.A0 m₁)).card : ℝ) /
          (Construction.A0 m₁ ^ 2 * GaussFlat.Kidx (GaussFlat.Ulift m₁ m₂)) :=
  ⟨GaussFlat.Kidx_Ulift h hsq hodd h1,
    fun A hA => GaussFlat.card_Spec_Ulift h hsq hodd h1 hm₂ A hA,
    GaussFlat.ratio_Ulift h hsq hodd h1 hm₂⟩

/-- **Proposition `prop:s5-finite-model`(iii)**: for `m = 2m₁`, every `b mod 2m₁` with
`(b, m₁) = 1` lies in `Spec_{1/A₀(m₁)}(U')`.  Unconditional. -/
alias prop_s5_finite_model_iii := Construction.mem_Spec_Ulift_two

/-- **`rem:s5-exact`**: if `m₁ ≡ 3 mod 4`, `|ĥ_V(b)| = √(m₁+1)/2` for all units `b`, and all
units lie in `Spec_{1/A}` once `A ≥ φ(m₁)/√(m₁+1)`; if `m₁ ≡ 1 mod 4`,
`|ĥ_V(b)| ∈ {(√m₁−1)/2, (√m₁+1)/2}`.  Unconditional (the FFT values `22, 110, 1046, 11846` are
not formalized). -/
theorem rem_s5_exact {m₁ : ℕ} [NeZero m₁] (hsq : Squarefree m₁) (hodd : Odd m₁) (h1 : 1 < m₁) :
    (m₁ % 4 = 3 → (∀ b : ZMod m₁, IsUnit b →
        ‖GaussFlat.hhat (GaussFlat.Ujac m₁) b‖ = Real.sqrt (m₁ + 1) / 2) ∧
      ∀ A : ℝ, (Nat.totient m₁ : ℝ) / Real.sqrt (m₁ + 1) ≤ A →
        Finset.univ.filter IsUnit ⊆ GaussFlat.Spec (GaussFlat.Ujac m₁) A) ∧
    (m₁ % 4 = 1 → ∀ b : ZMod m₁, IsUnit b →
      ‖GaussFlat.hhat (GaussFlat.Ujac m₁) b‖ = (Real.sqrt m₁ - 1) / 2 ∨
        ‖GaussFlat.hhat (GaussFlat.Ujac m₁) b‖ = (Real.sqrt m₁ + 1) / 2) :=
  ⟨fun hm => ⟨fun b hb => Construction.norm_hhat_Ujac_three hsq hodd hm b hb,
      fun A hA => Construction.units_subset_Spec_three hsq hodd h1 hm A hA⟩,
    fun hm b hb => Construction.norm_hhat_Ujac_one hsq hodd h1 hm b hb⟩

/-- **`eq:s5-key`** (proof of `prop:s5-everyA`): for `A ≥ A₀(n)`, the lifted kernel at modulus
`n m₂` has `K = 2` and `|Spec_{1/A}(U')|/(2A²) ≥ φ(n)/A²`.  Unconditional. -/
alias eq_s5_key := Construction.key_ineq

/-- **Proposition `prop:s5-everyA`**, first inequality (finite model, every large `A`):
`|Spec_{1/A}(U)|/(A²K) ≥ (1/81) (Q_y/φ(Q_y)) (1 − Q_y^{−1/2})²` with `K = 2`, where `y` is the
largest prime with `A₀(Q_y) ≤ A`.  Unconditional. -/
alias prop_s5_everyA_ratio := Construction.everyA_ratio

/-- **Proposition `prop:s5-everyA`**, conditional form. -/
alias prop_s5_everyA_of_hyp := Construction.everyA

/-- **Proposition `prop:s5-everyA`**: for every large `A` there is an odd squarefree `n` with
`A₀(n) ≤ A` such that `|Spec_{1/A}(U)|/(A²K) ≥ 0.01 log log A` for the lifted kernel of the
Jacobi symbol mod `n` at every modulus `n m₂` (`m₂` even, coprime to `n`).  **Unconditional.** -/
theorem prop_s5_everyA : ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∃ n : ℕ, 1 < n ∧
    Odd n ∧ Squarefree n ∧ Construction.A0 n ≤ A ∧ ∀ m₂ : ℕ, (h₂ : 0 < m₂) → Even m₂ →
      Nat.Coprime n m₂ →
      ∀ (hn : 0 < n), haveI : NeZero n := ⟨by omega⟩; haveI : NeZero m₂ := ⟨by omega⟩
      0.01 * Real.log (Real.log A) ≤
        ((GaussFlat.Spec (GaussFlat.Ulift n m₂) A).card : ℝ) /
          (A ^ 2 * GaussFlat.Kidx (GaussFlat.Ulift n m₂)) :=
  Construction.everyA mertens_third

/-- **`lem:s5-SW`** in the form used (the `li`-free Siegel–Walfisz bound, with all the primes
`≤ N`); this is `Hyp.SiegelWalfisz` itself. -/
alias lem_s5_SW := Hyp.SiegelWalfisz.uniform_pi

/-- **Theorem 1.6 for a fixed modulus** (unconditional, from Mathlib's PNT in APs): for fixed odd
squarefree `m₁ > 1`, `K → 2`; there is `ε_N → 0` such that eventually `𝒫*` is in Ramaré's
setting and all `2φ(m₁)` cusp points are `A₀(m₁)(1 + ε_N)`-cusps; and for every `ε > 0`,
eventually there are `A` with `|A/A₀ − 1| ≤ ε` and a `1/N`-well spaced set of `A`-cusps with
`|X|/(A²K) ≥ (1 − ε)(√m₁ − 1)²/φ(m₁)`.  **Unconditional.** -/
theorem thm_construction_fixed {m₁ : ℕ} [NeZero m₁] (hsq : Squarefree m₁) (hodd : Odd m₁)
    (h1 : 1 < m₁) :
    Tendsto (fun N : ℕ => Kdep.Kpar (Construction.Pjac m₁ N) N) atTop (𝓝 2) ∧
    (∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ N : ℕ in atTop,
      Kdep.RamareSetting N (Construction.Pjac m₁ N) ∧
      ∀ x ∈ Construction.cuspPts m₁,
        IsCusp (Construction.Pjac m₁ N) (Construction.A0 m₁ * (1 + ε N)) x) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∃ A : ℝ, |A / Construction.A0 m₁ - 1| ≤ ε ∧
      ∃ X : Finset ℝ, WellSpaced (1 / (N : ℝ)) X ∧ (∀ x ∈ X, IsCusp (Construction.Pjac m₁ N) A x) ∧
        (1 - ε) * ((Real.sqrt m₁ - 1) ^ 2 / (Nat.totient m₁ : ℝ)) ≤
          (X.card : ℝ) / (A ^ 2 * Kdep.Kpar (Construction.Pjac m₁ N) N)) :=
  ⟨Construction.K_tendsto_two hsq hodd h1, Construction.cusps_fixed hsq hodd h1,
    Construction.ratio_fixed hsq hodd h1⟩

/-- **Theorem 1.6(i)**: `K = 2 + O(1/log N)` uniformly for odd squarefree `1 < m₁ ≤ (log N)^C`.
Needs `Hyp.SiegelWalfisz`. -/
theorem thm_construction_i (H_SW : Hyp.SiegelWalfisz) (C : ℝ) (hC : 0 < C) :
    ∃ c N₀ : ℝ, ∀ N : ℕ, N₀ ≤ N → ∀ m₁ : ℕ, 1 < m₁ → Odd m₁ → Squarefree m₁ →
      (m₁ : ℝ) ≤ Real.log N ^ C →
        |Kdep.Kpar (Construction.Pjac m₁ N) N - 2| ≤ c / Real.log N :=
  Construction.K_uniform H_SW C hC

/-- **Theorem 1.6(ii),(iii)**: there is `ε_N → 0` such that eventually, for every odd squarefree
`1 < m₁ ≤ (log N)^C`, `𝒫*` is in Ramaré's setting, `2m₁ ≤ N`, and each of the `2φ(m₁)` points
`c/m₁`, `c/m₁ + 1/2` is an `A₀(m₁)(1 + ε_N)`-cusp; these points are `1/(2m₁)`-well spaced.
(ii) needs `Hyp.SiegelWalfisz`; (iii) is unconditional. -/
theorem thm_construction_ii_iii (H_SW : Hyp.SiegelWalfisz) (C : ℝ) (hC : 0 < C) :
    (∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ N : ℕ in atTop, ∀ m₁ : ℕ, 1 < m₁ → Odd m₁ →
      Squarefree m₁ → (m₁ : ℝ) ≤ Real.log N ^ C →
        Kdep.RamareSetting N (Construction.Pjac m₁ N) ∧ 2 * m₁ ≤ N ∧
        ∀ x ∈ Construction.cuspPts m₁,
          IsCusp (Construction.Pjac m₁ N) (Construction.A0 m₁ * (1 + ε N)) x) ∧
    (∀ m₁ : ℕ, Odd m₁ → (Construction.cuspPts m₁).card = 2 * Nat.totient m₁ ∧
      WellSpaced (1 / (2 * (m₁ : ℝ))) (Construction.cuspPts m₁)) :=
  ⟨Construction.cusps_uniform H_SW C hC,
    fun _ hodd => ⟨Construction.card_cuspPts hodd, Construction.wellSpaced_cuspPts hodd⟩⟩

/-- **Theorem 1.6, ratio**: for `A = A₀(m₁)(1 + ε_N)`,
`ℛ(𝒫*, A)/(A²K) ≥ (1 − ε'_N)(√m₁ − 1)²/φ(m₁)` uniformly for `m₁ ≤ (log N)^C`, with
`ε_N, ε'_N → 0` (two error functions, as the paper's two `o(1)`).  Needs `Hyp.SiegelWalfisz`. -/
alias thm_construction_ratio := Construction.ratio_uniform

/-! ### `m₁ = Q_y`: the asymptotic `(e^γ/2 + o(1)) log log A` -/

/-- `primorial y = 2 Q_y` for `y ≥ 2`. -/
lemma primorial_eq_two_mul_Qy {y : ℕ} (hy : 2 ≤ y) : primorial y = 2 * Construction.Qy y := by
  rw [primorial_eq_prod_primesLE, Construction.Qy,
    ← Finset.prod_filter_mul_prod_filter_not (Nat.primesLE y) (fun p => 3 ≤ p)]
  have h2 : (Nat.primesLE y).filter (fun p => ¬ 3 ≤ p) = {2} := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primesLE, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨-, hp⟩, h3⟩
      have := hp.two_le
      omega
    · rintro rfl
      exact ⟨⟨hy, Nat.prime_two⟩, by norm_num⟩
  rw [h2, Finset.prod_singleton, mul_comm]

/-- `log Q_y ≥ y/5 − log 2` for `y ≥ 2` (Chebyshev, `Classical.theta_lower_explicit`). -/
lemma log_Qy_ge {y : ℕ} (hy : 2 ≤ y) :
    (y : ℝ) / 5 - Real.log 2 ≤ Real.log (Construction.Qy y) := by
  have hθ := PaperA.Classical.theta_lower_explicit (y : ℝ) (by exact_mod_cast hy)
  have hQ0 : (Construction.Qy y : ℝ) ≠ 0 := by exact_mod_cast (Construction.Qy_pos y).ne'
  rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast, primorial_eq_two_mul_Qy hy,
    Nat.cast_mul, Real.log_mul (by norm_num) hQ0] at hθ
  push_cast at hθ
  linarith

/-- `Q_y³ ≤ φ(Q_y)⁵`, from `p³ ≤ (p − 1)⁵` for `p ≥ 3`. -/
lemma Qy_pow_three_le_totient_pow_five (y : ℕ) :
    (Construction.Qy y : ℝ) ^ 3 ≤ (Nat.totient (Construction.Qy y) : ℝ) ^ 5 := by
  set s := (Nat.primesLE y).filter (fun p => 3 ≤ p)
  have hs : ∀ p ∈ s, p.Prime := fun p hp => (Construction.mem_Qy_set.mp hp).2.1
  have hφ : (Nat.totient (Construction.Qy y) : ℝ) = ∏ p ∈ s, ((p : ℝ) - 1) := by
    rw [Construction.Qy, Kdep.totient_prod_primes s hs, Nat.cast_prod]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [Nat.cast_sub (hs p hp).one_lt.le, Nat.cast_one]
  have hQ : (Construction.Qy y : ℝ) = ∏ p ∈ s, (p : ℝ) := by rw [Construction.Qy, Nat.cast_prod]
  rw [hQ, hφ, ← Finset.prod_pow, ← Finset.prod_pow]
  refine Finset.prod_le_prod₀ (fun p _ => by positivity) fun p hp => ?_
  have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (Construction.mem_Qy_set.mp hp).2.2
  have hq : (2 : ℝ) ≤ p - 1 := by linarith
  have h1 : (p : ℝ) ^ 3 ≤ (3 / 2 * ((p : ℝ) - 1)) ^ 3 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 3
  have h4 : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
  have h5 : (0 : ℝ) ≤ ((p : ℝ) - 1) ^ 3 := by positivity
  have e1 : (3 / 2 * ((p : ℝ) - 1)) ^ 3 = 27 / 8 * ((p : ℝ) - 1) ^ 3 := by ring
  have e2 : ((p : ℝ) - 1) ^ 5 = ((p : ℝ) - 1) ^ 2 * ((p : ℝ) - 1) ^ 3 := by ring
  rw [e1] at h1
  rw [e2]
  nlinarith

/-- `log A₀(Q_y) ≥ log Q_y / 10` for `y ≥ 3`. -/
lemma log_A0_Qy_ge {y : ℕ} (hy : 3 ≤ y) :
    Real.log (Construction.Qy y) / 10 ≤ Real.log (Construction.A0 (Construction.Qy y)) := by
  have h1 := Construction.one_lt_Qy hy
  have hm1 : (1 : ℝ) < Construction.Qy y := by exact_mod_cast h1
  have hφpos : (0 : ℝ) < Nat.totient (Construction.Qy y) := by
    exact_mod_cast Nat.totient_pos.2 (by omega)
  have hs : 1 < Real.sqrt (Construction.Qy y) := GaussFlat.one_lt_sqrt_of_one_lt hm1
  have hlogφ : 3 / 5 * Real.log (Construction.Qy y) ≤
      Real.log (Nat.totient (Construction.Qy y)) := by
    have := Real.log_le_log (by positivity) (Qy_pow_three_le_totient_pow_five y)
    rw [Real.log_pow, Real.log_pow] at this
    push_cast at this
    linarith
  have hlogs : Real.log (Real.sqrt (Construction.Qy y) - 1) ≤ Real.log (Construction.Qy y) / 2 := by
    rw [← Real.log_sqrt (by linarith)]
    exact Real.log_le_log (by linarith) (by linarith)
  rw [Construction.A0, Real.log_div hφpos.ne' (by linarith)]
  linarith

/-- `log log A₀(Q_y) / log y → 1` (from `y/100 ≤ log A₀(Q_y) ≤ 3y` for `y ≥ 11`).
Unconditional. -/
theorem loglog_A0_Qy_div_log :
    Tendsto (fun y : ℕ => Real.log (Real.log (Construction.A0 (Construction.Qy y))) / Real.log y)
      atTop (𝓝 1) := by
  have hlog : Tendsto (fun y : ℕ => Real.log y) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hup : Tendsto (fun y : ℕ => 1 + Real.log 3 / Real.log y) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hlog)
  have hlo : Tendsto (fun y : ℕ => 1 - Real.log 100 / Real.log y) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hlog)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 11] with y hy
    have hy' : (11 : ℝ) ≤ y := by exact_mod_cast hy
    have hly : 0 < Real.log y := Real.log_pos (by linarith)
    have hA := log_A0_Qy_ge (y := y) (by omega)
    have hQ := log_Qy_ge (y := y) (by omega)
    have hl2 : Real.log 2 < 0.7 := by have := Real.log_two_lt_d9; linarith
    have hAy : (y : ℝ) / 100 ≤ Real.log (Construction.A0 (Construction.Qy y)) := by linarith
    have hll : Real.log ((y : ℝ) / 100) ≤
        Real.log (Real.log (Construction.A0 (Construction.Qy y))) :=
      Real.log_le_log (by positivity) hAy
    rw [Real.log_div (by positivity) (by norm_num)] at hll
    rw [le_div_iff₀ hly]
    have : (1 - Real.log 100 / Real.log y) * Real.log y = Real.log y - Real.log 100 := by
      field_simp
    linarith
  · filter_upwards [eventually_ge_atTop 11] with y hy
    have hy' : (11 : ℝ) ≤ y := by exact_mod_cast hy
    have hly : 0 < Real.log y := Real.log_pos (by linarith)
    have hA3 := Construction.three_le_A0_Qy hy
    have hA0 := Construction.A0_pos (Construction.one_lt_Qy (y := y) (by omega))
    have hlogA : 0 < Real.log (Construction.A0 (Construction.Qy y)) := Real.log_pos (by linarith)
    have h2A := Construction.log_two_A0_Qy_le (y := y) (by omega)
    have hle : Real.log (Construction.A0 (Construction.Qy y)) ≤ 3 * y :=
      le_trans (Real.log_le_log hA0 (by linarith)) h2A
    have hll : Real.log (Real.log (Construction.A0 (Construction.Qy y))) ≤
        Real.log 3 + Real.log y := by
      rw [← Real.log_mul (by norm_num) (by linarith)]
      exact Real.log_le_log hlogA hle
    rw [div_le_iff₀ hly]
    have : (1 + Real.log 3 / Real.log y) * Real.log y = Real.log y + Real.log 3 := by
      field_simp
    linarith

/-- **Theorem 1.6, `m₁ = Q_y`, the asymptotic equality** (conditional form):
`(√Q_y − 1)²/φ(Q_y) = (e^γ/2 + o(1)) log log A₀(Q_y)`. -/
theorem thm_construction_Qy_loglog_of_hyp (H_Mertens : Hyp.MertensThird) :
    Tendsto (fun y : ℕ => ((Real.sqrt (Construction.Qy y) - 1) ^ 2 /
        (Nat.totient (Construction.Qy y) : ℝ)) /
      Real.log (Real.log (Construction.A0 (Construction.Qy y)))) atTop (𝓝 (eγ / 2)) := by
  have h := (Construction.tendsto_gQ H_Mertens).div loglog_A0_Qy_div_log one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with y hy
  have hy' : (3 : ℝ) ≤ y := by exact_mod_cast hy
  have hly : Real.log y ≠ 0 := (Real.log_pos (by linarith)).ne'
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ hly, Construction.gQ,
    Construction.totient_div_A0_sq (Construction.one_lt_Qy hy)]

/-- **Theorem 1.6, `m₁ = Q_y`, the asymptotic equality**:
`(√Q_y − 1)²/φ(Q_y) = (e^γ/2 + o(1)) log log A₀(Q_y)`.  **Unconditional.** -/
theorem thm_construction_Qy_loglog :
    Tendsto (fun y : ℕ => ((Real.sqrt (Construction.Qy y) - 1) ^ 2 /
        (Nat.totient (Construction.Qy y) : ℝ)) /
      Real.log (Real.log (Construction.A0 (Construction.Qy y)))) atTop (𝓝 (eγ / 2)) :=
  thm_construction_Qy_loglog_of_hyp mertens_third

/-- **Theorem 1.6, `m₁ = Q_y`**, conditional form (`Hyp.SiegelWalfisz`, `Hyp.MertensThird`). -/
theorem thm_construction_Qy_of_hyp (H_SW : Hyp.SiegelWalfisz) (H_Mertens : Hyp.MertensThird)
    (C : ℝ) (hC : 0 < C) :
    Tendsto (fun y : ℕ => ((Construction.Qy y : ℝ) / (Nat.totient (Construction.Qy y) : ℝ)) /
      Real.log y) atTop (𝓝 (eγ / 2)) ∧
    Tendsto (fun y : ℕ => ((Real.sqrt (Construction.Qy y) - 1) ^ 2 /
        (Nat.totient (Construction.Qy y) : ℝ)) /
      Real.log (Real.log (Construction.A0 (Construction.Qy y)))) atTop (𝓝 (eγ / 2)) ∧
    ∃ ε₁ : ℕ → ℝ, Tendsto ε₁ atTop (𝓝 0) ∧ (∀ N, 0 ≤ ε₁ N) ∧
    ∀ ε : ℝ, 0 < ε → ∃ (y₀ : ℕ) (N₀ : ℝ), ∀ y : ℕ, y₀ ≤ y → ∀ N : ℕ, N₀ ≤ N →
      (Construction.Qy y : ℝ) ≤ Real.log N ^ C →
      3 ≤ Construction.A0 (Construction.Qy y) * (1 + ε₁ N) ∧
      ∃ X : Finset ℝ, X.card = 2 * Nat.totient (Construction.Qy y) ∧
        WellSpaced (1 / (N : ℝ)) X ∧
        (∀ x ∈ X, IsCusp (Construction.Pjac (Construction.Qy y) N)
          (Construction.A0 (Construction.Qy y) * (1 + ε₁ N)) x) ∧
        (eγ / 2 - ε) * Real.log (Real.log (Construction.A0 (Construction.Qy y) * (1 + ε₁ N))) ≤
          (X.card : ℝ) / ((Construction.A0 (Construction.Qy y) * (1 + ε₁ N)) ^ 2 *
            Kdep.Kpar (Construction.Pjac (Construction.Qy y) N) N) :=
  ⟨Construction.Qy_ratio_mertens H_Mertens, thm_construction_Qy_loglog_of_hyp H_Mertens,
    Construction.ratio_Qy H_SW H_Mertens C hC⟩

/-- **Theorem 1.6, `m₁ = Q_y`** (Step 7): `Q_y/φ(Q_y) ~ (e^γ/2) log y`;
`(√Q_y − 1)²/φ(Q_y) = (e^γ/2 + o(1)) log log A₀(Q_y)`; and there is `ε₁(N) → 0`, `ε₁ ≥ 0`, such
that at the cusp level `A = A₀(Q_y)(1 + ε₁(N)) ≥ 3`, for every `ε > 0`, all `y ≥ y₀` and all
`N ≥ N₀` with `Q_y ≤ (log N)^C`, the `2φ(Q_y)` cusp points form a `1/N`-well spaced set `X` of
`A`-cusps of `𝒫* = Pjac(Q_y, N)` with `|X|/(A²K) ≥ (e^γ/2 − ε) log log A`.
Needs `Hyp.SiegelWalfisz` only.  (The cusp level and `|X|` are fixed by the construction; an
earlier version with `∃ A ≥ 1, ∃ X` was vacuous and has been corrected.) -/
theorem thm_construction_Qy (H_SW : Hyp.SiegelWalfisz) (C : ℝ) (hC : 0 < C) :
    Tendsto (fun y : ℕ => ((Construction.Qy y : ℝ) / (Nat.totient (Construction.Qy y) : ℝ)) /
      Real.log y) atTop (𝓝 (eγ / 2)) ∧
    Tendsto (fun y : ℕ => ((Real.sqrt (Construction.Qy y) - 1) ^ 2 /
        (Nat.totient (Construction.Qy y) : ℝ)) /
      Real.log (Real.log (Construction.A0 (Construction.Qy y)))) atTop (𝓝 (eγ / 2)) ∧
    ∃ ε₁ : ℕ → ℝ, Tendsto ε₁ atTop (𝓝 0) ∧ (∀ N, 0 ≤ ε₁ N) ∧
    ∀ ε : ℝ, 0 < ε → ∃ (y₀ : ℕ) (N₀ : ℝ), ∀ y : ℕ, y₀ ≤ y → ∀ N : ℕ, N₀ ≤ N →
      (Construction.Qy y : ℝ) ≤ Real.log N ^ C →
      3 ≤ Construction.A0 (Construction.Qy y) * (1 + ε₁ N) ∧
      ∃ X : Finset ℝ, X.card = 2 * Nat.totient (Construction.Qy y) ∧
        WellSpaced (1 / (N : ℝ)) X ∧
        (∀ x ∈ X, IsCusp (Construction.Pjac (Construction.Qy y) N)
          (Construction.A0 (Construction.Qy y) * (1 + ε₁ N)) x) ∧
        (eγ / 2 - ε) * Real.log (Real.log (Construction.A0 (Construction.Qy y) * (1 + ε₁ N))) ≤
          (X.card : ℝ) / ((Construction.A0 (Construction.Qy y) * (1 + ε₁ N)) ^ 2 *
            Kdep.Kpar (Construction.Pjac (Construction.Qy y) N) N) :=
  thm_construction_Qy_of_hyp H_SW mertens_third C hC

/-- Conditional form of `thm_construction_f_lower_bound` (the classical hypotheses as arguments). -/
theorem thm_construction_f_lower_bound_of_hyp (H_Mertens : Hyp.MertensThird) (f : ℝ → ℝ)
    (hf : MonotoneOn f (Set.Ici 0)) (A₁ : ℕ → ℝ) (hA₁ : Tendsto A₁ atTop atTop)
    (hbound : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ P : Finset ℕ, Kdep.RamareSetting N P →
      Kdep.Kpar P N ≤ 3 → ∀ A : ℝ, 1 ≤ A → A ≤ A₁ N → ∀ X : Finset ℝ,
      WellSpaced (1 / (N : ℝ)) X → (∀ x ∈ X, IsCusp P A x) →
        (X.card : ℝ) ≤ A ^ 2 * Kdep.Kpar P N * f (Real.log A)) :
    ∀ ε : ℝ, 0 < ε → ∃ u₀ : ℝ, ∀ u : ℝ, u₀ ≤ u → (eγ / 2 - ε) * Real.log u ≤ f u :=
  Construction.f_lower_bound' H_Mertens f hf A₁ hA₁ hbound

/-- **Theorem 1.6, last sentence**: if `f` is non-decreasing on `[0, ∞)` and
`ℛ(𝒫*, A) ≤ A²K f(log A)` for all large `N`, all `𝒫*` with `K ≤ 3` and all `1 ≤ A ≤ A₁(N)`,
`A₁(N) → ∞`, then `f(u) ≥ (e^γ/2 − o(1)) log u`.  **Unconditional.** -/
theorem thm_construction_f_lower_bound (f : ℝ → ℝ)
    (hf : MonotoneOn f (Set.Ici 0)) (A₁ : ℕ → ℝ) (hA₁ : Tendsto A₁ atTop atTop)
    (hbound : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ P : Finset ℕ, Kdep.RamareSetting N P →
      Kdep.Kpar P N ≤ 3 → ∀ A : ℝ, 1 ≤ A → A ≤ A₁ N → ∀ X : Finset ℝ,
      WellSpaced (1 / (N : ℝ)) X → (∀ x ∈ X, IsCusp P A x) →
        (X.card : ℝ) ≤ A ^ 2 * Kdep.Kpar P N * f (Real.log A)) :
    ∀ ε : ℝ, 0 < ε → ∃ u₀ : ℝ, ∀ u : ℝ, u₀ ≤ u → (eγ / 2 - ε) * Real.log u ≤ f u :=
  thm_construction_f_lower_bound_of_hyp mertens_third f hf A₁ hA₁ hbound

/-- Conditional form of `cor_s5_monotone` (the classical hypotheses as arguments). -/
theorem cor_s5_monotone_of_hyp (H_Mertens : Hyp.MertensThird) (f : ℝ → ℝ)
    (hf : MonotoneOn f (Set.Ici 0))
    (hbound : ∀ A₁ : ℝ, 1 ≤ A₁ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ A : ℝ, 1 ≤ A → A ≤ A₁ →
      ∀ P : Finset ℕ, Kdep.RamareSetting N P → Kdep.Kpar P N ≤ 2 → ∀ X : Finset ℝ,
      WellSpaced (1 / (N : ℝ)) X → (∀ x ∈ X, IsCusp P A x) →
        (X.card : ℝ) ≤ A ^ 2 * Kdep.Kpar P N * f (Real.log A)) :
    ∀ ε : ℝ, 0 < ε → ∃ u₀ : ℝ, ∀ u : ℝ, u₀ ≤ u → (eγ / 2 - ε) * Real.log u ≤ f u :=
  Construction.cor_s5_monotone' H_Mertens f hf hbound

/-- **Corollary `cor:s5-monotone`**: if `f` is non-decreasing on `[0, ∞)` and for every `A₁ ≥ 1`
there is `N₀(A₁)` with `ℛ(𝒫*, A) ≤ A²K f(log A)` for `N ≥ N₀`, `1 ≤ A ≤ A₁` and all `𝒫*` with
`K ≤ 2`, then `f(u) ≥ (e^γ/2 − o(1)) log u`.  **Unconditional** (the paper's
`K_N < 2` step, which used Siegel–Walfisz, is replaced by padding). -/
theorem cor_s5_monotone (f : ℝ → ℝ)
    (hf : MonotoneOn f (Set.Ici 0))
    (hbound : ∀ A₁ : ℝ, 1 ≤ A₁ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ A : ℝ, 1 ≤ A → A ≤ A₁ →
      ∀ P : Finset ℕ, Kdep.RamareSetting N P → Kdep.Kpar P N ≤ 2 → ∀ X : Finset ℝ,
      WellSpaced (1 / (N : ℝ)) X → (∀ x ∈ X, IsCusp P A x) →
        (X.card : ℝ) ≤ A ^ 2 * Kdep.Kpar P N * f (Real.log A)) :
    ∀ ε : ℝ, 0 < ε → ∃ u₀ : ℝ, ∀ u : ℝ, u₀ ≤ u → (eγ / 2 - ε) * Real.log u ≤ f u :=
  cor_s5_monotone_of_hyp mertens_third f hf hbound

/-- **`rem:s5-range`**: `2A₀(Q_y)² ≤ 1.04 Q_y` for `y ≥ 5`.  Unconditional. -/
alias rem_s5_range := Construction.two_A0_Qy_sq_le

/-- **`rem:s5-range`**, second paragraph: `A₀(p) = √p + 1` for primes `p`.  Unconditional. -/
alias rem_s5_range_prime := Construction.A0_prime

/-! ## §6: Theorem 1.7 (`thm:finite`) and Lemma `lem:moment` -/

/-- **`lem:s6-Phi`**, finiteness and monotonicity: the set defining `Φ(T)` is bounded above,
`Φ(T) ≥ 1` for `T ≥ 1`, and `Φ` is non-decreasing on `[1, ∞)`.  Unconditional. -/
theorem lem_s6_Phi_basic :
    (∀ T : ℝ, BddAbove ((fun f : ℕ => (f : ℝ) / Nat.totient f) ''
      {f : ℕ | 1 ≤ f ∧ Squarefree f ∧ (Nat.totient f : ℝ) ≤ T * Real.sqrt f})) ∧
    (∀ T : ℝ, 1 ≤ T → 1 ≤ FiniteCoset.Phi T) ∧ MonotoneOn FiniteCoset.Phi (Set.Ici 1) :=
  ⟨FiniteCoset.Phi_bddAbove, FiniteCoset.one_le_Phi, FiniteCoset.Phi_mono⟩

/-- Conditional form of `lem_s6_Phi_asymp` (the classical hypotheses as arguments). -/
theorem lem_s6_Phi_asymp_of_hyp (H_Mertens : Hyp.MertensThird) :
    ∃ C : ℝ, ∀ T : ℝ, 3 ≤ T → |FiniteCoset.Phi T - eγ * Real.log (Real.log T)| ≤ C :=
  FiniteCoset.Phi_asymp_of_mertens3 (PaperA.Classical.mertens3_bigO H_Mertens)

/-- **`lem:s6-Phi`**, asymptotic: `Φ(T) = e^γ log log T + O(1)` for `T ≥ 3`.
**Unconditional** (via `Classical.mertens3_bigO`). -/
theorem lem_s6_Phi_asymp :
    ∃ C : ℝ, ∀ T : ℝ, 3 ≤ T → |FiniteCoset.Phi T - eγ * Real.log (Real.log T)| ≤ C :=
  lem_s6_Phi_asymp_of_hyp mertens_third

/-- **`lem:s6-Phi`**, explicit two-sided bounds: `W(log T) ≤ Φ(T)`, and
`Φ(T) ≤ W(log T)(1 + 24/log log T)` when `log log T ≥ 24`, with `W(y) = ∏_{p≤y} p/(p−1)`.
Unconditional. -/
theorem lem_s6_Phi_explicit :
    (∀ T : ℝ, 1 ≤ T → FiniteCoset.Wprod (Real.log T) ≤ FiniteCoset.Phi T) ∧
    (∀ T : ℝ, 1 ≤ T → 24 ≤ Real.log (Real.log T) →
      FiniteCoset.Phi T ≤ FiniteCoset.Wprod (Real.log T) * (1 + 24 / Real.log (Real.log T))) :=
  ⟨FiniteCoset.Wprod_log_le_Phi, FiniteCoset.Phi_le_Wprod⟩

/-- **`lem:s6-Phi`**, ratio form, conditional form. -/
alias lem_s6_Phi_ratio_of_hyp := FiniteCoset.Phi_ratio

/-- **`lem:s6-Phi`**, ratio form: `Φ(T)/log log T → e^γ`.  **Unconditional.** -/
theorem lem_s6_Phi_ratio :
    Tendsto (fun T : ℝ => FiniteCoset.Phi T / Real.log (Real.log T)) atTop (𝓝 eγ) :=
  FiniteCoset.Phi_ratio mertens_third

/-- **`lem:s6-charsum`**: for a character `χ` mod squarefree `m` with conductor `f`,
`|∑_x χ(x) e(bx/m)| = 1_{(b,f)=1} √f φ(m/f)/φ((m/f)/(b, m/f))`.  Unconditional. -/
alias lem_s6_charsum := FiniteCoset.norm_charSum

/-- Witness-character step of the proof of `thm:finite`(a).  Unconditional. -/
alias thm_finite_a_witness := FiniteCoset.exists_witness_conductor

/-- **Theorem 1.7(a) (`thm:finite-coset`)**: if `U` is a union of cosets of a subgroup
`H ≤ (ℤ/m)ˣ` of index `J`, then `|Spec_{1/A}(U)| ≤ 11 J³ A² Φ(JA)` for `A ≥ 1`.
**Unconditional** (the Erdős–Bateman interface is discharged by `Classical.erdos_sum`). -/
theorem thm_finite_a {m : ℕ} [NeZero m] (hsq : Squarefree m) (H : Subgroup (ZMod m)ˣ)
    (U : Finset (ZMod m)) (hU : U.Nonempty) (hUunits : ∀ x ∈ U, IsUnit x)
    (hcoset : ∀ u : (ZMod m)ˣ, (u : ZMod m) ∈ U → ∀ h ∈ H, ((u * h : (ZMod m)ˣ) : ZMod m) ∈ U)
    (A : ℝ) (hA : 1 ≤ A) :
    ((GaussFlat.Spec U A).card : ℝ) ≤
      11 * (H.index : ℝ) ^ 3 * A ^ 2 * FiniteCoset.Phi (H.index * A) :=
  FiniteCoset.card_Spec_coset_le PaperA.Classical.erdos_sum hsq H U hU hUunits hcoset A hA

/-- Conditional form of `thm_finite_a_full` (the classical hypotheses as arguments). -/
theorem thm_finite_a_full_of_hyp (H_Mertens : Hyp.MertensThird) :
    (∀ (m : ℕ) [NeZero m], Squarefree m → ∀ (H : Subgroup (ZMod m)ˣ) (U : Finset (ZMod m)),
      U.Nonempty → (∀ x ∈ U, IsUnit x) →
      (∀ u : (ZMod m)ˣ, (u : ZMod m) ∈ U → ∀ h ∈ H, ((u * h : (ZMod m)ˣ) : ZMod m) ∈ U) →
      ∀ A : ℝ, 1 ≤ A →
        ((GaussFlat.Spec U A).card : ℝ) ≤
          11 * (H.index : ℝ) ^ 3 * A ^ 2 * FiniteCoset.Phi (H.index * A)) ∧
    ∃ C : ℝ, ∀ T : ℝ, 3 ≤ T → |FiniteCoset.Phi T - eγ * Real.log (Real.log T)| ≤ C :=
  ⟨fun _ _ hsq H U hU hUunits hcoset A hA => thm_finite_a hsq H U hU hUunits hcoset A hA,
    lem_s6_Phi_asymp_of_hyp H_Mertens⟩

/-- **Theorem 1.7(a)**, both statements: the bound `11 J³ A² Φ(JA)` and
`Φ(T) = e^γ log log T + O(1)`.  **Unconditional.** -/
theorem thm_finite_a_full :
    (∀ (m : ℕ) [NeZero m], Squarefree m → ∀ (H : Subgroup (ZMod m)ˣ) (U : Finset (ZMod m)),
      U.Nonempty → (∀ x ∈ U, IsUnit x) →
      (∀ u : (ZMod m)ˣ, (u : ZMod m) ∈ U → ∀ h ∈ H, ((u * h : (ZMod m)ˣ) : ZMod m) ∈ U) →
      ∀ A : ℝ, 1 ≤ A →
        ((GaussFlat.Spec U A).card : ℝ) ≤
          11 * (H.index : ℝ) ^ 3 * A ^ 2 * FiniteCoset.Phi (H.index * A)) ∧
    ∃ C : ℝ, ∀ T : ℝ, 3 ≤ T → |FiniteCoset.Phi T - eγ * Real.log (Real.log T)| ≤ C :=
  thm_finite_a_full_of_hyp mertens_third

/-- **`rem:s6-index2`**: for a subgroup of index `2`, `|Spec_{1/A}(U)| ≤ 88 A² Φ(2A)`.
**Unconditional.** -/
theorem rem_s6_index2 {m : ℕ} [NeZero m] (hsq : Squarefree m) (H : Subgroup (ZMod m)ˣ)
    (hH : H.index = 2) (U : Finset (ZMod m)) (hU : U.Nonempty) (hUunits : ∀ x ∈ U, IsUnit x)
    (hcoset : ∀ u : (ZMod m)ˣ, (u : ZMod m) ∈ U → ∀ h ∈ H, ((u * h : (ZMod m)ˣ) : ZMod m) ∈ U)
    (A : ℝ) (hA : 1 ≤ A) :
    ((GaussFlat.Spec U A).card : ℝ) ≤ 88 * A ^ 2 * FiniteCoset.Phi (2 * A) :=
  FiniteCoset.card_Spec_index_two_le PaperA.Classical.erdos_sum hsq H hH U hU hUunits hcoset A hA

/-- Conditional form of `rem_s6_index2_asymp` (the classical hypotheses as arguments). -/
theorem rem_s6_index2_asymp_of_hyp (H_Mertens : Hyp.MertensThird) :
    ∃ C : ℝ, ∀ (m : ℕ) [NeZero m], Squarefree m → ∀ H : Subgroup (ZMod m)ˣ, H.index = 2 →
      ∀ U : Finset (ZMod m), U.Nonempty → (∀ x ∈ U, IsUnit x) →
      (∀ u : (ZMod m)ˣ, (u : ZMod m) ∈ U → ∀ h ∈ H, ((u * h : (ZMod m)ˣ) : ZMod m) ∈ U) →
      ∀ A : ℝ, 3 ≤ A →
        ((GaussFlat.Spec U A).card : ℝ) ≤
          A ^ 2 * 2 * (44 * eγ * Real.log (Real.log A) + C) :=
  FiniteCoset.card_Spec_index_two_asymp PaperA.Classical.erdos_sum
    (PaperA.Classical.mertens3_bigO H_Mertens)

/-- **`rem:s6-index2`**, asymptotic form: `|Spec_{1/A}(U)| ≤ A²K(44 e^γ log log A + O(1))`
(`K = 2`) uniformly in `m`, `H` of index `2`, `U`, for `A ≥ 3`.  **Unconditional.** -/
theorem rem_s6_index2_asymp :
    ∃ C : ℝ, ∀ (m : ℕ) [NeZero m], Squarefree m → ∀ H : Subgroup (ZMod m)ˣ, H.index = 2 →
      ∀ U : Finset (ZMod m), U.Nonempty → (∀ x ∈ U, IsUnit x) →
      (∀ u : (ZMod m)ˣ, (u : ZMod m) ∈ U → ∀ h ∈ H, ((u * h : (ZMod m)ˣ) : ZMod m) ∈ U) →
      ∀ A : ℝ, 3 ≤ A →
        ((GaussFlat.Spec U A).card : ℝ) ≤
          A ^ 2 * 2 * (44 * eγ * Real.log (Real.log A) + C) :=
  rem_s6_index2_asymp_of_hyp mertens_third

/-- **`ssec:s6-product`**: for a CRT product set `U` (squarefree `m`), `|U| = ∏_{p∣m} |V_p|` and
`K = ∏_{p∣m} (p−1)/|V_p|`.  Unconditional. -/
theorem s6_product_card_K {m : ℕ} [NeZero m] (hsq : Squarefree m) {V : (p : ℕ) → Finset (ZMod p)}
    (hV : FiniteProduct.ProdHyp m V) :
    (FiniteProduct.prodSet m V).card = ∏ p ∈ m.primeFactors, (V p).card ∧
      GaussFlat.Kidx (FiniteProduct.prodSet m V) =
        ∏ p ∈ m.primeFactors, ((p : ℝ) - 1) / ((V p).card : ℝ) :=
  ⟨FiniteProduct.card_prodSet hsq hV, FiniteProduct.Kidx_prodSet hsq hV⟩

/-- **`ssec:s6-product`**: `∑_{p≤x} 1/(p(p−1)) < 0.7732`.  Unconditional. -/
alias s6_sum_inv_p_mul_pred_lt := FiniteProduct.sum_inv_p_mul_pred_lt

/-- **`lem:s6-local`(i)**: `∑_t ρ_V(t)² = p/|V|` (any primitive additive character, any modulus).
Unconditional. -/
alias lem_s6_local_i := ProductMoment.parseval_rho

/-- **`lem:s6-local`(ii)**: `λ ≤ w/v`.  Unconditional. -/
alias lem_s6_local_ii := ProductMoment.lam1_le_compl

/-- **`lem:s6-local`(iii)**: `λ² ≤ 1 − (v−1)(2v−1)/(3p²)` (the hypothesis `0 ∉ V` is not
needed).  Unconditional. -/
alias lem_s6_local_iii := FiniteProduct.lam_sq_le

/-- **`lem:s6-local`(iv)**: `1 − λ^{2δ} ≥ δ(1 − λ²)` for `0 ≤ δ ≤ 1`.  Unconditional. -/
alias lem_s6_local_iv := ProductMoment.one_sub_rpow_ge

/-- **`lem:s6-mertens`** (`eq:s6-M1`–`eq:s6-M3`).  Needs `Hyp.RS62Theorem5`. -/
alias lem_s6_mertens := FiniteProduct.lem_s6_mertens

/-- **`lem:moment`**, Steps 1–2: `∑_b (|ĥ(b)|/|U|)^{2+2δ} ≤ K exp(∑_{p∣m} e_p⁺)`.
Unconditional. -/
alias lem_moment_steps12 := FiniteProduct.moment_le_Kidx_exp

/-- **`lem:moment`**, Step 3 (cases NF, Z, C): a bad prime `p > (64/δ)²` has `κ_p ≥ p^{1/4}`.
Unconditional. -/
alias lem_moment_step3 := FiniteProduct.kappa_ge_of_ef

/-- **Lemma `lem:moment`** (`e^{O(1)}` form of §1.5): there is an absolute `C` such that for every
squarefree `m`, every CRT product set `U` and `0 < δ ≤ 1`,
`∑_b (|ĥ(b)|/|U|)^{2+2δ} ≤ C K max(1/δ, log log 3K)`.  **Unconditional** (Mertens'
second theorem is proved in `Classical`). -/
theorem lem_moment :
    ∃ C : ℝ, ∀ (m : ℕ) [NeZero m], Squarefree m → ∀ V : (p : ℕ) → Finset (ZMod p),
      FiniteProduct.ProdHyp m V → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        ∑ b : ZMod m, (‖GaussFlat.hhat (FiniteProduct.prodSet m V) b‖ /
            (FiniteProduct.prodSet m V).card) ^ (2 + 2 * δ) ≤
          C * GaussFlat.Kidx (FiniteProduct.prodSet m V) *
            max (1 / δ) (Real.log (Real.log (3 * GaussFlat.Kidx (FiniteProduct.prodSet m V)))) :=
  FiniteProduct.moment_bigO PaperA.Classical.mertens2_bigO

/-- **Lemma `lem:moment` with the paper's constant `430`.**  Needs `Hyp.RS62Theorem5`. -/
alias lem_moment_430 := FiniteProduct.lem_moment

/-- **Theorem 1.7(b) (`thm:finite-product`)**: there is an absolute `C` such that for every
squarefree `m`, every CRT product set `U = {x : x mod p ∈ V_p ∀ p ∣ m}` (`∅ ≠ V_p ⊂ (ℤ/p)ˣ`) and
`A ≥ 1`, `|Spec_{1/A}(U)| ≤ C A²K (log 2A + log log 3K)`.  **Unconditional.** -/
theorem thm_finite_b :
    ∃ C : ℝ, ∀ (m : ℕ) [NeZero m], Squarefree m → ∀ V : (p : ℕ) → Finset (ZMod p),
      FiniteProduct.ProdHyp m V → ∀ A : ℝ, 1 ≤ A →
        ((GaussFlat.Spec (FiniteProduct.prodSet m V) A).card : ℝ) ≤
          C * A ^ 2 * GaussFlat.Kidx (FiniteProduct.prodSet m V) *
            (Real.log (2 * A) +
              Real.log (Real.log (3 * GaussFlat.Kidx (FiniteProduct.prodSet m V)))) :=
  FiniteProduct.finite_product_bigO PaperA.Classical.mertens2_bigO

/-- **Theorem 1.7(b) with the paper's constant `C = 4600`.**  Needs `Hyp.RS62Theorem5`. -/
alias thm_finite_b_4600 := FiniteProduct.thm_finite_product

/-- **`rem:s6-energy`**, orthogonality: `∑_b |ĥ(b)|⁴ = m E(U)` for every `U`.  Unconditional. -/
alias rem_s6_energy_identity := FiniteProduct.sum_norm_hhat_pow_four

/-- **`rem:s6-energy`**: `E(U) ≤ 430 |U|³ (φ(m)/m) max(1, log log 3K)` for product sets.
Needs `Hyp.RS62Theorem5`. -/
alias rem_s6_energy := FiniteProduct.energy_le

/-- **`rem:s6-energy`**, fourth-moment Markov: `|Spec_{1/A}(U)| ≤ 430 A⁴K max(1, log log 3K)`.
Needs `Hyp.RS62Theorem5`. -/
alias rem_s6_energy_A4 := FiniteProduct.spec_le_A4

/-- **Proposition `prop:s6-coset`**: for `d ∣ m` (squarefree) and `(a, d) = 1`, the coset
`U = {x unit : x ≡ a mod d}` has `K = φ(d)`, `d = K d/φ(d)` and `|Spec_{1/A}(U)| ≥ d` for
`A ≥ 1`.  Unconditional. -/
alias prop_s6_coset := FiniteCoset.prop_s6_coset

/-- **`prop:s6-coset`**: the coset is a CRT product set (same shape as `FiniteProduct.prodSet`).
Unconditional. -/
alias prop_s6_coset_product := FiniteCoset.cosetSet_eq_prod

/-- **`prop:s6-coset`**: `(m/d)ℤ/mℤ ⊂ Spec_1(U)`.  Unconditional. -/
alias prop_s6_coset_spec_one := FiniteCoset.mem_Spec_one_cosetSet

/-- **`prop:s6-coset`**, primorial case, conditional form. -/
alias prop_s6_coset_primorial_of_hyp := FiniteCoset.coset_primorial_asymp

/-- **`prop:s6-coset`**, primorial case (sharpness of (b) in `K`): for `d = ∏_{p<y} p`,
`|Spec_{1/A}(U)| ≥ (e^γ − ε) K log log K` (`K = φ(d)`) for `y ≥ y₀`, every squarefree `m`
divisible by `d` and every `A ≥ 1`.  **Unconditional.** -/
theorem prop_s6_coset_primorial :
    ∀ ε : ℝ, 0 < ε → ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ (m : ℕ) [NeZero m], Squarefree m →
      Shared.primorialBelow y ∣ m → ∀ A : ℝ, 1 ≤ A →
        (eγ - ε) * (Nat.totient (Shared.primorialBelow y) : ℝ) *
            Real.log (Real.log (Nat.totient (Shared.primorialBelow y) : ℝ)) ≤
          ((GaussFlat.Spec (FiniteCoset.cosetSet m (Shared.primorialBelow y) 1) A).card : ℝ) :=
  FiniteCoset.coset_primorial_asymp mertens_third

/-- **Theorem 1.7(c)**: (1) for odd squarefree `m₁ > 1` and `m = m₁m₂` with `m₂` even coprime to
`m₁`, the lifted kernel of the Jacobi symbol has `K = 2` and `|Spec_{1/A₀(m₁)}| ≥ 2φ(m₁)`;
(2) for `d ∣ m` (squarefree), `U = {x unit : x ≡ 1 mod d}` has `K = φ(d)` and
`|Spec_1(U)| ≥ d`.  **Unconditional.**  (The sharpness in `K` for primorial `d` is
`prop_s6_coset_primorial`, also unconditional.) -/
theorem thm_finite_c :
    (∀ (m₁ m₂ : ℕ) [NeZero m₁] [NeZero m₂], Nat.Coprime m₁ m₂ → Squarefree m₁ → Odd m₁ →
      1 < m₁ → Even m₂ →
        GaussFlat.Kidx (GaussFlat.Ulift m₁ m₂) = 2 ∧
        2 * Nat.totient m₁ ≤ (GaussFlat.Spec (GaussFlat.Ulift m₁ m₂) (Construction.A0 m₁)).card) ∧
    (∀ (m d : ℕ) [NeZero m], Squarefree m → d ∣ m →
      GaussFlat.Kidx (FiniteCoset.cosetSet m d 1) = Nat.totient d ∧
        d ≤ (GaussFlat.Spec (FiniteCoset.cosetSet m d 1) 1).card) :=
  ⟨fun _ _ _ _ h hsq hodd h1 hm₂ => ⟨GaussFlat.Kidx_Ulift h hsq hodd h1,
      GaussFlat.card_Spec_Ulift h hsq hodd h1 hm₂ _ le_rfl⟩,
    fun _ _ _ hsq hd => FiniteCoset.thm_finite_c_coset hsq hd⟩

/-- **`rem:s6-rational`**: for fixed `m` and `U`, `|T(b/m)|/|𝒫*_N| → |ĥ(b)|/|U|`.
Unconditional. -/
alias rem_s6_rational_ratio := FiniteCoset.tendsto_ratio_Pres

/-- **`rem:s6-rational`**: `K(𝒫*_N) → φ(m)/|U|`.  Unconditional. -/
alias rem_s6_rational_K := FiniteCoset.tendsto_Kpar_Pres

/-- **`rem:s6-rational`**: eventually
`Spec_{1/((1−ε)A)}(U) ⊂ {b : b/m ∈ 𝒞(𝒫*_N, A)} ⊂ Spec_{1/A}(U)`.  Unconditional. -/
alias rem_s6_rational := FiniteCoset.rational_cusps

/-- **`rem:s6-rational`**, counting corollary.  Unconditional. -/
alias rem_s6_rational_count := FiniteCoset.rational_cusps_count

/-! ## §7 -/

/-- **`lem:remarks-Kone`** (and **`rem:s6-K1`**): for squarefree `m` and `A ≥ 1`,
`Spec_{1/A}((ℤ/m)ˣ) = {b : φ(m/(b,m)) ≤ A}`, its size is `∑_{q∣m, φ(q)≤A} φ(q)`, and this is
`≤ 11A²`.  **Unconditional.** -/
theorem lem_remarks_Kone {m : ℕ} [NeZero m] (hsq : Squarefree m) (A : ℝ) (hA : 1 ≤ A) :
    GaussFlat.Spec (Finset.univ.filter IsUnit : Finset (ZMod m)) A =
        Finset.univ.filter (fun b : ZMod m => (Nat.totient (m / Nat.gcd b.val m) : ℝ) ≤ A) ∧
      (GaussFlat.Spec (Finset.univ.filter IsUnit : Finset (ZMod m)) A).card =
        ∑ q ∈ m.divisors.filter (fun q => (Nat.totient q : ℝ) ≤ A), Nat.totient q ∧
      ((GaussFlat.Spec (Finset.univ.filter IsUnit : Finset (ZMod m)) A).card : ℝ) ≤ 11 * A ^ 2 :=
  ⟨FiniteCoset.Spec_units hsq A (by linarith), FiniteCoset.card_Spec_units hsq A (by linarith),
    FiniteCoset.card_Spec_units_le PaperA.Classical.erdos_sum hsq A hA⟩

/-- Claim D0 (Cauchy–Schwarz/Parseval), finite model (the reduction behind the "conditional
route" of `subsec:remarks-conj`; not a labelled statement): for `∅ ≠ U' ⊂ (ℤ/m)ˣ`,
`|Spec_{1/A}(U')| ≤ A²K Γ_m` and `≤ A²K m/φ(m)`.  Unconditional. -/
alias D0_finite_model := CuspCS.D0_finite_model

/-- Claim D0, prime form: `|X| ≤ A²K (log N/N) ∑_{p∈P} |g(p)|²/|X|`.  Unconditional. -/
alias D0_prime_card_le := CuspCS.D0_prime_card_le

/-- Claim D0, prime form with Rosser–Schoenfeld's bound `π(N) < N/log N (1 + 3/(2 log N))`
([RS62, Thm 1 (3.2)], `Hyp.RS62Theorem1Upper`):
`|X| ≤ (1 + 3/(2 log N)) A²K Γ^{pr}_N`.  Needs `Hyp.RS62Theorem1Upper`. -/
theorem D0_prime_card_le_RS (H_RS1 : Hyp.RS62Theorem1Upper) {N : ℕ} (hN : 1 < N)
    {P : Finset ℕ} (hP : P ⊆ N.primesLE) (hPne : P.Nonempty) {A : ℝ} (hA : 0 < A)
    {X : Finset ℝ} (hc : ∀ x ∈ X, IsCusp P A x) :
    (X.card : ℝ) ≤ (1 + 3 / (2 * Real.log N)) * A ^ 2 * CuspCS.Kpr N P * CuspCS.GammaPr N P X :=
  CuspCS.D0_prime_card_le_RS hN hP hPne hA hc
    (by simpa using H_RS1 (N : ℝ) (by exact_mod_cast hN))

end PaperA.Final

/-! ## Axiom check (every theorem above; expected: `[propext, Classical.choice, Quot.sound]`) -/

#print axioms PaperA.Final.mertens_third
#print axioms PaperA.Final.lem_const_majorant
#print axioms PaperA.Final.mertens_third_inv
#print axioms PaperA.Final.prelim_card_le_of_wellSpaced
#print axioms PaperA.Final.prelim_exists_card_eq_Dmax
#print axioms PaperA.Final.prelim_le_Dmax
#print axioms PaperA.Final.prelim_Dmax_le
#print axioms PaperA.Final.prelim_Dmax_mono
#print axioms PaperA.Final.lem_prelim_ramanujan_iii
#print axioms PaperA.Final.lem_prelim_ramanujan_ii_crt
#print axioms PaperA.Final.lem_prelim_ramanujan_prime
#print axioms PaperA.Final.lem_prelim_ramanujan_iv
#print axioms PaperA.Final.lem_prelim_gauss_jacobi
#print axioms PaperA.Final.lem_prelim_pnt_i_li
#print axioms PaperA.Final.lem_prelim_pnt_ii
#print axioms PaperA.Final.lem_prelim_pnt_iii
#print axioms PaperA.Final.eq_prelim_mertens_of_hyp
#print axioms PaperA.Final.eq_prelim_mertens
#print axioms PaperA.Final.prelim_mertens2
#print axioms PaperA.Final.lem_prelim_landau_of_hyp
#print axioms PaperA.Final.lem_prelim_landau
#print axioms PaperA.Final.lem_prelim_erdos
#print axioms PaperA.Final.lem_Kdep_coset_i
#print axioms PaperA.Final.lem_Kdep_coset_ii
#print axioms PaperA.Final.lem_Kdep_numerics_i
#print axioms PaperA.Final.lem_Kdep_numerics_ii_iii
#print axioms PaperA.Final.lem_Kdep_numerics_minimal
#print axioms PaperA.Final.thm_Kdep
#print axioms PaperA.Final.thm_Kdep_mertens_of_hyp
#print axioms PaperA.Final.thm_Kdep_mertens
#print axioms PaperA.Final.thm_Kdep_eventually
#print axioms PaperA.Final.thm_Kdep_a
#print axioms PaperA.Final.thm_Kdep_a_no_uniform_bound
#print axioms PaperA.Final.thm_Kdep_a_no_uniform_bound_from
#print axioms PaperA.Final.thm_Kdep_b
#print axioms PaperA.Final.thm_Kdep_b_of_ratio
#print axioms PaperA.Final.thm_Kdep_c
#print axioms PaperA.Final.thm_Kdep_c_RaICTS_parts
#print axioms PaperA.Final.thm_Kdep_c_Ra24
#print axioms PaperA.Final.rem_Kdep_measure
#print axioms PaperA.Final.rem_Kdep_measure_family
#print axioms PaperA.Final.rem_Kdep_pigeonhole
#print axioms PaperA.Final.lem_Kdep_gcd_modEq
#print axioms PaperA.Final.lem_Kdep_gcd_coprime
#print axioms PaperA.Final.lem_Kdep_gcd_lt
#print axioms PaperA.Final.lem_Kdep_gcd_lt_K
#print axioms PaperA.Final.prop_corrected
#print axioms PaperA.Final.prop_corrected_asymp
#print axioms PaperA.Final.rem_Kdep_lemma81
#print axioms PaperA.Final.prop_Aone_i
#print axioms PaperA.Final.prop_Aone_ii_of_hyp
#print axioms PaperA.Final.prop_Aone_ii
#print axioms PaperA.Final.rem_Kdep_BT_of_hyp
#print axioms PaperA.Final.rem_Kdep_BT
#print axioms PaperA.Final.eq_const_beta
#print axioms PaperA.Final.lem_const_Ra31
#print axioms PaperA.Final.eq_prelim_xi_eq
#print axioms PaperA.Final.eq_prelim_xi_le
#print axioms PaperA.Final.lem_const_eta_a
#print axioms PaperA.Final.log_three_nineteen_lt
#print axioms PaperA.Final.lem_const_eta_b
#print axioms PaperA.Final.lem_const_eta_c
#print axioms PaperA.Final.lem_const_weights_i
#print axioms PaperA.Final.lem_const_weights_ii
#print axioms PaperA.Final.lem_const_weights_iii
#print axioms PaperA.Final.lem_const_weights_iv
#print axioms PaperA.Final.lem_const_weights_v
#print axioms PaperA.Final.rem_const_Ramare_lemma41
#print axioms PaperA.Final.lem_const_kernel
#print axioms PaperA.Final.const_fact_F
#print axioms PaperA.Final.const_fact_C
#print axioms PaperA.Final.lem_const_dyadic
#print axioms PaperA.Final.large_sieve_dual_of_hyp
#print axioms PaperA.Final.large_sieve_of_hyp
#print axioms PaperA.Final.large_sieve_dual
#print axioms PaperA.Final.large_sieve
#print axioms PaperA.Final.prop_const_explicit_of_hyp
#print axioms PaperA.Final.prop_const_explicit
#print axioms PaperA.Final.prop_const_asymp_of_hyp
#print axioms PaperA.Final.prop_const_asymp
#print axioms PaperA.Final.thm_constant_R_of_hyp
#print axioms PaperA.Final.thm_constant_R
#print axioms PaperA.Final.thm_constant_s_of_hyp
#print axioms PaperA.Final.thm_constant_s
#print axioms PaperA.Final.thm_constant_dual_of_hyp
#print axioms PaperA.Final.thm_constant_dual
#print axioms PaperA.Final.cor_cuspconst_of_hyp
#print axioms PaperA.Final.cor_cuspconst
#print axioms PaperA.Final.cor_cuspconst_one_over_N_of_hyp
#print axioms PaperA.Final.cor_cuspconst_one_over_N
#print axioms PaperA.Final.rem_const_range_of_hyp
#print axioms PaperA.Final.rem_const_range
#print axioms PaperA.Final.rem_const_farey
#print axioms PaperA.Final.rem_const_farey_best_constant_of_hyp
#print axioms PaperA.Final.rem_const_farey_best_constant
#print axioms PaperA.Final.lem_s5_crt_two
#print axioms PaperA.Final.lem_s5_crt_primitive
#print axioms PaperA.Final.lem_s5_crt_hhat
#print axioms PaperA.Final.lem_s5_padding_i
#print axioms PaperA.Final.lem_s5_padding_ii
#print axioms PaperA.Final.lem_s5_primitive
#print axioms PaperA.Final.lem_s5_primitive_jacobi
#print axioms PaperA.Final.units_subset_Spec_Ujac
#print axioms PaperA.Final.prop_s5_finite_model_i
#print axioms PaperA.Final.prop_s5_finite_model_ii
#print axioms PaperA.Final.prop_s5_finite_model_iii
#print axioms PaperA.Final.rem_s5_exact
#print axioms PaperA.Final.eq_s5_key
#print axioms PaperA.Final.prop_s5_everyA_ratio
#print axioms PaperA.Final.prop_s5_everyA_of_hyp
#print axioms PaperA.Final.prop_s5_everyA
#print axioms PaperA.Final.lem_s5_SW
#print axioms PaperA.Final.thm_construction_fixed
#print axioms PaperA.Final.thm_construction_i
#print axioms PaperA.Final.thm_construction_ii_iii
#print axioms PaperA.Final.thm_construction_ratio
#print axioms PaperA.Final.primorial_eq_two_mul_Qy
#print axioms PaperA.Final.log_Qy_ge
#print axioms PaperA.Final.Qy_pow_three_le_totient_pow_five
#print axioms PaperA.Final.log_A0_Qy_ge
#print axioms PaperA.Final.loglog_A0_Qy_div_log
#print axioms PaperA.Final.thm_construction_Qy_loglog_of_hyp
#print axioms PaperA.Final.thm_construction_Qy_loglog
#print axioms PaperA.Final.thm_construction_Qy_of_hyp
#print axioms PaperA.Final.thm_construction_Qy
#print axioms PaperA.Final.thm_construction_f_lower_bound_of_hyp
#print axioms PaperA.Final.thm_construction_f_lower_bound
#print axioms PaperA.Final.cor_s5_monotone_of_hyp
#print axioms PaperA.Final.cor_s5_monotone
#print axioms PaperA.Final.rem_s5_range
#print axioms PaperA.Final.rem_s5_range_prime
#print axioms PaperA.Final.lem_s6_Phi_basic
#print axioms PaperA.Final.lem_s6_Phi_asymp_of_hyp
#print axioms PaperA.Final.lem_s6_Phi_asymp
#print axioms PaperA.Final.lem_s6_Phi_explicit
#print axioms PaperA.Final.lem_s6_Phi_ratio_of_hyp
#print axioms PaperA.Final.lem_s6_Phi_ratio
#print axioms PaperA.Final.lem_s6_charsum
#print axioms PaperA.Final.thm_finite_a_witness
#print axioms PaperA.Final.thm_finite_a
#print axioms PaperA.Final.thm_finite_a_full_of_hyp
#print axioms PaperA.Final.thm_finite_a_full
#print axioms PaperA.Final.rem_s6_index2
#print axioms PaperA.Final.rem_s6_index2_asymp_of_hyp
#print axioms PaperA.Final.rem_s6_index2_asymp
#print axioms PaperA.Final.s6_product_card_K
#print axioms PaperA.Final.s6_sum_inv_p_mul_pred_lt
#print axioms PaperA.Final.lem_s6_local_i
#print axioms PaperA.Final.lem_s6_local_ii
#print axioms PaperA.Final.lem_s6_local_iii
#print axioms PaperA.Final.lem_s6_local_iv
#print axioms PaperA.Final.lem_s6_mertens
#print axioms PaperA.Final.lem_moment_steps12
#print axioms PaperA.Final.lem_moment_step3
#print axioms PaperA.Final.lem_moment
#print axioms PaperA.Final.lem_moment_430
#print axioms PaperA.Final.thm_finite_b
#print axioms PaperA.Final.thm_finite_b_4600
#print axioms PaperA.Final.rem_s6_energy_identity
#print axioms PaperA.Final.rem_s6_energy
#print axioms PaperA.Final.rem_s6_energy_A4
#print axioms PaperA.Final.prop_s6_coset
#print axioms PaperA.Final.prop_s6_coset_product
#print axioms PaperA.Final.prop_s6_coset_spec_one
#print axioms PaperA.Final.prop_s6_coset_primorial_of_hyp
#print axioms PaperA.Final.prop_s6_coset_primorial
#print axioms PaperA.Final.thm_finite_c
#print axioms PaperA.Final.rem_s6_rational_ratio
#print axioms PaperA.Final.rem_s6_rational_K
#print axioms PaperA.Final.rem_s6_rational
#print axioms PaperA.Final.rem_s6_rational_count
#print axioms PaperA.Final.lem_remarks_Kone
#print axioms PaperA.Final.D0_finite_model
#print axioms PaperA.Final.D0_prime_card_le
#print axioms PaperA.Final.D0_prime_card_le_RS
