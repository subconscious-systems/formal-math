import PaperA.Basic

/-!
# Paper A — hypotheses for deep classical inputs, shared definitions, module interfaces

This file contains **no axioms and no unproved steps**.  It has four parts.

1. **Literature hypotheses** (namespace `PaperA.Hyp`).  Each is a `Prop` that records a
   published theorem that is *not* proved in this library.  A theorem that needs one takes it as
   an explicit argument named `H_...`, e.g. `(H_SW : PaperA.Hyp.SiegelWalfisz)`.  Each docstring
   quotes the published statement and its reference, and explains why the `Prop` is no stronger
   than the literature and is not vacuous.
2. **Shared definitions** (namespace `PaperA.Shared`): arithmetic objects needed to state the
   interfaces between modules written in parallel (`P(z₀)`, `V(z₀)`, `H(z)`, `G_d(y; z₀)`).
3. **Interface statements** (namespace `PaperA.Interface`).  These are *not* literature
   hypotheses.  Each one is a statement that one module (named in its docstring) will **prove**,
   and that other modules may take as an argument `H_<Module>_<fact>` until the integrator
   plugs in the proof.  See `lean/PLAN.md`.
4. **Proved elementary consequences** of the hypotheses (namespace `PaperA.Hyp`).

## Part 1 at a glance

| `Prop` | content | reference | status / needed for |
|---|---|---|---|
| `SiegelWalfisz` | `π(x;q,a) = li(x)/φ(q) + O_{B,A}(x/(log x)^A)`, `q ≤ (log x)^B` | Walfisz 1936; [Da00, Ch. 22]; paper `lem:prelim-pnt`(iii) | hypothesis: `prop:Aone`(ii); `thm:construction` (uniform in `m₁`); `rem:const-farey` |
| `BrunTitchmarshMV` | `π(x+y;q,a) − π(x;q,a) < 2y/(φ(q) log(y/q))` | [MV73, Thm 2]; `lem:prelim-pnt`(iv) | hypothesis: `rem:Kdep-BT` only |
| `MertensThird` | `∏_{p≤x} p/(p−1) ~ e^γ log x` | Mertens 1874; Hardy–Wright Thm 429 | **proved** (`Mertens3.mertensThird`); discharged in `Final.lean` |
| `RamareThm24Explicit` | Ramaré's large sieve, constant `19` for `N ≥ 10⁴` | [Ra26, Thm 2.4] | hypothesis: `prop:corrected`, `rem:Kdep-lemma81` |
| `RamareThm24Asymptotic` | same with `4e^γ + o(1)` | [Ra26, Thm 2.4] | hypothesis: `prop:corrected` (asymptotic part) |
| `Ramare24Thm11` | Ramaré's earlier large sieve, constant `280` for `N ≥ 1000` | [Ra24, Thm 1.1] | hypothesis: the `[Ra24]` paragraph of `thm:Kdep`(c) only |
| `SelbergMajorant` | majorant of `1_{[0,N]}` with `ψ̂` supported in `[−δ,δ]`, `ψ̂(0) = N + δ⁻¹` | Selberg; [Va85]; [Ra26, Lemma 6.1]; [Ra24, Lemma 3.3] | **proved** (`SelbergMajorant.selbergMajorant`); discharged in `Final.lean` |
| `RS62Theorem5` | `∑_{p≤x} 1/p = log log x + B ± 1/(2 log² x)` | [RS62, Thm 5] | hypothesis: `lem:s6-mertens`, explicit `430`, `4600` only |
| `RS62Theorem1Upper` | `π(x) < x/log x · (1 + 3/(2 log x))` (`x > 1`) | [RS62, Thm 1, (3.2)] | hypothesis: `Final.D0_prime_card_le_RS` only (not a paper label) |
| `RS62Theorem9` | `θ(x) < 1.01624 x` (`x > 0`) | [RS62, Thm 9] | **unused** (kept for reference) |
| `RS62Theorem4Lower` | `x(1 − 1/log x) < θ(x)` (`x ≥ 41`) | [RS62, Thm 4, (3.16)] | **unused** (kept for reference) |

PNT and PNT in arithmetic progressions for a **fixed** modulus are **not** hypotheses: they are
in Mathlib (`Nat.isEquivalent_primeCounting`, `Nat.tendsto_card_prime_modEq_mul_log_div_atTop`,
`Chebyshev.tendsto_theta_div_atTop`).  The old hypothesis `H_PNT_AP` of `Counterexample.lean`
is discharged from Mathlib in `Kdep2.lean`.

Mertens' first and second theorems, explicit Chebyshev bounds, the Erdős–Bateman count, the
van Lint–Richert inequality, Ramaré's Lemma 3.1 (the expansion of the sieve weights), the
Fejér/Poisson step and all of the paper's own lemmas are elementary and are to be **proved**
(see `PLAN.md`); they are not hypotheses.

## References
* [Da00] H. Davenport, *Multiplicative Number Theory*, 3rd ed., GTM 74, Springer 2000.
* [MV73] H. L. Montgomery, R. C. Vaughan, *The large sieve*, Mathematika 20 (1973), 119–134.
* [RS62] J. B. Rosser, L. Schoenfeld, *Approximate formulas for some functions of prime numbers*,
  Illinois J. Math. 6 (1962), 64–94.
* [Ra24] O. Ramaré, *Notes on restriction theory in the primes*, Israel J. Math. 261 (2024).
* [Ra26] O. Ramaré, *Cusps of primes in dense subsequences — bypassing the W-trick*,
  Anal. Math. 52 (2026), no. 3, 1175–1219 (published version; text in
  `paper/sources/ramare_AnalMath2026_published.txt`).
* [Va85] J. D. Vaaler, *Some extremal functions in Fourier analysis*, Bull. AMS 12 (1985).
* [Ra24] O. Ramaré, *Notes on restriction theory in the primes*, Israel J. Math. 261 (2024),
  717–738; arXiv:2109.10180 (statement of Thm 1.1 read from arXiv v2, p. 2).
-/

namespace PaperA

open Filter Topology
open scoped FourierTransform

noncomputable section

/-! ## Part 1. Literature hypotheses -/

namespace Hyp

/-- `π(x; q, a)`: the number of primes `p ≤ x` with `p ≡ a (mod q)`.  This is literally the
filter used by Mathlib's `Nat.isEquivalent_card_prime_modEq` (primes in `Ioc 0 ⌊x⌋₊`).  The
congruence is `Nat.ModEq`, so the modulus `q = 1` is *not* degenerate (every `p ≡ a [MOD 1]`),
unlike `p % 1 = 1`, which is always false. -/
def primeCountAP (x : ℝ) (q a : ℕ) : ℕ :=
  ((Finset.Ioc 0 ⌊x⌋₊).filter (fun p => p.Prime ∧ p ≡ a [MOD q])).card

/-- The logarithmic integral `li(x) = ∫_2^x dt / log t` (paper, `subsec:prelim-notation`). -/
def li (x : ℝ) : ℝ := ∫ t in (2 : ℝ)..x, 1 / Real.log t

/-- **Siegel–Walfisz theorem** (Walfisz 1936).

Published statement, in the form of the paper's `lem:prelim-pnt`(iii) (which is
[Da00, Ch. 22, eq. (4)] for `ψ(x; q, a)`, converted by partial summation):
*for every `B > 0` there is `c = c(B) > 0` such that
`π(x; q, a) = li(x)/φ(q) + O_B(x exp(−c √(log x)))` uniformly for `x ≥ 3`,
`1 ≤ q ≤ (log x)^B` and `(a, q) = 1`.*

The `Prop` below asks, for every `B > 0` and every `A`, for a constant `C = C(B, A)` with
`|π(x; q, a) − li(x)/φ(q)| ≤ C x / (log x)^A` in the same range.  Since
`exp(−c √(log x)) ≤ C(A, c) (log x)^{−A}` for `x ≥ 3`, the published theorem implies this `Prop`,
so it is **no stronger than the literature**.  It is all that the paper uses (`prop:Aone`(ii)
and `thm:construction` only need a saving of a fixed power of `log N`).

Non-vacuity: the range contains `q = 1` (then `(a, 1) = 1` and `π(x; 1, a) = π(x)`, so the
statement is the prime number theorem with a power-of-log error term), and all `x ≥ 3`;
the congruence is `Nat.ModEq`, so no modulus is degenerate. -/
def SiegelWalfisz : Prop :=
  ∀ B A : ℝ, 0 < B → ∃ C : ℝ, ∀ x : ℝ, 3 ≤ x → ∀ q a : ℕ, 1 ≤ q →
    (q : ℝ) ≤ Real.log x ^ B → Nat.Coprime a q →
      |(primeCountAP x q a : ℝ) - li x / (Nat.totient q : ℝ)| ≤ C * x / Real.log x ^ A

/-- **Brun–Titchmarsh inequality, Montgomery–Vaughan form** ([MV73, Theorem 2]; the paper's
`lem:prelim-pnt`(iv)).

Published statement: *let `x` and `y` be positive real numbers and let `q` and `a` be relatively
prime positive integers.  Then `π(x + y; q, a) − π(x; q, a) < 2y / (φ(q) log(y/q))`, provided
only that `y > q`.*

The `Prop` is a verbatim transcription (with `π(x; q, a)` = `primeCountAP x q a`, which counts
the primes `p ≤ x`; the difference counts the primes in `(x, x + y]`).  For `q < y` we have
`log(y/q) > 0`, so the right-hand side is a positive real number and the statement is not
vacuous.  Used only for `rem:Kdep-BT`. -/
def BrunTitchmarshMV : Prop :=
  ∀ (x y : ℝ) (q a : ℕ), 0 < x → 0 < y → 0 < q → 0 < a → Nat.Coprime q a → (q : ℝ) < y →
    (primeCountAP (x + y) q a : ℝ) - (primeCountAP x q a : ℝ) <
      2 * y / ((Nat.totient q : ℝ) * Real.log (y / q))

/-- **Mertens' third theorem** (F. Mertens, J. Reine Angew. Math. 78 (1874), 46–62;
Hardy–Wright, *An Introduction to the Theory of Numbers*, Theorem 429).

Published statement: `∏_{p ≤ x} (1 − 1/p) ~ e^{−γ} / log x` as `x → ∞`, i.e.
`(∏_{p ≤ x} p/(p − 1)) / log x → e^γ`.

The `Prop` is exactly this limit (`γ = Real.eulerMascheroniConstant`).  It is the asymptotic
(ratio) form, which is *weaker* than the form `∏_{p≤x} p/(p−1) = e^γ log x + O(1)` quoted as
`eq:prelim-mertens` in the paper.  The `O(1)` form is derived from this `Prop` together with
elementary estimates in `Classical.lean` (interface `PaperA.Interface.Mertens3BigO`).  The only
non-elementary content kept here is that the constant is `e^γ`.

**Now proved**: `PaperA.Mertens3.mertensThird : Hyp.MertensThird` (`Mertens3.lean`, from
Mathlib's Euler product and the pole of `ζ` at `1`); `Final.lean` discharges every
`H_Mertens` argument with it. -/
def MertensThird : Prop :=
  Tendsto (fun x : ℝ => (∏ p ∈ Nat.primesLE ⌊x⌋₊, ((p : ℝ) / ((p : ℝ) - 1))) / Real.log x)
    atTop (𝓝 (Real.exp Real.eulerMascheroniConstant))

/-- **Ramaré's large sieve for primes with few points, explicit part** ([Ra26, Theorem 2.4],
published version, Anal. Math. 52 (2026), p. 1186).

Published statement (verbatim, our typography): *Let `X` be a `δ`-well spaced subset of `ℝ/ℤ`
and `N ≥ 1`.  Let `(u_p)_{p≤N}` be a sequence of complex numbers.  We have
`∑_{x∈X} |∑_{p≤N} u_p e(xp)|² ≤ (4e^γ + o(1)) (N + δ⁻¹)/log N · log(2|X|) ∑_{p≤N} |u_p|²`,
where `o(1)` is a function that goes to `0` when `N` and `|X|` go to infinity.  The factor
`(4e^γ + o(1))` is at least as large as `1/2 + o(1)`, and, when `N ≥ 10⁴`, it is at most `19`.*

This `Prop` is the explicit part: for `N ≥ 10⁴` the factor is at most `19`.  Points of `ℝ/ℤ` are
represented by reals; `PaperA.WellSpaced δ X` (with `δ > 0`) forces distinct points of `X` to be
distinct modulo `1`, so `X` is a genuine `δ`-well spaced subset of `ℝ/ℤ` of cardinality
`X.card`.  Used for `prop:corrected`; the paper (and this library) does **not** re-verify
Ramaré's proof.

Non-vacuity and range of content (hypothesis audit): for `10⁴ ≤ N ≤ 3.6·10⁴¹` the inequality
follows without Ramaré's argument, from Cauchy–Schwarz and `π(N) < 1.25506 N/log N` (RS62 (3.6))
when `|X| ≤ 76`, and from the large sieve with constant `N + δ⁻¹` when `|X| ≥ 77` (a Lean check of
the large-sieve part for `10⁴ ≤ N ≤ 2¹⁹` was done in the audit's scratch files).  Ramaré's printed
proof of his Theorem 6.2 needs `z₀ ≤ z = N^{1/4}/10` and so only covers `N ≳ 10¹⁰`; the
hypothesis has independent content only for very large `N`.  It cannot be refuted by any
computation. -/
def RamareThm24Explicit : Prop :=
  ∀ N δ : ℝ, 10 ^ 4 ≤ N → 0 < δ → ∀ X : Finset ℝ, WellSpaced δ X → ∀ u : ℕ → ℂ,
    ∑ x ∈ X, ‖∑ p ∈ Nat.primesLE ⌊N⌋₊, u p * eC (x * p)‖ ^ 2 ≤
      19 * ((N + δ⁻¹) / Real.log N) * Real.log (2 * X.card) *
        ∑ p ∈ Nat.primesLE ⌊N⌋₊, ‖u p‖ ^ 2

/-- **Ramaré's large sieve for primes with few points, asymptotic part** ([Ra26, Theorem 2.4];
statement quoted in the docstring of `RamareThm24Explicit`).

The factor `4e^γ + o(1)`, where `o(1)` goes to `0` when `N` and `|X|` go to infinity: for every
`η > 0` there are `N₁, R₁` such that the factor is at most `4e^γ + η` whenever `N ≥ N₁` and
`|X| ≥ R₁`, uniformly in `δ`, `X` and `(u_p)`.  This is the reading used in the paper's proof of
`prop:corrected`.  The extra hypothesis `1 ≤ N` (from "`N ≥ 1`") only weakens the `Prop`.

Why `|X| → ∞` (rather than Ramaré's `y = ‖f‖₁²/‖f‖₂² → ∞` in the dual form) suffices: for
bounded `y ≤ Y` the explicit constant `19` gives `19 log(2y) ≤ (4e^γ + η) log(2|X|)` once
`|X| ≥ R₁(Y)`, because `log(2y)/log(2|X|) → 0`; for `y ≥ Y` one uses the `y → ∞` constant.  So
the `Prop` follows from both parts of [Ra26, Thm 6.2] and duality. -/
def RamareThm24Asymptotic : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N₁ R₁ : ℝ, ∀ N δ : ℝ, N₁ ≤ N → 1 ≤ N → 0 < δ →
    ∀ X : Finset ℝ, WellSpaced δ X → R₁ ≤ X.card → ∀ u : ℕ → ℂ,
      ∑ x ∈ X, ‖∑ p ∈ Nat.primesLE ⌊N⌋₊, u p * eC (x * p)‖ ^ 2 ≤
        (4 * Real.exp Real.eulerMascheroniConstant + η) * ((N + δ⁻¹) / Real.log N) *
          Real.log (2 * X.card) * ∑ p ∈ Nat.primesLE ⌊N⌋₊, ‖u p‖ ^ 2

/-- **Ramaré's large sieve for primes with few points, 2024 version** ([Ra24, Theorem 1.1]).

Published statement (read from arXiv:2109.10180v2, p. 2; our typography): *Let `X` be a `δ`-well
spaced subset of `ℝ/ℤ` and `N ≥ 1000`.  Let `(φ_p)_{p≤N}` be a sequence of complex numbers.  We
have `∑_{x∈X} |∑_{p≤N} φ_p e(xp)|² ≤ 280 (N + δ⁻¹)/log N · log(2|X|) ∑_{p≤N} |φ_p|²`.*

The `Prop` is a verbatim transcription in the shape of `RamareThm24Explicit` (constant `280`,
range `N ≥ 1000`), so it is no stronger than the published theorem.  (In the extracted text of
the PDF the letter `N` before "`≥ 1000`" is lost; `N` is the only free parameter there.)  For
`X = ∅` both sides are `0`; for `N ≥ 10⁴` it is implied by `RamareThm24Explicit` since
`19 ≤ 280`.  Used only for the `[Ra24]` paragraph of `thm:Kdep`(c)
(`Final.thm_Kdep_c_Ra24`). -/
def Ramare24Thm11 : Prop :=
  ∀ N δ : ℝ, 1000 ≤ N → 0 < δ → ∀ X : Finset ℝ, WellSpaced δ X → ∀ u : ℕ → ℂ,
    ∑ x ∈ X, ‖∑ p ∈ Nat.primesLE ⌊N⌋₊, u p * eC (x * p)‖ ^ 2 ≤
      280 * ((N + δ⁻¹) / Real.log N) * Real.log (2 * X.card) *
        ∑ p ∈ Nat.primesLE ⌊N⌋₊, ‖u p‖ ^ 2

/-- **Selberg's majorant of an interval** (A. Selberg, see Ramaré's reference "[36, Section 20]";
[Ra24, Lemma 3.3]; [Va85]; quoted as [Ra26, Lemma 6.1] and as the paper's `lem:const-majorant`).

Published statement [Ra26, Lemma 6.1] (verbatim, our typography): *Let `M ∈ ℝ`, and `N` and `δ`
be positive real numbers.  There exists a smooth function `ψ` on `ℝ` such that: the function
`ψ` is nonnegative; when `t ∈ [M, M + N]`, we have `ψ(t) ≥ 1`; `ψ(0) = N + δ⁻¹`; when `|α| > δ`,
we have `ψ̂(α) = 0`; we have `ψ(t) = O_{M,N,δ}(1/(1 + |t|²))`.*  (The printed `ψ(0)` is used as
`ψ̂(0) = ∫ ψ` in Ramaré's proof of his Theorem 6.2; the paper normalises it that way.)

The `Prop` takes `M = 0` and weakens "smooth" to "continuous".  The Fourier transform is
Mathlib's `𝓕 f α = ∫ e(−tα) f(t) dt` (`Real.fourier_real_eq`), the paper's `ψ̂(α)`.  The decay is
written `ψ t ≤ C/(1 + t²)` (equivalent to the `O`-bound since `ψ ≥ 0`), and integrability (a
consequence of continuity and decay) is listed explicitly.  The `Prop` asks for `∫ ψ = N + δ⁻¹`;
the lemma as printed in [Ra26, Lemma 6.1] says `ψ(0) = N + δ⁻¹`, a misprint for `ψ̂(0)` (that is
how it is used in Ramaré's proof).  So the `Prop` is no stronger than Selberg's theorem
([Va85]; Montgomery's large sieve survey; restated e.g. in Kelly, arXiv:1401.0904, §1):
*there is `C ≥ 1_{[0,N]}` with `Ĉ(ξ) = 0` for `|ξ| > δ` and `∫ C = N + δ⁻¹`.*

**Now proved**: `PaperA.SelbergMajorant.selbergMajorant : Hyp.SelbergMajorant`
(`SelbergMajorant.lean`: Beurling's function, Fejér kernel, Poisson summation and Fourier
inversion from Mathlib; `ψ(t) = ½[B(δt) + B(δ(N − t))]`).  `Final.lean` discharges every
`H_Selberg` argument with it.  The Poisson summation step that turns `ψ` into the periodic kernel
`Ψ` (`lem:const-kernel`) is in Mathlib (`Real.tsum_eq_tsum_fourier_of_rpow_decay`) and is proved
in `ConstantMain.lean`. -/
def SelbergMajorant : Prop :=
  ∀ N δ : ℝ, 0 < N → 0 < δ → ∃ ψ : ℝ → ℝ,
    Continuous ψ ∧ (∀ t, 0 ≤ ψ t) ∧ (∀ t ∈ Set.Icc (0 : ℝ) N, 1 ≤ ψ t) ∧
    (∃ C : ℝ, ∀ t, ψ t ≤ C / (1 + t ^ 2)) ∧ MeasureTheory.Integrable ψ ∧
    ∫ t, ψ t = N + δ⁻¹ ∧
    ∀ α : ℝ, δ < |α| → 𝓕 (fun t : ℝ => (ψ t : ℂ)) α = 0

/-- **Rosser–Schoenfeld, Theorem 5** ([RS62, Theorem 5]).

Published statement: *`log log x + B − 1/(2 log² x) < ∑_{p≤x} 1/p` for every `x > 1`, and
`∑_{p≤x} 1/p < log log x + B + 1/(2 log² x)` for every `x ≥ 286`, where
`B = γ + ∑_p (log(1 − 1/p) + 1/p) = 0.2614972128…` is Mertens' constant.*  (Wording
cross-checked against the quotations in C. Axler, arXiv:1703.08032, §5, and arXiv:2203.05917,
(6.3); the original was not available offline.)

The `Prop` replaces the specific constant `B` by "some `B ≤ 0.2615`", which is implied by the
published statement since `B = 0.26149…`; so it is **no stronger**.  The paper's
`eq:s6-RS` quotes the upper bound with `1/log² x` for all `x > 1`; it is only used at
`x ≥ 4096 ≥ 286`, where the published `1/(2 log² x)` form is stronger.  Sanity check: both
inequalities were verified numerically (with `B = 0.2614972128`) at all primes up to `10⁷`; the
lower bound was also checked at the left limits `x → p⁻`, where it is tightest, and the upper
bound fails on `[283, 286)`, so the threshold `286` is sharp. -/
def RS62Theorem5 : Prop :=
  ∃ B : ℝ, B ≤ 0.2615 ∧
    (∀ x : ℝ, 1 < x →
      Real.log (Real.log x) + B - 1 / (2 * Real.log x ^ 2) <
        ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p) ∧
    (∀ x : ℝ, 286 ≤ x →
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p <
        Real.log (Real.log x) + B + 1 / (2 * Real.log x ^ 2))

/-- **Rosser–Schoenfeld, Theorem 1, upper bound (3.2)** ([RS62, Theorem 1]).

Published statement: *`π(x) < x/log x · (1 + 3/(2 log x))` for `1 < x`.*  Verbatim
transcription (`π(x) = Nat.primeCounting ⌊x⌋₊`).  Sanity check: it holds at every prime up to
`10⁷` (minimum ratio RHS/LHS `1.49`, at `x = 113`).  Used only for the prime form of claim D0
(`Final.D0_prime_card_le_RS`), which is not a labelled statement of the paper. -/
def RS62Theorem1Upper : Prop :=
  ∀ x : ℝ, 1 < x → (Nat.primeCounting ⌊x⌋₊ : ℝ) < x / Real.log x * (1 + 3 / (2 * Real.log x))

/-- **Rosser–Schoenfeld, Theorem 9** ([RS62, Theorem 9]; quoted in the paper's
`subsec:prelim-primes`).  **Unused** by every module (kept for reference).

Published statement: *`θ(x) < 1.01624 x` for `x > 0`*, where `θ(x) = ∑_{p≤x} log p`
(`Chebyshev.theta`).  Verbatim transcription.  Sanity check: numerically `θ(x)/x < 1` for all
`x ≤ 10⁷` (maximum `0.99981`, at `x = 7105253`); the constant `1.01624` comes from Rosser and
Schoenfeld's analytic argument for large `x`. -/
def RS62Theorem9 : Prop :=
  ∀ x : ℝ, 0 < x → Chebyshev.theta x < 1.01624 * x

/-- **Rosser–Schoenfeld, Theorem 4, lower bound (3.16)** ([RS62, Theorem 4]; quoted in the
paper's `ssec:s6-product`).  **Unused** by every module (kept for reference; the proof of
`lem:moment` in `FiniteProduct.lean` does not need it).

Published statement: *`x (1 − 1/log x) < θ(x)` for `x ≥ 41`.*  Verbatim transcription.
(Equation number as usually cited; the original was not available offline.  Sanity check:
verified numerically for all `41 ≤ x ≤ 10⁷`, including the left limits at primes.) -/
def RS62Theorem4Lower : Prop :=
  ∀ x : ℝ, 41 ≤ x → x * (1 - 1 / Real.log x) < Chebyshev.theta x

end Hyp

/-! ## Part 2. Shared definitions (no mathematical content; used to state interfaces) -/

namespace Shared

/-- `P(z₀) = ∏_{p < z₀} p` for real `z₀` (the paper's `\primorial{z₀}`, Ramaré's `P(z₀)`).
For a natural number `p`, `p < ⌈z₀⌉₊ ↔ (p : ℝ) < z₀` (`Nat.lt_ceil`). -/
def primorialBelow (z0 : ℝ) : ℕ :=
  ∏ p ∈ (Finset.range ⌈z0⌉₊).filter Nat.Prime, p

/-- `V(z₀) = ∏_{p < z₀} (1 − 1/p) = φ(P(z₀))/P(z₀)`. -/
def Vmert (z0 : ℝ) : ℝ :=
  ∏ p ∈ (Finset.range ⌈z0⌉₊).filter Nat.Prime, (1 - 1 / (p : ℝ))

/-- `H(z) = ∑_{1 ≤ m ≤ z} 1/m`. -/
def Hharm (z : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 ⌊z⌋₊, (1 : ℝ) / m

/-- `G_d(y; z₀) = ∑_{ℓ ≤ y, (ℓ, d P(z₀)) = 1} μ²(ℓ)/φ(ℓ)` (`eq:const-Gd`; Ramaré's (3.2) with
`τ = 1`).  `G(z; z₀) = Gsv 1 z z₀`. -/
def Gsv (d : ℕ) (y z0 : ℝ) : ℝ :=
  ∑ ℓ ∈ (Finset.Icc 1 ⌊y⌋₊).filter
      (fun ℓ => Squarefree ℓ ∧ Nat.Coprime ℓ (d * primorialBelow z0)),
    (1 : ℝ) / Nat.totient ℓ

end Shared

/-! ## Part 3. Interface statements (to be PROVED by the module named in each docstring) -/

namespace Interface

/-- *Provided by `Classical.lean`* (`PaperA.Classical.mertens1_bigO`).
Mertens' first theorem: `∑_{p≤x} log p / p = log x + O(1)` for `x ≥ 1`. -/
def Mertens1BigO : Prop :=
  ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
    |∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log p / p - Real.log x| ≤ C

/-- *Provided by `Classical.lean`* (`PaperA.Classical.mertens2_bigO`).
Mertens' second theorem with bounded error: `∑_{p≤x} 1/p = log log x + O(1)` for `x ≥ 2`. -/
def Mertens2BigO : Prop :=
  ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    |∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p - Real.log (Real.log x)| ≤ C

/-- *Provided by `Classical.lean` from `Hyp.MertensThird`*
(`PaperA.Classical.mertens3_bigO : Hyp.MertensThird → Interface.Mertens3BigO`).
The paper's `eq:prelim-mertens`: `∏_{p≤x} p/(p−1) = e^γ log x + O(1)` for `x ≥ 2`. -/
def Mertens3BigO : Prop :=
  ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    |∏ p ∈ Nat.primesLE ⌊x⌋₊, ((p : ℝ) / ((p : ℝ) - 1)) -
      Real.exp Real.eulerMascheroniConstant * Real.log x| ≤ C

/-- *Provided by `Classical.lean`* (`PaperA.Classical.theta_lower_linear`).
Chebyshev's lower bound `θ(x) ≥ c x` for `x ≥ 2`, some `c > 0`. -/
def ThetaLowerLinear : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 2 ≤ x → c * x ≤ Chebyshev.theta x

/-- *Provided by `Classical.lean`* (`PaperA.Classical.prod_le_log`).
`∏_{p≤Y} p/(p−1) ≤ c log Y` for `Y ≥ 2`, some constant `c`. -/
def ProdLeLog : Prop :=
  ∃ c : ℝ, ∀ Y : ℝ, 2 ≤ Y →
    ∏ p ∈ Nat.primesLE ⌊Y⌋₊, ((p : ℝ) / ((p : ℝ) - 1)) ≤ c * Real.log Y

/-- *Provided by `Classical.lean`* (`PaperA.Classical.erdos_count`).
`lem:prelim-erdos`: `#{n ≥ 1 : φ(n) ≤ X} ≤ 11 X` for `X > 0`, stated for every finite set of
such `n`. -/
def ErdosCount : Prop :=
  ∀ X : ℝ, 0 < X → ∀ S : Finset ℕ, (∀ n ∈ S, 1 ≤ n ∧ (Nat.totient n : ℝ) ≤ X) →
    (S.card : ℝ) ≤ 11 * X

/-- *Provided by `Classical.lean`* (`PaperA.Classical.erdos_sum`).
`lem:prelim-erdos`: `∑_{n : φ(n) ≤ X} φ(n) ≤ 11 X²` (hence also `F(X) ≤ 11 X²`), stated for every
finite set of such `n`. -/
def ErdosSum : Prop :=
  ∀ X : ℝ, 0 < X → ∀ S : Finset ℕ, (∀ n ∈ S, 1 ≤ n ∧ (Nat.totient n : ℝ) ≤ X) →
    ∑ n ∈ S, (Nat.totient n : ℝ) ≤ 11 * X ^ 2

/-- *Provided by `Classical.lean`* (`PaperA.Classical.vanLint_richert`).
`lem:const-weights`(v), first inequality (van Lint–Richert): `G(z; z₀) ≥ V(z₀) H(z)`. -/
def VanLintRichert : Prop :=
  ∀ z z0 : ℝ, 2 ≤ z0 → 1 ≤ z → Shared.Vmert z0 * Shared.Hharm z ≤ Shared.Gsv 1 z z0

/-- *Provided by `Classical.lean` from `Hyp.MertensThird`*
(`PaperA.Classical.landau_ratio : Hyp.MertensThird → Interface.LandauRatio`).
`lem:prelim-landau`, first claim: `n/φ(n) ≤ (e^γ + o(1)) log log n`. -/
def LandauRatio : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
    (n : ℝ) / Nat.totient n ≤ (Real.exp Real.eulerMascheroniConstant + ε) * Real.log (Real.log n)

/-- *Provided by `Classical.lean` from `Hyp.MertensThird`*
(`PaperA.Classical.landau_bound : Hyp.MertensThird → Interface.LandauBound`).
`lem:prelim-landau`, second claim: if `φ(n) ≤ x` then `n ≤ (e^γ + o(1)) x log log x`, with
`o(1) → 0` as `x → ∞` uniformly in `n`. -/
def LandauBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ n : ℕ, 0 < n → (Nat.totient n : ℝ) ≤ x →
    (n : ℝ) ≤ (Real.exp Real.eulerMascheroniConstant + ε) * x * Real.log (Real.log x)

/-- *Provided by `ConstantSieve.lean`*
(`PaperA.ConstantSieve.sieveMajorantPackage : ∀ z0 z, 8 ≤ z0 → 1 ≤ z → SieveMajorantPackage z0 z`),
built from Ramaré's enveloping sieve with an unsifted part (case `τ = 1`, `eq:const-lambda`) with
`Q = 𝒬(z₀, z)`, `w = w_q(z; z₀)` (`eq:const-wq`), `G = G(z; z₀)`, `β = β_{z₀,z}`, `η = η(z₀)`.
It packages exactly the facts used by `ConstantMain.lean`:
* `1 ∈ Q`, all `q ∈ Q` are `≥ 1`, `G > 0`, `w₁ = 1/G` (`lem:const-weights`(i));
* `β ≥ 0` and `β(p) = 1` for primes `p > z` (`lem:const-weights`(i));
* the finite expansion `β(n) = ∑_{q∈Q} w_q c_q(n)`, `c_q(n) = ∑_{a mod q, (a,q)=1} e(an/q)`
  (`eq:const-beta`, Ramaré's Lemma 3.1);
* `G ≥ V(z₀) H(z)` (`lem:const-weights`(v));
* `0 ≤ η ≤ 0.4838` and `η log z₀ ≤ 1.161` (`lem:const-eta`(b), valid for `z₀ ≥ 8`);
* the dyadic off-diagonal lemma `lem:const-dyadic` with `M = 1`:
  `∑_{q∈Q, q>1} |G w_q| #{a mod q : (a,q) = 1, ‖γ + a/q‖ < δ'} ≤ 1/(z₀−1) + E`,
  `E = Q₁^{−(1−η)}/(1 − 2^{−(1−η)}) + 16 δ' z^{2+2η}`, for `0 < δ' ≤ 1/2`, `Q₁ ≥ 1`,
  `2δ'Q₁² ≤ 1`. -/
def SieveMajorantPackage (z0 z : ℝ) : Prop :=
  ∃ (Q : Finset ℕ) (w : ℕ → ℝ) (G η : ℝ) (β : ℤ → ℝ),
    1 ∈ Q ∧ (∀ q ∈ Q, 1 ≤ q) ∧ 0 < G ∧ w 1 = 1 / G ∧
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
          (Q₁ ^ (-(1 - η)) / (1 - (2 : ℝ) ^ (-(1 - η))) + 16 * δ' * z ^ (2 + 2 * η))

end Interface

/-! ## Part 4. Proved elementary consequences -/

namespace Hyp

/-- `π(x; 1, a) = π(⌊x⌋)` (every integer is `≡ a (mod 1)`). -/
theorem primeCountAP_one (x : ℝ) (a : ℕ) : primeCountAP x 1 a = Nat.primeCounting ⌊x⌋₊ := by
  rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Ioc_zero, primeCountAP]
  congr 1
  apply Finset.filter_congr
  intro p _
  simp [Nat.modEq_one]

/-- `li`-free form of Siegel–Walfisz, derived from `SiegelWalfisz` (its case `q = 1` controls
`|π(x) − li(x)|`): for every `B > 0` and every `A` there is `C` with
`|π(x; q, a) − π(x)/φ(q)| ≤ C x/(log x)^A` for `x ≥ 3`, `1 ≤ q ≤ (log x)^B`, `(a, q) = 1`. -/
theorem SiegelWalfisz.uniform_pi (H : SiegelWalfisz) (B A : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, ∀ x : ℝ, 3 ≤ x → ∀ q a : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ B →
      Nat.Coprime a q →
        |(primeCountAP x q a : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ) / (Nat.totient q : ℝ)| ≤
          C * x / Real.log x ^ A := by
  obtain ⟨C, hC⟩ := H B A hB
  refine ⟨2 * C, fun x hx q a hq hqB ha => ?_⟩
  have hlog : 1 < Real.log x := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have h1 : (1 : ℝ) ≤ Real.log x ^ B := Real.one_le_rpow hlog.le hB.le
  have hq1 := hC x hx 1 0 le_rfl (by simpa using h1) (Nat.coprime_one_right 0)
  rw [primeCountAP_one] at hq1
  simp only [Nat.totient_one, Nat.cast_one, div_one] at hq1
  have hqa := hC x hx q a hq hqB ha
  have hφ : (1 : ℝ) ≤ (Nat.totient q : ℝ) := by
    exact_mod_cast Nat.totient_pos.2 hq
  set E := C * x / Real.log x ^ A with hE
  set π0 : ℝ := (Nat.primeCounting ⌊x⌋₊ : ℝ)
  set πq : ℝ := (primeCountAP x q a : ℝ)
  set φq : ℝ := (Nat.totient q : ℝ)
  have hφpos : 0 < φq := by linarith
  have key : πq - π0 / φq = (πq - li x / φq) + (li x - π0) / φq := by
    field_simp
    ring
  have h2 : |(li x - π0) / φq| ≤ E := by
    rw [abs_div, abs_of_pos hφpos, div_le_iff₀ hφpos, abs_sub_comm]
    have hE0 : 0 ≤ E := le_trans (abs_nonneg _) hq1
    nlinarith
  calc |πq - π0 / φq| = |(πq - li x / φq) + (li x - π0) / φq| := by rw [key]
    _ ≤ |πq - li x / φq| + |(li x - π0) / φq| := abs_add_le _ _
    _ ≤ E + E := add_le_add hqa h2
    _ = 2 * C * x / Real.log x ^ A := by rw [hE]; ring

end Hyp

end

end PaperA

#print axioms PaperA.Hyp.primeCountAP_one
#print axioms PaperA.Hyp.SiegelWalfisz.uniform_pi
