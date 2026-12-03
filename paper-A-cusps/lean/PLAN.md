# Paper A — formalization plan (architect's specification)

Goal: formalize everything listed under "What is NOT formalized" in `README.md`, except the
deep classical inputs, which enter only as hypotheses defined in `PaperA/Hypotheses.lean`.

Seven new modules are written **in parallel**. Each one imports `PaperA.Hypotheses` and any of the
existing, compiled modules (`Basic`, `Counterexample`, `OneCusp`, `GaussFlat`, `CuspCS`,
`ProductMoment`). **No new module imports another new module.** A fact that another new module
proves comes in as an argument `H_<Module>_<fact>`, whose type is a `Prop` from
`PaperA.Interface` (Part 3 of `Hypotheses.lean`). The integrator plugs in the proof later.

`PaperA/Hypotheses.lean` is built (`lake build PaperA.Hypotheses` succeeds, 2026-12-02).

---

## 0. Rules (mandatory, repeated from the task)

* No `sorry`, `admit`, `axiom`, `native_decide`, `opaque`/`extern`/`implemented_by`,
  `debug.skipKernelTC`, `unsafe`. `decide +kernel` and `norm_num` are allowed for finite
  computations; for long prime lists, copy the `trialPrime` method of
  `Counterexample.lean` (`PaperA.Kdep.trialPrime_iff`, `PaperA.Kdep.primesLE_eq_trial`, valid below
  2500).
* Do not edit `lakefile.toml`, `lake-manifest.json`, or any existing file (including
  `Hypotheses.lean`). No `lake update`, no package download.
* A deep classical theorem enters only as an argument `(H_xxx : PaperA.Hyp.Xxx)`. An interface
  fact enters only as `(H_<Module>_<fact> : PaperA.Interface.Yyy)`. Never as an axiom.
* Check your file with
  `cd lean && lake env lean PaperA/<File>.lean`.
  Only the architect and the integrator run `lake build`.
* The file must compile with zero errors at the end. If a target is too hard, prove the strongest
  correct partial result, and in the module docstring say exactly what is missing. Never leave
  errors, and never weaken a statement silently. Every deviation from the paper's statement
  must be named in the module docstring.
* Each module starts with a docstring: a table `Lean name | statement | paper label | hypotheses`.
  It ends with `#print axioms` for every main theorem. The only allowed axioms are
  `propext`, `Classical.choice`, `Quot.sound`.
* Write only your own file. Work notes go in
  `<scratch>/<label>/`.
* Statement fidelity: read the relevant `.tex` section before writing a statement. Encode
  asymptotic statements with explicit quantifiers (`∀ ε > 0, ∃ thresholds, ...`), `Tendsto`,
  `IsLittleO` or `IsEquivalent`. Do not prove a vacuous statement: check that the hypotheses of every
  main theorem can be satisfied.

## 1. Conventions (shared by all modules)

* `PaperA.eC x = exp(2πix)`, `PaperA.T P α = ∑_{p∈P} e(αp)`, `PaperA.distZ`,
  `PaperA.IsCusp P A α :⇔ ‖T P α‖ ≥ #P/A`, and `PaperA.WellSpaced δ X` (for `X : Finset ℝ`) all come
  from `Basic.lean`.
* `𝒫* ⊂ [√N, N]` with `N : ℕ`: use `PaperA.Kdep.RamareSetting N P`
  (`2 ≤ #P ∧ ∀ p ∈ P, p.Prime ∧ N ≤ p*p ∧ p ≤ N`) and `K = PaperA.Kdep.Kpar P N`
  `= N/(#P log N)`. Statements without `𝒫*` (Theorem 1.3, Ramaré's Theorem 2.4) use a real
  `N` and sums over `Nat.primesLE ⌊N⌋₊`.
* `ℛ_δ(𝒫*, A) ≥ M` is written "∃ `X` δ-well spaced of `A`-cusps with `#X = M`". `ℛ ≤ g` is
  written "every such `X` has `#X ≤ g`". A maximum is defined only where it is integrated:
  `Kdep2.Dmax` (see §4).
* `A'² = A² K (1 + (Nδ)⁻¹)` is always written out in full:
  `A ^ 2 * Kpar P N * (1 + 1 / (N * δ))`.
* `e^γ = Real.exp Real.eulerMascheroniConstant`, written `eγ` below.
* `π(x; q, a) = PaperA.Hyp.primeCountAP x q a`. This is literally Mathlib's PNT-in-AP filter, so
  `Nat.tendsto_card_prime_modEq_mul_log_div_atTop` applies after `simp [Hyp.primeCountAP]`
  (checked). `li = PaperA.Hyp.li`.
* `θ = Chebyshev.theta` (Mathlib, `open Chebyshev` for the notation `θ`).
  `∏_{p≤x} = ∏ p ∈ Nat.primesLE ⌊x⌋₊`. `primorial y = ∏_{p≤y} p` (Mathlib). The paper's
  `\primorial{z₀} = ∏_{p<z₀} p` is `PaperA.Shared.primorialBelow z₀`.
* Finite model, modulus `m` with `[NeZero m]`: reuse `PaperA.GaussFlat.hhat U b`,
  `GaussFlat.Spec U A` (`= Spec_{1/A}(U)`), `GaussFlat.Kidx U` (`= φ(m)/#U`), `GaussFlat.ramSum`,
  `GaussFlat.jac`, `GaussFlat.Ujac`, `GaussFlat.Gj`, `GaussFlat.Ulift`.
  Here `ψ_m = ZMod.stdAddChar` and `stdAddChar j = eC (j.val/m)` (`GaussFlat.stdAddChar_eq_eC`).
* Encoding `o(1)` (paper §4 "Meaning of `o(1)`"): `∀ ε > 0, ∃ t₀ N₀ κ > 0, ∀ N ≥ N₀, ∀ t ∈ [t₀, N^κ], …`.

## 2. Hypotheses (`PaperA/Hypotheses.lean`, done)

Literature hypotheses (namespace `PaperA.Hyp`). Each has a docstring that quotes the published
statement, gives the reference, and explains why the `Prop` is no stronger than the
literature and not vacuous.

| `Prop` | content | used by |
|---|---|---|
| `SiegelWalfisz` | `∀ B > 0, ∀ A, ∃ C, ∀ x ≥ 3, ∀ q a, 1 ≤ q ≤ (log x)^B, (a,q)=1 → |π(x;q,a) − li(x)/φ(q)| ≤ C x/(log x)^A` | Kdep2 (`prop:Aone`(ii)), Construction (uniform version) |
| `BrunTitchmarshMV` | [MV73, Thm 2] verbatim | Kdep2 (`rem:Kdep-BT`, optional) |
| `MertensThird` | `(∏_{p≤x} p/(p−1))/log x → e^γ` (ratio form, weaker than the paper's `O(1)` form) | everything with `e^γ` |
| `RamareThm24Explicit` | [Ra26, Thm 2.4], constant `19` for `N ≥ 10⁴` | Kdep2 (`prop:corrected`) |
| `RamareThm24Asymptotic` | [Ra26, Thm 2.4], constant `4e^γ + η` for `N ≥ N₁`, `#X ≥ R₁` | Kdep2 (`prop:corrected`, asymptotic part) |
| `SelbergMajorant` | `∀ N δ > 0, ∃ ψ` continuous, `ψ ≥ 0`, `ψ ≥ 1` on `[0,N]`, `ψ ≤ C/(1+t²)`, integrable, `∫ψ = N + δ⁻¹`, `𝓕ψ(α) = 0` for `|α| > δ` | ConstantMain |
| `RS62Theorem5` | `∃ B ≤ 0.2615`: `log log x + B − 1/(2log²x) < ∑_{p≤x}1/p` (`x > 1`), and `∑_{p≤x}1/p < log log x + B + 1/(2log²x)` (`x ≥ 286`) | FiniteProduct (explicit `430`, `4600`) |
| `RS62Theorem9` | `θ(x) < 1.01624 x` for `x > 0` | FiniteProduct (explicit constants) |
| `RS62Theorem4Lower` | `x(1 − 1/log x) < θ(x)` for `x ≥ 41` | FiniteProduct (explicit constants) |

Already proved in `Hypotheses.lean`:
* `Hyp.primeCountAP_one x a : primeCountAP x 1 a = Nat.primeCounting ⌊x⌋₊`;
* `Hyp.SiegelWalfisz.uniform_pi (H : SiegelWalfisz) (B A) (hB : 0 < B) : ∃ C, ∀ x ≥ 3, ∀ q a, 1 ≤ q → q ≤ (log x)^B → a.Coprime q → |π(x;q,a) − π(⌊x⌋)/φ(q)| ≤ C x/(log x)^A`.
  This is the `li`-free form. Together with Mathlib's PNT `π(x) log x/x → 1`, it avoids all
  computations with `li`. The one exception is `K = 2 + O(1/log N)` in Construction, which needs
  `li(N) = N/log N + O(N/log² N)`.

**Not hypotheses** (they are in Mathlib, or are to be proved): PNT (`Nat.isEquivalent_primeCounting`), PNT in APs
for a fixed modulus (`Nat.tendsto_card_prime_modEq_mul_log_div_atTop`,
`Nat.isEquivalent_card_prime_modEq`), `θ(x)/x → 1` (`Chebyshev.tendsto_theta_div_atTop`),
`θ ≤ log 4 · x` (`Chebyshev.theta_le_log4_mul_x`), Chebyshev lower bound
(`Chebyshev.theta_ge'`), Bertrand (`Nat.exists_prime_lt_and_le_two_mul`), Gauss sums of
primitive characters (`DirichletCharacter.norm_gaussSum_stdAddChar`,
`gaussSum_mulShift_of_isPrimitive`, `gaussSum_mul_gaussSum_eq_card`), Poisson summation
(`Real.tsum_eq_tsum_fourier_of_rpow_decay`), Abel summation (`sum_mul_eq_sub_sub_integral_mul`),
Stirling (`Stirling.le_factorial_stirling`), and `γ` bounds (`Real.eulerMascheroniSeq`,
`Real.eulerMascheroniSeq'`, see `PaperA.Kdep.gamma_lt`).

**Why Selberg's majorant is a hypothesis.** `thm:constant`/`cor:cuspconst` carry the factor
`N + δ⁻¹`, with coefficient exactly `1` in front of `δ⁻¹`, and they are used with `δ⁻¹ ≍ N`. A
Fejér-kernel construction gives `∫ψ ≥ N + Cδ⁻¹` with `C > 1`, which would change the theorems.
Everything downstream of the majorant is proved: the Poisson step, the large sieve and its dual.

## 3. Interface facts (`PaperA.Interface`, defined in `Hypotheses.lean`)

| interface `Prop` | provider (theorem to prove) | consumers (argument name) |
|---|---|---|
| `Mertens1BigO` | `Classical.mertens1_bigO : Interface.Mertens1BigO` | (internal to Classical) |
| `Mertens2BigO` | `Classical.mertens2_bigO : Interface.Mertens2BigO` | FiniteProduct (`H_Classical_mertens2`) |
| `Mertens3BigO` | `Classical.mertens3_bigO : Hyp.MertensThird → Interface.Mertens3BigO` | FiniteCoset (`H_Classical_mertens3`) |
| `ThetaLowerLinear` | `Classical.theta_lower_linear : Interface.ThetaLowerLinear` | FiniteCoset, FiniteProduct, Kdep2 (`H_Classical_thetaLower`) |
| `ProdLeLog` | `Classical.prod_le_log : Interface.ProdLeLog` | optional for FiniteCoset/FiniteProduct (`H_Classical_prodLeLog`) |
| `ErdosCount` | `Classical.erdos_count : Interface.ErdosCount` | FiniteCoset (`H_Classical_erdosCount`) |
| `ErdosSum` | `Classical.erdos_sum : Interface.ErdosSum` | FiniteCoset (`H_Classical_erdosSum`) |
| `VanLintRichert` | `Classical.vanLint_richert : Interface.VanLintRichert` | ConstantSieve (`H_Classical_vLR`) |
| `LandauRatio` | `Classical.landau_ratio : Hyp.MertensThird → Interface.LandauRatio` | Kdep2 (`H_Classical_landauRatio`) |
| `LandauBound` | `Classical.landau_bound : Hyp.MertensThird → Interface.LandauBound` | Kdep2 (`H_Classical_landau`) |
| `SieveMajorantPackage z₀ z` | `ConstantSieve.sieveMajorantPackage : ∀ z0 z : ℝ, 8 ≤ z0 → 1 ≤ z → Interface.SieveMajorantPackage z0 z` | ConstantMain (`H_ConstantSieve_package`) |

The exact statements are in `Hypotheses.lean` (Part 3), with docstrings. Shared definitions
(Part 2, namespace `PaperA.Shared`):
`primorialBelow z₀ = ∏_{p<z₀} p`, `Vmert z₀ = ∏_{p<z₀}(1−1/p)`, `Hharm z = ∑_{1≤m≤z} 1/m`, and
`Gsv d y z₀ = G_d(y; z₀) = ∑_{ℓ≤y, ℓ squarefree, (ℓ, d·P(z₀))=1} 1/φ(ℓ)` (so `G(z; z₀) = Gsv 1 z z₀`).

`SieveMajorantPackage` was tested numerically against the concrete Ramaré weights, for
`z₀ ∈ {8, 9.5, 12, 13, 20, 30}` and `z ∈ {1, …, 31}`. The tests covered the expansion, `w_q = 0` off
`𝒬`, `w₁ = 1/G`, `β(p) = 1`, `V H ≤ G`, the bounds on `η`, and the dyadic bound under random and
adversarial `γ`. No violation was found. Script: `<scratch>/architect/scripts/check_sieve.py`.

A consumer may also prove an interface fact itself, if that is easy, instead of taking it as an
argument.

---

## 4. Modules and Lean targets

Notation in the signatures: `eγ := Real.exp Real.eulerMascheroniConstant` (for instance
`local notation "eγ" => Real.exp Real.eulerMascheroniConstant`). Each module opens the
namespaces it needs. The architect elaborated the statement shapes below as `Prop` definitions,
in `<scratch>/architect/tests/T2.lean` (imports `PaperA.Hypotheses` and the existing
modules). They typecheck, so you can copy them, adjusting only binders and names. "Required" targets are the paper's labelled statements. "Stretch" targets
come after them.

### 4.1 `PaperA/Classical.lean` (namespace `PaperA.Classical`): elementary explicit prime estimates

Imports: `PaperA.Hypotheses`. Paper: `s2-prelim.tex` (§2.4–2.5), `s4-constant.tex`
(`lem:const-weights`(v)).

Required:
```lean
-- Mertens 1 (explicit constants c₁ c₂ of your choice, stated numerically) and the interface
theorem mertens1_upper : ∀ x : ℝ, 1 ≤ x →
  ∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log p / p ≤ Real.log x + c₁
theorem mertens1_lower : ∀ x : ℝ, 1 ≤ x →
  Real.log x - c₂ ≤ ∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log p / p
theorem mertens1_bigO : Interface.Mertens1BigO
-- Mertens 2
theorem mertens2_upper : ∀ x : ℝ, 2 ≤ x →
  ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p ≤ Real.log (Real.log x) + c₃      -- explicit c₃
theorem mertens2_bigO : Interface.Mertens2BigO
-- explicit product bound (the paper only needs `≪ log Y`; any explicit c₄ is fine)
theorem prod_le_log_explicit : ∀ Y : ℝ, 2 ≤ Y →
  ∏ p ∈ Nat.primesLE ⌊Y⌋₊, ((p : ℝ) / ((p : ℝ) - 1)) ≤ c₄ * Real.log Y
theorem prod_le_log : Interface.ProdLeLog
theorem log_le_prod : ∀ Y : ℝ, 1 ≤ Y →
  Real.log Y ≤ ∏ p ∈ Nat.primesLE ⌊Y⌋₊, ((p : ℝ) / ((p : ℝ) - 1))
-- Chebyshev lower bound
theorem theta_lower_explicit : ∀ x : ℝ, 2 ≤ x → c₅ * x ≤ Chebyshev.theta x   -- explicit c₅ > 0
theorem theta_lower_linear : Interface.ThetaLowerLinear
-- lem:prelim-erdos (Erdős/Bateman; the constant 11 as in the paper)
theorem erdos_count : Interface.ErdosCount
theorem erdos_sum : Interface.ErdosSum
-- lem:const-weights (v) (van Lint–Richert), both inequalities
theorem vanLint_richert : Interface.VanLintRichert
theorem log_le_Hharm : ∀ z : ℝ, 1 ≤ z → Real.log z ≤ Shared.Hharm z
-- lem:prelim-landau (from Mertens' third theorem + Chebyshev)
theorem landau_ratio (H_Mertens : Hyp.MertensThird) : Interface.LandauRatio
theorem landau_bound (H_Mertens : Hyp.MertensThird) : Interface.LandauBound
```
Stretch (in this order):
```lean
-- Mertens 2 with the constant and an O(1/log x) error (Abel summation from Mertens 1)
theorem mertens2_sharp : ∃ M C : ℝ, ∀ x : ℝ, 2 ≤ x →
  |∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p - Real.log (Real.log x) - M| ≤ C / Real.log x
-- eq:prelim-mertens, the O(1) form, from the ratio form + mertens2_sharp
theorem mertens3_bigO (H_Mertens : Hyp.MertensThird) : Interface.Mertens3BigO
```
Hints:
* `erdos_count`: the proof needs `C' = ∏_p (1 + (2p−1)/(p(p−1)²)) ≤ 4.5`. Then
  `2 + 2C' ≤ 11`, while the paper's `4.4311` gives `10.87`. Bound the partial product over
  `p ≤ P₀` by a rational certificate (`decide +kernel`/`norm_num`), and bound the tail by
  `exp(2 ∑_{n>P₀} 1/(n−1)²) ≤ exp(2/(P₀−1))`. `P₀ ≈ 200–300` is enough for `4.5`. Use only finite
  products: `∑_{n≤y} (n/φ(n))² ≤ y ∏_{p≤y}(1 + g(p)/p)`.
* `mertens1_*`: use `log ⌊x⌋! = ∑_{p^k ≤ x} ⌊x/p^k⌋ log p`, Stirling
  (`Stirling.le_factorial_stirling`) or `n! ≤ nⁿ`, and `θ ≤ log 4 · x`.
* `theta_lower_explicit`: `Chebyshev.theta_ge'` for large `x`, plus a finite check for small `x`.
* `vanLint_richert`: follow the paper's proof of `lem:const-weights`(v) (`ℓ/φ(ℓ) = ∑_{rad k ∣ ℓ} 1/k`).
* `mertens3_bigO`: if `mertens2_sharp` holds, then
  `log ∏ p/(p−1) − log log x → M + ∑_p h(p) =: L` with error `O(1/log x)`, where
  `h(p) = −log(1−1/p) − 1/p`. The hypothesis forces `L = γ`, and then
  `∏ = e^γ log x · e^{O(1/log x)} = e^γ log x + O(1)`.

### 4.2 `PaperA/Kdep2.lean` (namespace `PaperA.Kdep2`): Theorem 1.1, Proposition 1.2, Proposition 1.5(ii)

Imports: `PaperA.Hypotheses`, `PaperA.Counterexample`, `PaperA.OneCusp`. Paper: `s1-intro.tex`
(§1.2, §1.4) and `s3-Kdep.tex`. Reuse `PaperA.Kdep.{Pstar, Kpar, RamareSetting, ratPoints,
eventually_counterexample, kdep_counterexample_of_count, RamareExplicitBound,
RamareAsymptoticBoundAtOne, UniformCuspBound, exists_primorial_ratio_gt, totient_primorial,
trialPrime_iff, primesLE_eq_trial, log2_certificate, gamma_lt, exp_gamma_lt}` and
`PaperA.{gcdDiff, rsp_one_eq_gcdDiff, isCusp_one_iff, card_le_gcdDiff_of_wellSpaced}`.

Required, discharging `H_PNT_AP` (`lem:Kdep-coset`(i)). Note that `Pstar` uses `p % M = 1`,
which is fine for `M ≥ 2`:
```lean
theorem pnt_ap_Pstar (M : ℕ) (hM : 2 ≤ M) :
  Tendsto (fun N : ℕ => ((Kdep.Pstar M N).card : ℝ) * Real.log N * Nat.totient M / N) atTop (𝓝 1)
theorem not_ramareExplicit19 : ¬ Kdep.RamareExplicitBound 19          -- thm:Kdep(b), y = 1583
theorem not_ramareExplicit20 : ¬ Kdep.RamareExplicitBound 20          -- abstract, y = 2351
theorem not_ramareAsymptoticAtOne : ¬ Kdep.RamareAsymptoticBoundAtOne -- y = 13
theorem no_uniform_bound (F : ℝ → ℝ) : ¬ Kdep.UniformCuspBound F      -- thm:Kdep(a)
theorem not_ramareExplicit_of_ratio (C : ℝ) (hC : 0 ≤ C) (y : ℕ) (hy : 2 ≤ y)
    (h : C * Real.log 2 < (primorial y : ℝ) / Nat.totient (primorial y)) :
  ¬ Kdep.RamareExplicitBound C
theorem not_ramareAsymptoticAtOne_of_ratio (y : ℕ) (hy : 2 ≤ y)
    (h : 4 * eγ * Real.log 2 < (primorial y : ℝ) / Nat.totient (primorial y)) :
  ¬ Kdep.RamareAsymptoticBoundAtOne
```
Required, main statement of `thm:Kdep`:
```lean
theorem thm_Kdep_main (y : ℕ) (hy : 2 ≤ y) :
  (∀ᶠ N : ℕ in atTop, primorial y ≤ N ∧ Kdep.RamareSetting N (Kdep.Pstar (primorial y) N) ∧
      ∃ X : Finset ℝ, X.card = primorial y ∧ WellSpaced (1 / N) X ∧
        ∀ x ∈ X, IsCusp (Kdep.Pstar (primorial y) N) 1 x) ∧
  Tendsto (fun N : ℕ => Kdep.Kpar (Kdep.Pstar (primorial y) N) N / Nat.totient (primorial y))
      atTop (𝓝 1) ∧
  (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∃ X : Finset ℝ, WellSpaced (1 / N) X ∧
      (∀ x ∈ X, IsCusp (Kdep.Pstar (primorial y) N) 1 x) ∧
      (1 - ε) * ((primorial y : ℝ) / Nat.totient (primorial y)) ≤
        X.card / Kdep.Kpar (Kdep.Pstar (primorial y) N) N)
theorem primorial_ratio_eq_prod (y : ℕ) :
  (primorial y : ℝ) / Nat.totient (primorial y) = ∏ p ∈ Nat.primesLE y, ((p : ℝ) / ((p : ℝ) - 1))
theorem primorial_ratio_mertens (H_Mertens : Hyp.MertensThird) :      -- eq:intro-Kdep
  Tendsto (fun y : ℕ => ((primorial y : ℝ) / Nat.totient (primorial y)) / Real.log y) atTop (𝓝 eγ)
theorem thm_Kdep_a (A : ℝ) (hA : 1 ≤ A) (N₁ : ℕ) (B : ℝ) :            -- thm:Kdep(a), first sentence
  ∃ N : ℕ, N₁ ≤ N ∧ ∃ P : Finset ℕ, Kdep.RamareSetting N P ∧ ∃ X : Finset ℝ,
    WellSpaced (1 / N) X ∧ (∀ x ∈ X, IsCusp P A x) ∧ B < (X.card : ℝ) / Kdep.Kpar P N
```
Required, `thm:Kdep`(b), second reading (the `o(1)` tends to 0 only when `N`, `A` and `|X|` all tend to ∞):
```lean
def RamareAsymptoticSecondReading : Prop :=
  ∃ ε : ℝ → ℝ → ℝ → ℝ,
    (∀ η : ℝ, 0 < η → ∃ T : ℝ, ∀ N A R : ℝ, T ≤ N → T ≤ A → T ≤ R → |ε N A R| ≤ η) ∧
    ∀ N : ℕ, ∀ P : Finset ℕ, Kdep.RamareSetting N P → ∀ A : ℝ, 1 ≤ A →
      ∀ X : Finset ℝ, WellSpaced (1 / N) X → (∀ x ∈ X, IsCusp P A x) →
        (X.card : ℝ) ≤ (4 * eγ + ε N A X.card) * A ^ 2 * Kdep.Kpar P N * Real.log (2 * A)
theorem not_ramareAsymptoticSecondReading : ¬ RamareAsymptoticSecondReading
```
Required, `thm:Kdep`(c). Each refuted statement carries a threshold `N₀`, so refuting it is
stronger:
```lean
/-- D(𝒫*, A): maximal size of a 1/N-well spaced set of A-cusps. Prove it is well defined
(the set is bounded: a δ-spaced set has ≤ max 1 (1/δ) points) and monotone in A. -/
noncomputable def Dmax (P : Finset ℕ) (N : ℕ) (A : ℝ) : ℕ :=
  sSup {n | ∃ X : Finset ℝ, X.card = n ∧ WellSpaced (1 / N) X ∧ ∀ x ∈ X, IsCusp P A x}
theorem card_le_of_wellSpaced {δ : ℝ} (hδ : 0 < δ) {X : Finset ℝ} (h : WellSpaced δ X) :
  (X.card : ℝ) ≤ max 1 (1 / δ)
theorem le_Dmax … ; theorem Dmax_mono …
/-- [Ra26, Thm 1.7] pointwise upper bound, read uniformly in K (A ≤ √N not needed for the upper bound). -/
def RamareThm17Upper (C₂ : ℝ) (N₀ : ℕ) : Prop :=
  ∀ N : ℕ, N₀ ≤ N → ∀ P, Kdep.RamareSetting N P → ∀ A : ℝ, 1 ≤ A →
    ∀ X : Finset ℝ, WellSpaced (1 / N) X → (∀ x ∈ X, IsCusp P A x) →
      (X.card : ℝ) ≤ C₂ * A ^ 2 * Kdep.Kpar P N * Real.log (2 * A)
def RamareThm17Integral (C₂ : ℝ) (N₀ : ℕ) : Prop :=
  ∀ N : ℕ, N₀ ≤ N → ∀ P, Kdep.RamareSetting N P → ∀ A : ℝ, 1 ≤ A →
    ∫ a in (1 : ℝ)..A, (Dmax P N a : ℝ) / a ^ 3 ≤ C₂ * Kdep.Kpar P N * Real.log (2 * A)
theorem not_ramareThm17Upper (C₂ : ℝ) (N₀ : ℕ) : ¬ RamareThm17Upper C₂ N₀
theorem not_ramareThm17Integral (C₂ : ℝ) (N₀ : ℕ) : ¬ RamareThm17Integral C₂ N₀
-- [RaICTS] Theorems 9.2 and D, as transcribed in the paper (aliases with docstrings)
def RaICTS_Thm92 : Prop := Kdep.RamareExplicitBound 19 ∧ Kdep.RamareAsymptoticBoundAtOne
def RaICTS_ThmD (C₂ : ℝ) (N₀ : ℕ) : Prop := RamareThm17Upper C₂ N₀ ∧ RamareThm17Integral C₂ N₀
theorem not_RaICTS_Thm92 : ¬ RaICTS_Thm92
theorem not_RaICTS_ThmD (C₂ : ℝ) (N₀ : ℕ) : ¬ RaICTS_ThmD C₂ N₀
-- the attribution "O(A²K log A)" to [Ra24], with A ≥ 2
def Ra24AttributedBound (C : ℝ) (N₀ : ℕ) : Prop :=
  ∀ N : ℕ, N₀ ≤ N → ∀ P, Kdep.RamareSetting N P → ∀ A : ℝ, 2 ≤ A →
    ∀ X : Finset ℝ, WellSpaced (1 / N) X → (∀ x ∈ X, IsCusp P A x) →
      (X.card : ℝ) ≤ C * A ^ 2 * Kdep.Kpar P N * Real.log A
theorem not_Ra24AttributedBound (C : ℝ) (N₀ : ℕ) : ¬ Ra24AttributedBound C N₀
```
Required, `lem:Kdep-numerics` (comparison values and minimality). Use the certificates of
`Counterexample.lean`:
```lean
theorem ratio_primorial_11 : (primorial 11 : ℝ) / Nat.totient (primorial 11) = 4.8125
theorem ratio_11_lt : (primorial 11 : ℝ) / Nat.totient (primorial 11) < 4 * eγ * Real.log 2
  -- needs γ > 0.5514: use γ > H_n − log(n+1) (Mathlib's eulerMascheroniSeq) at n ≈ 50
theorem ratio_primorial_1579_lt : (primorial 1579 : ℝ) / Nat.totient (primorial 1579) < 19 * Real.log 2
theorem ratio_primorial_2347_lt : (primorial 2347 : ℝ) / Nat.totient (primorial 2347) < 20 * Real.log 2
theorem ratio_primorial_mono : Monotone (fun y : ℕ => (primorial y : ℝ) / Nat.totient (primorial y))
theorem least_y_13   : ∀ y < 13,   (primorial y : ℝ) / Nat.totient (primorial y) < 4 * eγ * Real.log 2
theorem least_y_1583 : ∀ y < 1583, (primorial y : ℝ) / Nat.totient (primorial y) < 19 * Real.log 2
theorem least_y_2351 : ∀ y < 2351, (primorial y : ℝ) / Nat.totient (primorial y) < 20 * Real.log 2
-- decimal enclosures where feasible, e.g. 13.17603 < r(1583) < 13.17604, 13.16770 < r(1579) < 13.16771,
-- 13.86402 < r(2351) < 13.86403, 13.85813 < r(2347) < 13.85814, 5.21354 < r(13) < 5.21355.
-- 4e^γ log 2 = 4.93818…: give the best enclosure the γ bounds allow and report it.
```
Required, `prop:corrected` (conditional on [Ra26, Thm 2.4]):
```lean
theorem prop_corrected (H_Ra24 : Hyp.RamareThm24Explicit) (N : ℕ) (hN : 10 ^ 4 ≤ N)
    (P : Finset ℕ) (hP : Kdep.RamareSetting N P) (δ A : ℝ) (hδ : 0 < δ) (hA : 1 ≤ A)
    (X : Finset ℝ) (hX : WellSpaced δ X) (hc : ∀ x ∈ X, IsCusp P A x) :
  (X.card : ℝ) ≤ 19 * (A ^ 2 * Kdep.Kpar P N * (1 + 1 / (N * δ))) * Real.log (2 * X.card) ∧
  (X.card : ℝ) < 30.07 * (A ^ 2 * Kdep.Kpar P N * (1 + 1 / (N * δ))) *
      Real.log (38 * (A ^ 2 * Kdep.Kpar P N * (1 + 1 / (N * δ))))
  -- the case X = ∅ of the strict inequality needs 38 A'² > 1, i.e. #P log N < 38 N:
  -- use #P ≤ π(N) and a Chebyshev bound. If that is out of reach, add `X.Nonempty` and say so.
theorem prop_corrected_one_over_N (H_Ra24 : Hyp.RamareThm24Explicit) … :   -- rem:Kdep-lemma81, δ = 1/N
  (X.card : ℝ) < 60.14 * A ^ 2 * Kdep.Kpar P N * Real.log (76 * A ^ 2 * Kdep.Kpar P N)
theorem prop_corrected_asymp (H_Ra24 : Hyp.RamareThm24Explicit)
    (H_Ra24' : Hyp.RamareThm24Asymptotic) :
  ∀ ε : ℝ, 0 < ε → ∃ N₁ : ℕ, ∃ T : ℝ, ∀ N : ℕ, N₁ ≤ N → ∀ P, Kdep.RamareSetting N P →
    ∀ δ A : ℝ, 0 < δ → 1 ≤ A → T ≤ A ^ 2 * Kdep.Kpar P N * (1 + 1 / (N * δ)) →
    ∀ X : Finset ℝ, WellSpaced δ X → (∀ x ∈ X, IsCusp P A x) →
      (X.card : ℝ) ≤ (4 * eγ + ε) * (A ^ 2 * Kdep.Kpar P N * (1 + 1 / (N * δ))) *
        Real.log (A ^ 2 * Kdep.Kpar P N * (1 + 1 / (N * δ)))
```
Required, `lem:Kdep-gcd`:
```lean
theorem gcdDiff_coprime (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (h2 : 2 ≤ P.card)
    {p₀ : ℕ} (hp₀ : p₀ ∈ P) : Nat.Coprime p₀ (gcdDiff P p₀)
theorem gcdDiff_lt (N : ℕ) (P : Finset ℕ) (hPN : ∀ p ∈ P, 1 ≤ p ∧ p ≤ N) (h2 : 2 ≤ P.card)
    {p₀ : ℕ} (hp₀ : p₀ ∈ P) : (gcdDiff P p₀ : ℝ) < 2 * N / P.card
theorem gcdDiff_lt_K (N : ℕ) (hN : 2 ≤ N) (K : ℝ) (hK : 0 < K) (P : Finset ℕ)
    (hset : Kdep.RamareSetting N P) (hcard : (N : ℝ) / (K * Real.log N) ≤ P.card)
    {p₀ : ℕ} (hp₀ : p₀ ∈ P) : (gcdDiff P p₀ : ℝ) < 2 * K * Real.log N
```
Required, `prop:Aone`(ii) (conditional on SW and Mertens). Use `Hyp.SiegelWalfisz.uniform_pi`,
Mathlib's PNT and `OneCusp.rsp_one_eq_gcdDiff`. The paper's slack `1/log K` in the choice of `j`
may be replaced by any slack that tends to 0 (`N ≥ exp(K^{1/C})`, so `o_N(1)` is `o_K(1)`):
```lean
theorem prop_Aone_ii_upper (H_SW : Hyp.SiegelWalfisz) (H_Mertens : Hyp.MertensThird)
    (H_Classical_landau : Interface.LandauBound) (C : ℝ) (hC : 0 < C) :
  ∀ ε : ℝ, 0 < ε → ∃ K₀ : ℝ, ∀ (N : ℕ) (K : ℝ), K₀ ≤ K → K ≤ Real.log N ^ C →
    ∀ P : Finset ℕ, Kdep.RamareSetting N P → (N : ℝ) / (K * Real.log N) ≤ P.card →
    ∀ X : Finset ℝ, WellSpaced (1 / N) X → (∀ x ∈ X, IsCusp P 1 x) →
      (X.card : ℝ) ≤ (eγ + ε) * K * Real.log (Real.log K)
theorem prop_Aone_ii_lower (H_SW : Hyp.SiegelWalfisz) (H_Mertens : Hyp.MertensThird)
    (C : ℝ) (hC : 0 < C) :
  ∀ ε : ℝ, 0 < ε → ∃ K₀ : ℝ, ∀ (N : ℕ) (K : ℝ), K₀ ≤ K → K ≤ Real.log N ^ C →
    ∃ P : Finset ℕ, Kdep.RamareSetting N P ∧ (N : ℝ) / (K * Real.log N) ≤ P.card ∧
    ∃ X : Finset ℝ, WellSpaced (1 / N) X ∧ (∀ x ∈ X, IsCusp P 1 x) ∧
      (eγ - ε) * K * Real.log (Real.log K) ≤ X.card
```
(Both may also take `H_Classical_thetaLower : Interface.ThetaLowerLinear`, or use
`Chebyshev.tendsto_theta_div_atTop`.)

Stretch: `rem:Kdep-BT` (`H_BT : Hyp.BrunTitchmarshMV`, `H_Classical_landau`),
`rem:Kdep-pigeonhole` (most populous class), `rem:Kdep-measure` (`|𝒞(𝒫*,2)| ≥ M/(2πN)` as a
lower bound on the measure).

### 4.3 `PaperA/Construction.lean` (namespace `PaperA.Construction`): Theorem 1.6

Imports: `PaperA.Hypotheses`, `PaperA.GaussFlat`, `PaperA.Counterexample` (for `Kpar`,
`RamareSetting`). Paper: `s1-intro.tex` (Thm 1.6), `s5-construction.tex`, and `s2-prelim.tex`
(`lem:prelim-gauss`, `lem:prelim-ramanujan`).

Definitions:
```lean
def Pjac (m₁ N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun p => p.Prime ∧ N ≤ p * p ∧ jacobiSym p m₁ = 1)
def A0 (m₁ : ℕ) : ℝ := (Nat.totient m₁ : ℝ) / (Real.sqrt m₁ - 1)
def cuspPts (m₁ : ℕ) : Finset ℝ :=      -- c/m₁ and c/m₁ + 1/2, 0 ≤ c < m₁, (c, m₁) = 1
  ((Finset.range m₁).filter (fun c => Nat.Coprime c m₁)).image (fun c : ℕ => (c : ℝ) / m₁) ∪
  ((Finset.range m₁).filter (fun c => Nat.Coprime c m₁)).image (fun c : ℕ => (c : ℝ) / m₁ + 1 / 2)
def Qy (y : ℕ) : ℕ := ∏ p ∈ (Nat.primesLE y).filter (fun p => 3 ≤ p), p
```
Required, the finite-model facts not yet in GaussFlat (`lem:s5-primitive`, `lem:prelim-gauss`,
`lem:prelim-ramanujan`(iii) for units, and the exact formula of `prop:s5-finite-model`(i)). Here
`m₁` has `[NeZero m₁]`, `hsq : Squarefree m₁`, `hodd : Odd m₁`, `h1 : 1 < m₁`:
```lean
def jacobiChar (m₁ : ℕ) : DirichletCharacter ℂ m₁        -- x ↦ jacobiSym x.val m₁ (needs Odd m₁ to be multiplicative/periodic; build it as you see fit)
theorem jacobiChar_apply (x : ZMod m₁) : jacobiChar m₁ x = (GaussFlat.jac m₁ x : ℂ)
theorem jacobiChar_isPrimitive (hsq hodd h1) : (jacobiChar m₁).IsPrimitive     -- lem:s5-primitive
theorem jac_neg_one (hodd) : GaussFlat.jac m₁ (-1) = (-1) ^ ((m₁ - 1) / 2)
theorem isPrimitive_of_squarefree_prod (stretch): the general product statement of lem:s5-primitive
theorem ramSum_eq_moebius (hsq : Squarefree m) (b : ZMod m) (hb : IsUnit b) :
  GaussFlat.ramSum b = (ArithmeticFunction.moebius m : ℂ)
theorem Gj_eq (hsq hodd h1) (b : ZMod m₁) : GaussFlat.Gj m₁ b = (GaussFlat.jac m₁ b : ℂ) * GaussFlat.Gj m₁ 1
theorem Gj_one_sq (hsq hodd h1) : GaussFlat.Gj m₁ 1 ^ 2 = (GaussFlat.jac m₁ (-1) : ℂ) * m₁
theorem hhat_Ujac_eq (hsq hodd h1) (b : ZMod m₁) (hb : IsUnit b) :           -- exact composite formula
  GaussFlat.hhat (GaussFlat.Ujac m₁) b =
    ((ArithmeticFunction.moebius m₁ : ℂ) + (GaussFlat.jac m₁ b : ℂ) * GaussFlat.Gj m₁ 1) / 2
theorem mem_Spec_Ulift_two (hsq hodd h1) (b : ZMod (m₁ * 2)) (hb : Nat.Coprime b.val m₁) :   -- prop:s5-finite-model(iii)
  b ∈ GaussFlat.Spec (GaussFlat.Ulift m₁ 2) (A0 m₁)
```
Required, Theorem 1.6 for a **fixed** `m₁`, unconditional (Mathlib's PNT in APs):
```lean
theorem K_tendsto_two (hsq hodd h1) : Tendsto (fun N : ℕ => Kdep.Kpar (Pjac m₁ N) N) atTop (𝓝 2)
theorem card_cuspPts (hsq hodd h1) : (cuspPts m₁).card = 2 * Nat.totient m₁          -- (iii)
theorem wellSpaced_cuspPts (hodd h1) : WellSpaced (1 / (2 * m₁)) (cuspPts m₁)        -- (iii)
theorem cusps_fixed (hsq hodd h1) : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧               -- (ii)
  ∀ᶠ N : ℕ in atTop, Kdep.RamareSetting N (Pjac m₁ N) ∧
    ∀ x ∈ cuspPts m₁, IsCusp (Pjac m₁ N) (A0 m₁ * (1 + ε N)) x
theorem ratio_fixed (hsq hodd h1) : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∃ A : ℝ,
  |A / A0 m₁ - 1| ≤ ε ∧ ∃ X : Finset ℝ, WellSpaced (1 / N) X ∧ (∀ x ∈ X, IsCusp (Pjac m₁ N) A x) ∧
  (1 - ε) * ((Real.sqrt m₁ - 1) ^ 2 / Nat.totient m₁) ≤ X.card / (A ^ 2 * Kdep.Kpar (Pjac m₁ N) N)
theorem Qy_ratio_mertens (H_Mertens : Hyp.MertensThird) :                           -- Step 7
  Tendsto (fun y : ℕ => ((Qy y : ℝ) / Nat.totient (Qy y)) / Real.log y) atTop (𝓝 (eγ / 2))
-- last sentence of thm:construction (K ≤ 3, A ≤ A₁(N) → ∞): needs only fixed m₁ = Q_y
theorem f_lower_bound (H_Mertens : Hyp.MertensThird) (f : ℝ → ℝ) (hf : Monotone f)
    (A₁ : ℕ → ℝ) (hA₁ : Tendsto A₁ atTop atTop)
    (hbound : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ P : Finset ℕ, Kdep.RamareSetting N P →
      Kdep.Kpar P N ≤ 3 → ∀ A : ℝ, 1 ≤ A → A ≤ A₁ N → ∀ X : Finset ℝ, WellSpaced (1 / N) X →
      (∀ x ∈ X, IsCusp P A x) → (X.card : ℝ) ≤ A ^ 2 * Kdep.Kpar P N * f (Real.log A)) :
  ∀ ε : ℝ, 0 < ε → ∃ u₀ : ℝ, ∀ u : ℝ, u₀ ≤ u → (eγ / 2 - ε) * Real.log u ≤ f u
```
Required, the uniform version (conditional on Siegel–Walfisz):
```lean
theorem li_asymp : ∃ c : ℝ, ∀ x : ℝ, 3 ≤ x → |Hyp.li x - x / Real.log x| ≤ c * x / Real.log x ^ 2
theorem K_uniform (H_SW : Hyp.SiegelWalfisz) (C : ℝ) (hC : 0 < C) :                 -- (i)
  ∃ c N₀ : ℝ, ∀ N : ℕ, N₀ ≤ N → ∀ m₁ : ℕ, 1 < m₁ → Odd m₁ → Squarefree m₁ →
    (m₁ : ℝ) ≤ Real.log N ^ C → |Kdep.Kpar (Pjac m₁ N) N - 2| ≤ c / Real.log N
theorem cusps_uniform (H_SW : Hyp.SiegelWalfisz) (C : ℝ) (hC : 0 < C) :             -- (ii),(iii)
  ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ N : ℕ in atTop, ∀ m₁ : ℕ, 1 < m₁ → Odd m₁ →
    Squarefree m₁ → (m₁ : ℝ) ≤ Real.log N ^ C →
      Kdep.RamareSetting N (Pjac m₁ N) ∧ 2 * m₁ ≤ N ∧
      ∀ x ∈ cuspPts m₁, IsCusp (Pjac m₁ N) (A0 m₁ * (1 + ε N)) x
theorem ratio_uniform (H_SW) (C) (hC) : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
  ∀ᶠ N : ℕ in atTop, ∀ m₁ : ℕ, 1 < m₁ → Odd m₁ → Squarefree m₁ → (m₁ : ℝ) ≤ Real.log N ^ C →
    ∃ X : Finset ℝ, WellSpaced (1 / N) X ∧ (∀ x ∈ X, IsCusp (Pjac m₁ N) (A0 m₁ * (1 + ε N)) x) ∧
      (1 - ε N) * ((Real.sqrt m₁ - 1) ^ 2 / Nat.totient m₁) ≤
        X.card / ((A0 m₁ * (1 + ε N)) ^ 2 * Kdep.Kpar (Pjac m₁ N) N)
theorem ratio_Qy (H_SW : Hyp.SiegelWalfisz) (H_Mertens : Hyp.MertensThird) (C : ℝ) (hC : 0 < C) :
  ∀ ε : ℝ, 0 < ε → ∃ y₀ : ℕ, ∃ N₀ : ℝ, ∀ y : ℕ, y₀ ≤ y → ∀ N : ℕ, N₀ ≤ N →
    (Qy y : ℝ) ≤ Real.log N ^ C → ∃ A : ℝ, 1 ≤ A ∧ ∃ X : Finset ℝ, WellSpaced (1 / N) X ∧
      (∀ x ∈ X, IsCusp (Pjac (Qy y) N) A x) ∧
      (eγ / 2 - ε) * Real.log (Real.log A) ≤ X.card / (A ^ 2 * Kdep.Kpar (Pjac (Qy y) N) N)
-- cor:s5-monotone (K ≤ 2). This needs K_N < 2 eventually, i.e. the second-order term
-- li(N) = N/log N (1 + 1/log N + …); Mathlib's PNT alone gives only K_N → 2. Hence the SW hypothesis.
theorem cor_s5_monotone (H_SW : Hyp.SiegelWalfisz) (H_Mertens : Hyp.MertensThird)
    (f : ℝ → ℝ) (hf : Monotone f)
    (hbound : ∀ A₁ : ℝ, 1 ≤ A₁ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ A : ℝ, 1 ≤ A → A ≤ A₁ →
      ∀ P : Finset ℕ, Kdep.RamareSetting N P → Kdep.Kpar P N ≤ 2 → ∀ X : Finset ℝ,
      WellSpaced (1 / N) X → (∀ x ∈ X, IsCusp P A x) →
        (X.card : ℝ) ≤ A ^ 2 * Kdep.Kpar P N * f (Real.log A)) :
  ∀ ε : ℝ, 0 < ε → ∃ u₀ : ℝ, ∀ u : ℝ, u₀ ≤ u → (eγ / 2 - ε) * Real.log u ≤ f u
```
Required, `prop:s5-everyA` (finite model, every large `A`). The `NeZero` instances can be supplied
with `haveI` inside the statement. This shape typechecks; the `(hn : 0 < n)` binder is there only
so that `by omega` can build the instance:
```lean
theorem everyA_ratio : ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∃ n y : ℕ, 1 < n ∧ Odd n ∧ Squarefree n ∧
  A0 n ≤ A ∧ y.Prime ∧ A0 (Qy y) ≤ A ∧ A < A0 (Qy (nextPrime y)) ∧
  ∀ m₂ : ℕ, (h₂ : 0 < m₂) → Even m₂ → Nat.Coprime n m₂ → ∀ (hn : 0 < n),
    haveI : NeZero n := ⟨by omega⟩; haveI : NeZero m₂ := ⟨by omega⟩
    GaussFlat.Kidx (GaussFlat.Ulift n m₂) = 2 ∧
    (1 / 81) * ((Qy y : ℝ) / Nat.totient (Qy y)) * (1 - 1 / Real.sqrt (Qy y)) ^ 2 ≤
      ((GaussFlat.Spec (GaussFlat.Ulift n m₂) A).card : ℝ) / (A ^ 2 * 2)
theorem everyA (H_Mertens : Hyp.MertensThird) : ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∃ n : ℕ, 1 < n ∧
  Odd n ∧ Squarefree n ∧ A0 n ≤ A ∧ ∀ m₂ : ℕ, (h₂ : 0 < m₂) → Even m₂ → Nat.Coprime n m₂ →
    ∀ (hn : 0 < n), haveI : NeZero n := ⟨by omega⟩; haveI : NeZero m₂ := ⟨by omega⟩
    0.01 * Real.log (Real.log A) ≤
      ((GaussFlat.Spec (GaussFlat.Ulift n m₂) A).card : ℝ) / (A ^ 2 * GaussFlat.Kidx (GaussFlat.Ulift n m₂))
```
(`nextPrime y` is notation for the next prime: state it as you prefer, e.g. "for every prime
`y' > y`, `A < A0 (Qy y')`". The paper uses `θ(t) < 1.01624t`; `θ ≤ log 4 · t` is enough, because
`e^γ/162 > 0.0109 > 0.01`.)

Stretch: `rem:s5-exact` (`|ĥ| = √(m₁+1)/2` for `m₁ ≡ 3 mod 4`, two values for `m₁ ≡ 1 mod 4`),
`rem:s5-range`.

### 4.4 `PaperA/FiniteCoset.lean` (namespace `PaperA.FiniteCoset`): Theorem 1.7(a) and related

Imports: `PaperA.Hypotheses`, `PaperA.GaussFlat`. Paper: `s6-finite.tex` (§6.1–6.2, §6.4),
`s7-remarks.tex` (`lem:remarks-Kone`), and `s2-prelim.tex` (`lem:prelim-ramanujan`).
Throughout, `{m : ℕ} [NeZero m] (hsq : Squarefree m)` and `GaussFlat.{hhat, Spec, Kidx, ramSum}`.

Required:
```lean
-- lem:prelim-ramanujan (iii), general b (GaussFlat only has units)
theorem ramSum_eq (hsq) (b : ZMod m) :
  GaussFlat.ramSum b = (ArithmeticFunction.moebius (m / Nat.gcd b.val m) : ℂ) * Nat.totient (Nat.gcd b.val m)
theorem norm_ramSum_eq (hsq) (b : ZMod m) :
  ‖GaussFlat.ramSum b‖ = (Nat.totient m : ℝ) / Nat.totient (m / Nat.gcd b.val m)
-- lem:s6-charsum (use Mathlib's conductor / primitiveCharacter / norm_gaussSum_stdAddChar)
theorem norm_charSum (hsq) (χ : DirichletCharacter ℂ m) (b : ZMod m) :
  ‖∑ x : ZMod m, χ x * ZMod.stdAddChar (b * x)‖ =
    if Nat.Coprime b.val χ.conductor then
      Real.sqrt χ.conductor * (Nat.totient (m / χ.conductor) : ℝ) /
        Nat.totient ((m / χ.conductor) / Nat.gcd b.val (m / χ.conductor))
    else 0
-- Φ and lem:s6-Phi
def Phi (T : ℝ) : ℝ :=
  sSup ((fun f : ℕ => (f : ℝ) / Nat.totient f) ''
    {f : ℕ | 1 ≤ f ∧ Squarefree f ∧ (Nat.totient f : ℝ) ≤ T * Real.sqrt f})
theorem Phi_bddAbove (T : ℝ) : BddAbove ((fun f : ℕ => (f : ℝ) / Nat.totient f) '' {…})
theorem one_le_Phi (T : ℝ) (hT : 1 ≤ T) : 1 ≤ Phi T
theorem Phi_mono : MonotoneOn Phi (Set.Ici 1)
theorem Phi_asymp (H_Classical_mertens3 : Interface.Mertens3BigO)
    (H_Classical_thetaLower : Interface.ThetaLowerLinear) :
  ∃ C : ℝ, ∀ T : ℝ, 3 ≤ T → |Phi T - eγ * Real.log (Real.log T)| ≤ C
theorem Phi_ratio (H_Mertens : Hyp.MertensThird) :        -- weaker asymptotic form, independent of Classical's stretch goal
  Tendsto (fun T => Phi T / Real.log (Real.log T)) atTop (𝓝 eγ)
-- thm:finite-coset
theorem card_Spec_coset_le (H_Classical_erdosSum : Interface.ErdosSum) (hsq)
    (H : Subgroup (ZMod m)ˣ) (U : Finset (ZMod m)) (hU : U.Nonempty)
    (hUunits : ∀ x ∈ U, IsUnit x)
    (hcoset : ∀ u : (ZMod m)ˣ, (u : ZMod m) ∈ U → ∀ h ∈ H, ((u * h : (ZMod m)ˣ) : ZMod m) ∈ U)
    (A : ℝ) (hA : 1 ≤ A) :
  ((GaussFlat.Spec U A).card : ℝ) ≤ 11 * (H.index : ℝ) ^ 3 * A ^ 2 * Phi (H.index * A)
-- lem:remarks-Kone
theorem Spec_units (hsq) (A : ℝ) (hA : 0 < A) :
  GaussFlat.Spec (Finset.univ.filter IsUnit : Finset (ZMod m)) A =
    Finset.univ.filter (fun b : ZMod m => (Nat.totient (m / Nat.gcd b.val m) : ℝ) ≤ A)
theorem card_Spec_units (hsq) (A : ℝ) (hA : 0 < A) :
  (GaussFlat.Spec (Finset.univ.filter IsUnit : Finset (ZMod m)) A).card =
    ∑ q ∈ m.divisors.filter (fun q => (Nat.totient q : ℝ) ≤ A), Nat.totient q
theorem card_Spec_units_le (H_Classical_erdosSum : Interface.ErdosSum) (hsq) (A : ℝ) (hA : 1 ≤ A) :
  ((GaussFlat.Spec (Finset.univ.filter IsUnit : Finset (ZMod m)) A).card : ℝ) ≤ 11 * A ^ 2
-- prop:s6-coset and the sharpness part of thm:finite(c)
def cosetSet (m d a : ℕ) [NeZero m] : Finset (ZMod m) :=
  Finset.univ.filter (fun x => IsUnit x ∧ (ZMod.cast x : ZMod d) = (a : ZMod d))
theorem Kidx_cosetSet (hsq) (hd : d ∣ m) (ha : Nat.Coprime a d) :
  GaussFlat.Kidx (cosetSet m d a) = Nat.totient d
theorem mem_Spec_one_cosetSet (hsq) (hd : d ∣ m) (ha : Nat.Coprime a d) (k : ℕ) :
  (((m / d) * k : ℕ) : ZMod m) ∈ GaussFlat.Spec (cosetSet m d a) 1
theorem card_Spec_cosetSet_ge (hsq) (hd : d ∣ m) (ha : Nat.Coprime a d) (A : ℝ) (hA : 1 ≤ A) :
  d ≤ (GaussFlat.Spec (cosetSet m d a) A).card
theorem coset_primorial_asymp (H_Mertens : Hyp.MertensThird) :
  ∀ ε : ℝ, 0 < ε → ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ (m : ℕ) [NeZero m], Squarefree m →
    Shared.primorialBelow y ∣ m → ∀ A : ℝ, 1 ≤ A →
      (eγ - ε) * (Nat.totient (Shared.primorialBelow y) : ℝ) *
        Real.log (Real.log (Nat.totient (Shared.primorialBelow y))) ≤
      (GaussFlat.Spec (cosetSet m (Shared.primorialBelow y) 1) A).card
```
(`hd`, `ha`, `d`, `a` are implicit or explicit as you prefer; `[NeZero d]` comes from `d ∣ m`,
`m ≠ 0`.) Stretch: `rem:s6-index2` (`|Spec| ≤ 88 A² Φ(2A)` for index 2), and the statement that
`cosetSet` is a CRT product set.

### 4.5 `PaperA/FiniteProduct.lean` (namespace `PaperA.FiniteProduct`): Theorem 1.7(b) and `lem:moment`

Imports: `PaperA.Hypotheses`, `PaperA.GaussFlat`, `PaperA.ProductMoment`. Paper: `s6-finite.tex`
§6.3. Build on `ProductMoment.{card_spec_crtProduct_le, moment_specZ_le, card_specZ_le_K_exp,
eFac_le_inv, eFac_le_lam, lam1_le_compl, one_sub_rpow_ge, parseval_rho, moment_one_le}`.
Instantiate their index type with `m.primeFactors` (and `ZMod.prodEquivPi` /
`ZMod.chineseRemainder`).

Definitions:
```lean
def prodSet (m : ℕ) [NeZero m] (V : (p : ℕ) → Finset (ZMod p)) : Finset (ZMod m) :=
  Finset.univ.filter (fun x => IsUnit x ∧ ∀ p ∈ m.primeFactors, (ZMod.cast x : ZMod p) ∈ V p)
def ProdHyp (m : ℕ) (V : (p : ℕ) → Finset (ZMod p)) : Prop :=
  ∀ p ∈ m.primeFactors, (V p).Nonempty ∧ (0 : ZMod p) ∉ V p
```
Required:
```lean
theorem card_prodSet (hsq) (hV : ProdHyp m V) : (prodSet m V).card = ∏ p ∈ m.primeFactors, (V p).card
theorem Kidx_prodSet (hsq) (hV) :
  GaussFlat.Kidx (prodSet m V) = ∏ p ∈ m.primeFactors, ((p : ℝ) - 1) / (V p).card
-- lem:s6-local (iii)
theorem lam_sq_le (p : ℕ) [Fact p.Prime] (V : Finset (ZMod p)) (hV : V.Nonempty)
    (h0 : (0 : ZMod p) ∉ V) (t : ZMod p) (ht : t ≠ 0) :
  (‖∑ x ∈ V, ZMod.stdAddChar (t * x)‖ / V.card) ^ 2 ≤
    1 - ((V.card : ℝ) - 1) * (2 * V.card - 1) / (3 * (p : ℝ) ^ 2)
-- lem:moment and thm:finite-product with an absolute constant (no RS62), from Classical interfaces
theorem moment_bigO (H_Classical_mertens2 : Interface.Mertens2BigO)
    (H_Classical_thetaLower : Interface.ThetaLowerLinear) :
  ∃ C : ℝ, ∀ (m : ℕ) [NeZero m], Squarefree m → ∀ V, ProdHyp m V → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    ∑ b : ZMod m, (‖GaussFlat.hhat (prodSet m V) b‖ / (prodSet m V).card) ^ (2 + 2 * δ) ≤
      C * GaussFlat.Kidx (prodSet m V) *
        max (1 / δ) (Real.log (Real.log (3 * GaussFlat.Kidx (prodSet m V))))
theorem finite_product_bigO (H_Classical_mertens2) (H_Classical_thetaLower) :
  ∃ C : ℝ, ∀ (m : ℕ) [NeZero m], Squarefree m → ∀ V, ProdHyp m V → ∀ A : ℝ, 1 ≤ A →
    ((GaussFlat.Spec (prodSet m V) A).card : ℝ) ≤
      C * A ^ 2 * GaussFlat.Kidx (prodSet m V) *
        (Real.log (2 * A) + Real.log (Real.log (3 * GaussFlat.Kidx (prodSet m V))))
-- the paper's explicit constants (conditional on the RS62 inequalities it quotes)
theorem sum_inv_p_mul_pred_lt (x : ℝ) : ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / (p * (p - 1)) < 0.7732
theorem lem_s6_mertens (H_RS5 : Hyp.RS62Theorem5) (Y δ : ℝ) (hY : 4096 ≤ Y) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
  let L := max 0 (Real.log (1 / (δ * Real.log Y)))
  ∑ p ∈ Nat.primesLE ⌊Y⌋₊, (1 : ℝ) / (p - 1) ≤ Real.log (Real.log Y) + 1.05 ∧        -- (M1)
  (∀ Z ≥ Y, ∑ p ∈ (Nat.primesLE ⌊Z⌋₊).filter (fun p : ℕ => Y < p), (p : ℝ) ^ (-(1 + δ)) ≤ L + 0.4) ∧   -- (M2), all finite truncations
  (∀ Z ≥ Y, ∑ p ∈ (Nat.primesLE ⌊Z⌋₊).filter (fun p : ℕ => Y < p), (4 / (p : ℝ)) ^ δ / (p - 1) ≤ L + 2.75)  -- (M3)
theorem lem_moment (H_RS5 : Hyp.RS62Theorem5) (H_RS9 : Hyp.RS62Theorem9)
    (H_RS4 : Hyp.RS62Theorem4Lower) (m : ℕ) [NeZero m] (hsq : Squarefree m) (V) (hV : ProdHyp m V)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
  ∑ b : ZMod m, (‖GaussFlat.hhat (prodSet m V) b‖ / (prodSet m V).card) ^ (2 + 2 * δ) ≤
    430 * GaussFlat.Kidx (prodSet m V) *
      max (1 / δ) (Real.log (Real.log (3 * GaussFlat.Kidx (prodSet m V))))
theorem thm_finite_product (H_RS5) (H_RS9) (H_RS4) (m) [NeZero m] (hsq) (V) (hV) (A : ℝ) (hA : 1 ≤ A) :
  ((GaussFlat.Spec (prodSet m V) A).card : ℝ) ≤
    4600 * A ^ 2 * GaussFlat.Kidx (prodSet m V) *
      (Real.log (2 * A) + Real.log (Real.log (3 * GaussFlat.Kidx (prodSet m V))))
```
Note: `sum_inv_p_mul_pred_lt` has a margin of only about `4·10⁻⁵`
(`∑_p 1/(p(p−1)) = 0.773157`), and `(M1)` needs `0.2615 + 1/(2 log² 4096) + 0.7732 < 1.05`.
Use the RS62 form with `1/(2log²)`: that frees `≈ 0.007` of slack, so a cruder certificate
(`≤ 0.78`) is enough for `(M1)`. If you change an intermediate constant, keep the final `430` and
`4600` if possible, otherwise report the constants you obtain. Stretch: `rem:s6-energy`.

### 4.6 `PaperA/ConstantSieve.lean` (namespace `PaperA.ConstantSieve`): sieve-weight side of Theorem 1.3

Imports: `PaperA.Hypotheses`. Paper: `s4-constant.tex` §4.2 and §4.4 (and `s2-prelim.tex`
§2.2 for Ramaré's statements).

Definitions (case `τ = 1`; real `z₀ ≥ 2`, `z ≥ 1`). Use exactly `Shared.primorialBelow`,
`Shared.Gsv`, `Shared.Vmert`, `Shared.Hharm`:
```lean
def G (z z0 : ℝ) : ℝ := Shared.Gsv 1 z z0
def lam (z z0 : ℝ) (d : ℕ) : ℝ :=
  if Nat.Coprime d (Shared.primorialBelow z0) then
    (ArithmeticFunction.moebius d : ℝ) * ((d : ℝ) / Nat.totient d) * Shared.Gsv d (z / d) z0 / G z z0
  else 0
def beta (z z0 : ℝ) (n : ℤ) : ℝ :=
  (∑ d ∈ (Finset.Icc 1 ⌊z⌋₊).filter (fun d : ℕ => (d : ℤ) ∣ n), lam z z0 d) ^ 2
def w (z z0 : ℝ) (q : ℕ) : ℝ :=
  ∑ d₁ ∈ Finset.Icc 1 ⌊z⌋₊, ∑ d₂ ∈ Finset.Icc 1 ⌊z⌋₊,
    if q ∣ Nat.lcm d₁ d₂ then lam z z0 d₁ * lam z z0 d₂ / Nat.lcm d₁ d₂ else 0
def Qset (z z0 : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊z ^ 2⌋₊).filter (fun q => Squarefree q ∧ Nat.Coprime q (Shared.primorialBelow z0))
def ramanujanC (q : ℕ) (n : ℤ) : ℂ :=
  ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), eC ((a : ℝ) * n / q)
def etaF (x : ℝ) : ℝ := Real.log (x * (3 * x - 4) / (x - 1) ^ 2) / Real.log x
def eta (z0 : ℝ) : ℝ := sSup ((fun p : ℕ => etaF p) '' {p : ℕ | p.Prime ∧ z0 ≤ p})
-- ξ_q, φ₂, G_[q] of lem:const-Ra31 as you see fit
```
Required:
```lean
theorem lam_support : lam z z0 d ≠ 0 → 1 ≤ d ∧ d ≤ z ∧ Squarefree d ∧ Nat.Coprime d (Shared.primorialBelow z0)
theorem w_eq_zero_of_not_mem (q) (hq : 1 ≤ q) : q ∉ Qset z z0 → w z z0 q = 0
theorem indicator_eq_sum_ramanujanC (d : ℕ) (hd : 1 ≤ d) (n : ℤ) :                       -- lem:prelim-ramanujan (iv)
  (if (d : ℤ) ∣ n then (d : ℂ) else 0) = ∑ q ∈ d.divisors, ramanujanC q n
theorem beta_expansion (n : ℤ) : (beta z z0 n : ℂ) = ∑ q ∈ Qset z z0, (w z z0 q : ℂ) * ramanujanC q n   -- eq:const-beta
theorem w_closed_form (q : ℕ) (hq : q ∈ Qset z z0) :                                          -- lem:const-Ra31
  w z z0 q = (ArithmeticFunction.moebius q : ℝ) / (Nat.totient q * G z z0) * (Gbracket z z0 q / G z z0)
  -- with your definitions of ξ_q(y), φ₂ and Gbracket = G_[q] exactly as in lem:const-Ra31
theorem etaF_antitone / eta_eq_etaF_least_prime / eta_antitone                                    -- lem:const-eta (a)
theorem eta_le (hz0 : 8 ≤ z0) : eta z0 ≤ Real.log 3.19 / Real.log z0 ∧ eta z0 ≤ 0.4838            -- lem:const-eta (b)
theorem prime_bound_eta (hz0 : 3 ≤ z0) (p) (hp : p.Prime) (hpz : z0 ≤ p) :
  (3 * (p : ℝ) - 4) / ((p : ℝ) - 1) ^ 2 ≤ (p : ℝ) ^ (-1 + eta z0)                              -- lem:const-eta (c)
theorem w_one : w z z0 1 = 1 / G z z0                                                       -- weights (i)
theorem beta_nonneg (n : ℤ) : 0 ≤ beta z z0 n
theorem beta_prime (p : ℕ) (hp : p.Prime) (hpz : z < p) : beta z z0 p = 1
theorem w_prime_bounds (p) (hp : p.Prime) (hpQ : p ∈ Qset z z0) :
  -1 / ((p : ℝ) - 1) ≤ G z z0 * w z z0 p ∧ G z z0 * w z z0 p ≤ 0                              -- (ii)
theorem abs_Gw_le_prod (q ∈ Qset z z0) : |G z z0 * w z z0 q| ≤ ∏ p ∈ q.primeFactors, (3 * (p:ℝ) - 4) / ((p:ℝ) - 1) ^ 2   -- (iii)
theorem abs_Gw_le_rpow (hz0 : 3 ≤ z0) (q ∈ Qset z z0) : |G z z0 * w z z0 q| ≤ (q : ℝ) ^ (-1 + eta z0)
theorem abs_Gw_le_inv (hz0 : 8 ≤ z0) (q ∈ Qset z z0) (hq : 1 < q) : |G z z0 * w z z0 q| ≤ 1 / (z0 - 1)   -- (iv)
theorem G_ge (H_Classical_vLR : Interface.VanLintRichert) : Shared.Vmert z0 * Shared.Hharm z ≤ G z z0  -- (v)
-- Facts (F) and (C) of §4.4, then lem:const-dyadic for every M ∣ P(z₀)
theorem farey_spacing … ; theorem card_in_arc …
theorem dyadic (hz0 : 8 ≤ z0) (hz : 1 ≤ z) (M : ℕ) (hM : M ∣ Shared.primorialBelow z0)
    (δ' Q₁ : ℝ) (hδ' : 0 < δ') (hδ'2 : δ' ≤ 1 / 2) (hQ₁ : 1 ≤ Q₁) (h2 : 2 * δ' * (M * Q₁) ^ 2 ≤ 1) (γ : ℝ) :
  ∑ q ∈ (Qset z z0).filter (1 < ·), ∑ r ∈ M.divisors,
      |G z z0 * w z z0 q| / Nat.totient r *
        (((Finset.range (q * r)).filter (fun a => Nat.Coprime a (q * r) ∧ distZ (γ + a / (q * r)) < δ')).card : ℝ)
    ≤ 1 / (z0 - 1) + (Q₁ ^ (-(1 - eta z0)) / (1 - (2 : ℝ) ^ (-(1 - eta z0))) +
        16 * δ' * M ^ 2 * z ^ (2 + 2 * eta z0))
-- the interface (main deliverable)
theorem sieveMajorantPackage (H_Classical_vLR : Interface.VanLintRichert) :
  ∀ z0 z : ℝ, 8 ≤ z0 → 1 ≤ z → Interface.SieveMajorantPackage z0 z
```
(If you prove van Lint–Richert yourself, drop `H_Classical_vLR` and say so.) Stretch:
Ramaré's `(3.6)` bounds on `ξ_q` in general, and `rem:const-Ramare-lemmas`.

### 4.7 `PaperA/ConstantMain.lean` (namespace `PaperA.ConstantMain`): Theorem 1.3, dual form, Corollary 1.4

Imports: `PaperA.Hypotheses`, `PaperA.Counterexample` (for `Kpar`, `RamareSetting`). Paper:
`s4-constant.tex` §4.3, §4.5–4.7, and `s1-intro.tex` §1.3. Hypotheses: `H_Selberg : Hyp.SelbergMajorant`,
`H_Mertens : Hyp.MertensThird`, and
`H_ConstantSieve_package : ∀ z0 z : ℝ, 8 ≤ z0 → 1 ≤ z → Interface.SieveMajorantPackage z0 z`.

Notation: `Sf B f n = ∑_{b∈B} f b * eC (b * n)`, `‖f‖₂² = ∑_{b∈B} ‖f b‖²`,
`sF B f = (∑ ‖f b‖)² / ∑ ‖f b‖²`.

Required:
```lean
-- lem:const-kernel (Poisson: Real.tsum_eq_tsum_fourier_of_rpow_decay)
theorem kernel (N δ₁ : ℝ) (hN : 0 < N) (hδ₁ : 0 < δ₁) (hδ₁2 : δ₁ ≤ 1 / 2) (ψ : ℝ → ℝ)
    (hψ : <the conjunction provided by Hyp.SelbergMajorant N δ₁>) :
  Summable (fun n : ℤ => ψ n) ∧ (∑' n : ℤ, ψ n = N + δ₁⁻¹) ∧
  (∀ γ : ℝ, δ₁ ≤ distZ γ → ∑' n : ℤ, (ψ n : ℂ) * eC (n * γ) = 0) ∧
  (∀ γ : ℝ, ‖∑' n : ℤ, (ψ n : ℂ) * eC (n * γ)‖ ≤ N + δ₁⁻¹)
-- the large sieve with constant N + δ⁻¹ (used for the a priori bound in cor:cuspconst)
theorem dual_large_sieve (H_Selberg) (N δ : ℝ) (hN : 0 < N) (hδ : 0 < δ) (X : Finset ℝ)
    (hX : WellSpaced δ X) (c : ℝ → ℂ) :
  ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, ‖∑ x ∈ X, c x * eC (x * n)‖ ^ 2 ≤ (N + δ⁻¹) * ∑ x ∈ X, ‖c x‖ ^ 2
theorem large_sieve (H_Selberg) (N δ : ℝ) (hN : 0 < N) (hδ : 0 < δ) (X : Finset ℝ)
    (hX : WellSpaced δ X) (u : ℕ → ℂ) :
  ∑ x ∈ X, ‖∑ n ∈ Finset.Icc 1 ⌊N⌋₊, u n * eC (x * n)‖ ^ 2 ≤ (N + δ⁻¹) * ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, ‖u n‖ ^ 2
-- prop:const-explicit (η is the one supplied by the package; the paper's η(z₀) satisfies the same bounds)
theorem prop_const_explicit (H_Selberg) (H_ConstantSieve_package) (N z0 z δ δ₁ : ℝ)
    (hN : 2 ≤ N) (hz0 : 8 ≤ z0) (hz : 1 ≤ z) (hδ : 0 < δ) (B : Finset ℝ) (hB : WellSpaced δ B)
    (f : ℝ → ℂ) (hf : ∃ b ∈ B, f b ≠ 0) (hδ₁ : 0 < δ₁) (hδ₁δ : δ₁ ≤ δ) (hδ₁2 : δ₁ < 1 / 2) :
  ∃ η : ℝ, 0 ≤ η ∧ η ≤ 0.4838 ∧ η * Real.log z0 ≤ 1.161 ∧
    ∑ p ∈ Nat.primesLE ⌊N⌋₊, ‖∑ b ∈ B, f b * eC (b * p)‖ ^ 2 ≤
      (Nat.primeCounting ⌊z⌋₊ : ℝ) * sF B f * (∑ b ∈ B, ‖f b‖ ^ 2) +
      (N + δ₁⁻¹) / (Shared.Vmert z0 * Shared.Hharm z) * (∑ b ∈ B, ‖f b‖ ^ 2) *
        (1 + sF B f * (1 / (z0 - 1) +
          ((2 * δ₁) ^ ((1 - η) / 2) / (1 - (2 : ℝ) ^ (-(1 - η))) + 16 * δ₁ * z ^ (2 + 2 * η))))
-- prop:const-asymp
theorem prop_const_asymp (H_Selberg) (H_Mertens) (H_ConstantSieve_package) :
  ∀ ε : ℝ, 0 < ε → ∃ t₀ N₀ κ : ℝ, 5 ≤ t₀ ∧ 3 ≤ N₀ ∧ 0 < κ ∧ κ ≤ 1 / 20 ∧
    ∀ N : ℝ, N₀ ≤ N → ∀ t : ℝ, t₀ ≤ t → t ≤ N ^ κ → ∀ δ : ℝ, 0 < δ → ∀ B : Finset ℝ,
    WellSpaced δ B → ∀ f : ℝ → ℂ, (∃ b ∈ B, f b ≠ 0) → sF B f ≤ t →
      ∑ p ∈ Nat.primesLE ⌊N⌋₊, ‖∑ b ∈ B, f b * eC (b * p)‖ ^ 2 ≤
        (2 * eγ + ε) * (N + δ⁻¹) * (∑ b ∈ B, ‖f b‖ ^ 2) * (Real.log t / Real.log N)
-- thm:constant, the three forms
theorem thm_constant_R (H_Selberg) (H_Mertens) (H_ConstantSieve_package) :
  ∀ ε : ℝ, 0 < ε → ∃ t₀ N₀ κ : ℝ, 0 < κ ∧ ∀ N : ℝ, N₀ ≤ N → ∀ δ : ℝ, 0 < δ →
    ∀ B : Finset ℝ, WellSpaced δ B → t₀ ≤ B.card → (B.card : ℝ) ≤ N ^ κ → ∀ f : ℝ → ℂ,
      ∑ p ∈ Nat.primesLE ⌊N⌋₊, ‖∑ b ∈ B, f b * eC (b * p)‖ ^ 2 ≤
        (2 * eγ + ε) * (N + δ⁻¹) * (∑ b ∈ B, ‖f b‖ ^ 2) * (Real.log B.card / Real.log N)
theorem thm_constant_s (…) : same with `t₀ ≤ sF B f → sF B f ≤ N ^ κ` and `Real.log (sF B f)`
theorem thm_constant_dual (H_Selberg) (H_Mertens) (H_ConstantSieve_package) :
  ∀ ε : ℝ, 0 < ε → ∃ t₀ N₀ κ : ℝ, 0 < κ ∧ ∀ N : ℝ, N₀ ≤ N → ∀ δ : ℝ, 0 < δ →
    ∀ X : Finset ℝ, WellSpaced δ X → t₀ ≤ X.card → (X.card : ℝ) ≤ N ^ κ → ∀ u : ℕ → ℂ,
      ∑ x ∈ X, ‖∑ p ∈ Nat.primesLE ⌊N⌋₊, u p * eC (x * p)‖ ^ 2 ≤
        (2 * eγ + ε) * (N + δ⁻¹) * (Real.log X.card / Real.log N) * ∑ p ∈ Nat.primesLE ⌊N⌋₊, ‖u p‖ ^ 2
-- cor:cuspconst (the precise statement of §4.7: A₀ ≤ A' ≤ N^κ', written with A'²)
theorem cor_cuspconst (H_Selberg) (H_Mertens) (H_ConstantSieve_package) :
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ A₀ N₁ κ' : ℝ, 0 < κ' ∧ ∀ N : ℕ, N₁ ≤ N →
    ∀ P : Finset ℕ, Kdep.RamareSetting N P → ∀ A δ : ℝ, 1 ≤ A → 0 < δ →
    A₀ ^ 2 ≤ A ^ 2 * Kdep.Kpar P N * (1 + 1 / (N * δ)) →
    A ^ 2 * Kdep.Kpar P N * (1 + 1 / (N * δ)) ≤ (N : ℝ) ^ (2 * κ') →
    ∀ X : Finset ℝ, WellSpaced δ X → (∀ x ∈ X, IsCusp P A x) →
      (X.card : ℝ) ≤ (2 * eγ + ε) * (A ^ 2 * Kdep.Kpar P N * (1 + 1 / (N * δ))) *
        Real.log (A ^ 2 * Kdep.Kpar P N * (1 + 1 / (N * δ)))
theorem cor_cuspconst_one_over_N (…) : -- δ = 1/N: (8e^γ + ε) A²K log(A√(2K)), for A₀² ≤ 2A²K ≤ N^(2κ')
```
Stretch: `rem:const-farey` (`c* ≥ 1/2`, needs `H_SW`), `rem:const-range`.

---

## 5. Integration (for the integrator)

1. Add the seven imports to `PaperA.lean`.
2. Plug in the interfaces. Examples:
   `ConstantMain.thm_constant_R H_Selberg H_Mertens (ConstantSieve.sieveMajorantPackage Classical.vanLint_richert)`;
   `FiniteCoset.Phi_asymp (Classical.mertens3_bigO H_Mertens) Classical.theta_lower_linear`;
   `Kdep2.prop_Aone_ii_upper H_SW H_Mertens (Classical.landau_bound H_Mertens) …`.
   Write a closing file (for instance `PaperA/Final.lean`) that restates each main theorem with only
   `Hyp.*` arguments.
3. If an interface fact was not proved, the theorems that use it stay conditional on it, and the
   README must say so.
4. Update `README.md`: the hypothesis table (from `Hypotheses.lean` Part 1), the module tables, and
   "What is NOT formalized".
